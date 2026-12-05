import OMAStatements.S_oeis_a117729

/-! Equality of the two iteration counts rules out every proper drop of the unit group exponent below its order: proper multiples of positive even numbers have strictly greater totient height. -/

namespace OMA.A117729
open OMA.S_oeis_a117729

private noncomputable def height (f : ℕ → ℕ) (k : ℕ) := sInf {i : ℕ | f^[i] k = 1}

private theorem height_one (f : ℕ → ℕ) : height f 1 = 0 :=
  Nat.eq_zero_of_le_zero (Nat.sInf_le (s := {i : ℕ | f^[i] 1 = 1}) (m := 0) rfl)

private theorem reaches {f : ℕ → ℕ} (pos : ∀ k, 0 < k → 0 < f k)
    (lt : ∀ k, 1 < k → f k < k) (k : ℕ) (hk : 0 < k) :
    ∃ j : ℕ, f^[j] k = 1 := by
  induction k using Nat.strong_induction_on with
  | h k ih =>
    by_cases e : k=1
    · exact ⟨0,e⟩
    obtain ⟨j,e'⟩ := ih (f k) (lt k (by omega)) (pos k hk)
    exact ⟨j+1, (Function.iterate_succ_apply f j k).trans e'⟩

private theorem height_succ {f : ℕ → ℕ} (pos : ∀ k, 0 < k → 0 < f k)
    (lt : ∀ k, 1 < k → f k < k) {k : ℕ} (hk : 1 < k) :
    height f k = height f (f k)+1 := by
  have hpos : 0<k := by omega
  have hr : f^[height f (f k)] (f k) = 1 := Nat.sInf_mem (reaches pos lt _ (pos k hpos))
  apply Nat.le_antisymm
  · exact Nat.sInf_le (s := {i : ℕ | f^[i] k = 1}) ((Function.iterate_succ_apply _ _ _).trans hr)
  · have h := Nat.sInf_mem (s := {i : ℕ | f^[i] k = 1}) (reaches pos lt _ hpos)
    change f^[height f k] k = 1 at h
    cases he : height f k with
    | zero => rw [he] at h; change k=1 at h; omega
    | succ j =>
      rw [he, Function.iterate_succ_apply] at h
      have hj : height f (f k) ≤ j := Nat.sInf_le (s := {i : ℕ | f^[i] (f k)=1}) h
      omega

theorem phiSteps_one : phiSteps 1 = 0 := height_one _
theorem phiSteps_succ {k : ℕ} (hk : 1 < k) : phiSteps k = phiSteps k.totient + 1 :=
  height_succ (fun _ => Nat.totient_pos.mpr) Nat.totient_lt hk

end OMA.A117729

namespace OMA.A117729
open OMA.S_oeis_a117729

theorem carmichael_dvd_phi (k : ℕ) : carmichael k ∣ k.totient := by
  by_cases hk : k = 0
  · simp [hk]
  rw [carmichael, ← ArithmeticFunction.carmichael_eq_exponent hk]
  exact ArithmeticFunction.carmichael_dvd_totient k

theorem carmichael_pos {k : ℕ} (hk : 0 < k) : 0 < carmichael k :=
  Nat.pos_of_dvd_of_pos (carmichael_dvd_phi k) (Nat.totient_pos.mpr hk)

theorem carmichael_eq_phi_iff {k : ℕ} (hk : 0 < k) :
    carmichael k = k.totient ↔ IsCyclic (ZMod k)ˣ := by
  let : NeZero k := ⟨hk.ne'⟩
  rw [carmichael, ← ZMod.card_units_eq_totient, Fintype.card_eq_nat_card]
  exact IsCyclic.iff_exponent_eq_card.symm

theorem even_carmichael {k : ℕ} (hk : 2 < k) : Even (carmichael k) := by
  let : Fact (1 < k) := ⟨by omega⟩
  have h := Monoid.order_dvd_exponent (-1 : (ZMod k)ˣ)
  rw [← orderOf_units, Units.val_neg, Units.val_one, orderOf_neg_one, ZMod.ringChar_zmod_n,
    if_neg (by omega)] at h
  exact even_iff_two_dvd.mpr h

@[simp] theorem carmichael_one : carmichael 1 = 1 := by
  rw [carmichael, Monoid.exp_eq_one_of_subsingleton]

end OMA.A117729

namespace OMA.A117729

open OMA.S_oeis_a117729

/-- Passing to a proper multiple of a positive even number strictly increases
the number of totient iterations required to reach one. -/
theorem phiSteps_lt {a b : ℕ} (ha : Even a) (ha0 : 0 < a)
    (hb : a ∣ b) (hlt : a < b) : phiSteps a < phiSteps b := by
  induction b using Nat.strong_induction_on generalizing a with
  | h b ih =>
    have ha1 : 1 < a := by obtain ⟨t,ht⟩ := ha; omega
    have hb1 : 1 < b := ha1.trans hlt
    have div := Nat.totient_dvd_of_dvd hb
    have grow : a.totient < b.totient :=
      lt_of_le_of_ne (Nat.le_of_dvd (Nat.totient_pos.mpr (by omega)) div)
        (fun he => hlt.ne (ha.eq_of_totient_eq_totient hb he))
    rw [phiSteps_succ ha1,phiSteps_succ hb1]
    by_cases two : a = 2
    · subst a
      rw [Nat.totient_two] at grow ⊢
      rw [phiSteps_one,phiSteps_succ grow]
      omega
    · exact Nat.add_lt_add_right
        (ih b.totient (Nat.totient_lt b hb1) (Nat.totient_even (by omega))
          (Nat.totient_pos.mpr ha0) div grow) 1

end OMA.A117729

namespace OMA.A117729
open OMA.S_oeis_a117729

private theorem lambdaSteps_succ {k : ℕ} (hk : 1 < k) :
    lambdaSteps k = lambdaSteps (carmichael k)+1 :=
  height_succ (fun _ => carmichael_pos) (fun j hj =>
    (Nat.le_of_dvd (Nat.totient_pos.mpr (by omega)) (carmichael_dvd_phi j)).trans_lt
      (Nat.totient_lt j hj)) hk

private theorem loss {k : ℕ} (hk : 1<k) (hne : carmichael k ≠ k.totient) :
    phiSteps (carmichael k) < phiSteps k.totient := by
  have d := carmichael_dvd_phi k
  have pos := carmichael_pos (by omega : 0<k)
  have lt := lt_of_le_of_ne (Nat.le_of_dvd (Nat.totient_pos.mpr (by omega)) d) hne
  have two : k ≠ 2 := by rintro rfl; rw [Nat.totient_two] at lt; omega
  exact phiSteps_lt (even_carmichael (by omega)) pos d lt

private theorem comparison {k : ℕ} (hk : 0<k) : lambdaSteps k ≤ phiSteps k := by
  induction k using Nat.strong_induction_on with
  | h k ih =>
    by_cases e : k = 1
    · subst k; change height _ 1 ≤ height _ 1; rw [height_one,height_one]
    have hk1 : 1<k := by omega
    have lt := Nat.totient_lt k hk1
    have le := Nat.le_of_dvd (Nat.totient_pos.mpr hk) (carmichael_dvd_phi k)
    have hc := ih (carmichael k) (le.trans_lt lt) (carmichael_pos hk)
    rw [lambdaSteps_succ hk1, phiSteps_succ hk1]
    by_cases same : carmichael k = k.totient
    · rw [same] at hc ⊢; omega
    · have := loss hk1 same; omega

theorem finish {k : ℕ} (hk : 1≤k) (he : phiSteps k = lambdaSteps k) : InSeq k := by
  induction k using Nat.strong_induction_on with
  | h k ih =>
    by_cases one : k = 1
    · subst k
      intro i
      have fixed := Function.iterate_fixed (f := Nat.totient) Nat.totient_one i
      rw [fixed]
      exact (carmichael_eq_phi_iff (by decide : 0<1)).mp (by simp)
    have hk1 : 1<k := by omega
    rw [phiSteps_succ hk1, lambdaSteps_succ hk1] at he
    have e : carmichael k = k.totient := by
      by_contra hne
      have hlt := loss hk1 hne
      have hle := comparison (carmichael_pos (by omega : 0<k))
      omega
    rw [e] at he
    intro i
    cases i with
    | zero => exact (carmichael_eq_phi_iff (k := k) hk).mp e
    | succ i =>
      rw [Function.iterate_succ_apply]
      exact ih k.totient (Nat.totient_lt k hk1) (Nat.totient_pos.mpr hk) (by omega) i

end OMA.A117729

theorem OMA.solution : type_of% @OMA.S_oeis_a117729.main := fun _ => OMA.A117729.finish
