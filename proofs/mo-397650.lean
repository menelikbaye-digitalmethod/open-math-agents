import OMAStatements.S_mo_397650
import Mathlib

open OMA.S_mo_397650

def OMA.cnt {n k : ℕ} (s : Fin n → Profile k) (p : Profile k) : ℕ :=
  ∑ x, if s x = p then 1 else 0

theorem OMA.regroup {n k : ℕ} (s : Fin n → Profile k) (f : Profile k → ℕ) :
    ∑ x, f (s x) = ∑ p, OMA.cnt s p * f p := by
  simp only [OMA.cnt, Finset.sum_mul, ite_mul, one_mul, zero_mul]
  rw [Finset.sum_comm]
  simp [Finset.sum_ite_eq]

theorem OMA.cnt_sum {n k : ℕ} (s : Fin n → Profile k) : ∑ p, OMA.cnt s p = n := by
  have := OMA.regroup s (fun _ => 1)
  simpa using this.symm

theorem OMA.att {n k : ℕ} (s : Fin n → Profile k) (d : Fin k) :
    attendance s d = countAttendance (OMA.cnt s) d := by
  unfold attendance countAttendance
  rw [OMA.regroup s (fun p => if p d then 1 else 0)]
  simp [mul_ite]

theorem OMA.mc {n k : ℕ} (s : Fin n → Profile k) :
    meetingCount s = countMeetings (OMA.cnt s) := by
  unfold meetingCount countMeetings
  have hT : ∑ x, ∑ y, meets (s x) (s y) = ∑ p, ∑ q, OMA.cnt s p * OMA.cnt s q * meets p q := by
    rw [OMA.regroup s (fun p => ∑ y, meets p (s y))]
    apply Finset.sum_congr rfl
    intro p _
    rw [OMA.regroup s (fun q => meets p q), Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro q _
    ring
  have hD : ∑ x, meets (s x) (s x) = ∑ p, OMA.cnt s p * meets p p :=
    OMA.regroup s (fun p => meets p p)
  have hsplit : ∀ x, (∑ y, if x = y then 0 else meets (s x) (s y)) + meets (s x) (s x)
      = ∑ y, meets (s x) (s y) := by
    intro x
    have : ∀ y, meets (s x) (s y) = (if x = y then 0 else meets (s x) (s y))
        + (if x = y then meets (s x) (s y) else 0) := by
      intro y; split_ifs <;> simp
    conv_rhs => rw [Finset.sum_congr rfl (fun y _ => this y)]
    rw [Finset.sum_add_distrib, Finset.sum_ite_eq]
    simp
  have htot : (∑ x, ∑ y, if x = y then 0 else meets (s x) (s y)) + ∑ x, meets (s x) (s x)
      = ∑ x, ∑ y, meets (s x) (s y) := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl (fun x _ => hsplit x)
  rw [← hT, ← hD]
  omega

theorem OMA.solution : type_of% @OMA.S_mo_397650.main := by
  intro n k m score
  constructor
  · rintro ⟨s, hatt, hmc⟩
    refine ⟨OMA.cnt s, OMA.cnt_sum s, fun d => ?_, ?_⟩
    · rw [← OMA.att]; exact hatt d
    · rw [← OMA.mc]; exact hmc
  · rintro ⟨C, hsum, hatt, hmc⟩
    have hcard : Fintype.card (Fin n) = Fintype.card (Σ p : Profile k, Fin (C p)) := by
      simp [Fintype.card_sigma, hsum]
    let e : Fin n ≃ (Σ p : Profile k, Fin (C p)) := Fintype.equivOfCardEq hcard
    let s : Fin n → Profile k := fun x => (e x).1
    have hc : OMA.cnt s = C := by
      funext p
      unfold OMA.cnt
      rw [Equiv.sum_comp e (fun σ => if σ.1 = p then 1 else 0)]
      rw [Fintype.sum_sigma]
      rw [Finset.sum_eq_single p (fun q _ hq => by simp [hq]) (by simp)]
      simp
    refine ⟨s, fun d => ?_, ?_⟩
    · rw [OMA.att, hc]; exact hatt d
    · rw [OMA.mc, hc]; exact hmc
