import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R2_H1_R2_H1_R3_H2_R47
import Mathlib

open Finset

namespace PivotReplayR47

def piv (D x : ℕ) : ℕ := (x.primeFactors.filter fun p => ¬ p ∣ D).sup id

def adv (D : ℕ) (st : ℕ × ℕ) : ℕ × ℕ :=
  if 2 < piv D st.1 ∧ piv D st.1 < st.2 then (st.1 + st.1 / piv D st.1, piv D st.1) else st

theorem piv_self (D : ℕ) : piv D D = 0 := by
  unfold piv
  have : (D.primeFactors.filter fun p => ¬ p ∣ D) = ∅ := by
    apply Finset.filter_eq_empty_iff.mpr
    intro p hp
    exact not_not.mpr (Nat.dvd_of_mem_primeFactors hp)
  rw [this]
  rfl

theorem adv_self (D L : ℕ) : adv D (D, L) = (D, L) := by
  unfold adv
  simp [piv_self]

/-- The largest prime of the support divides the numerator and is the pivot. -/
theorem max_dvd {D x : ℕ} {S : Finset ℕ} (hS : S.Nonempty)
    (hspec : ∀ p ∈ S, p.Prime ∧ 2 < p ∧ ¬ p ∣ D)
    (heq : x * (∏ p ∈ S, (p+1)) = D * ∏ p ∈ S, p) :
    S.max' hS ∣ x := by
  set P := S.max' hS with hPdef
  have hPS : P ∈ S := S.max'_mem hS
  obtain ⟨hPp, hP2, _⟩ := hspec P hPS
  have hPodd : Odd P := hPp.odd_of_ne_two (by omega)
  have hdvdR : P ∣ D * ∏ p ∈ S, p := dvd_mul_of_dvd_right (Finset.dvd_prod_of_mem _ hPS) _
  rw [← heq] at hdvdR
  rcases hPp.dvd_mul.mp hdvdR with h | h
  · exact h
  · exfalso
    obtain ⟨p, hp, hdiv⟩ := (Prime.dvd_finsetProd_iff hPp.prime _).mp h
    have hle : p ≤ P := S.le_max' p hp
    obtain ⟨hpp, hp2, _⟩ := hspec p hp
    have hpodd : Odd p := hpp.odd_of_ne_two (by omega)
    rcases Nat.lt_or_ge p P with hlt | hge
    · have hle2 := Nat.le_of_dvd (by omega) hdiv
      have : p + 1 = P := by omega
      have : Even (p + 1) := hpodd.add_one
      rw [‹p + 1 = P›] at this
      exact (Nat.not_even_iff_odd.mpr hPodd) this
    · have hpP : p = P := le_antisymm hle hge
      rw [hpP] at hdiv
      have h1 : P ∣ 1 := (Nat.dvd_add_right (dvd_refl P)).mp hdiv
      exact hPp.one_lt.ne' (Nat.dvd_one.mp h1)

theorem piv_eq {D x : ℕ} {S : Finset ℕ} (hS : S.Nonempty) (hx : 0 < x)
    (hspec : ∀ p ∈ S, p.Prime ∧ 2 < p ∧ ¬ p ∣ D)
    (heq : x * (∏ p ∈ S, (p+1)) = D * ∏ p ∈ S, p) :
    piv D x = S.max' hS := by
  set P := S.max' hS with hPdef
  have hPS : P ∈ S := S.max'_mem hS
  obtain ⟨hPp, hP2, hPD⟩ := hspec P hPS
  have hPx : P ∣ x := max_dvd hS hspec heq
  unfold piv
  apply le_antisymm
  · apply Finset.sup_le
    intro q hq
    obtain ⟨hqx, hqD⟩ := Finset.mem_filter.mp hq
    have hqp := Nat.prime_of_mem_primeFactors hqx
    have hq1 : q ∣ x * (∏ p ∈ S, (p+1)) :=
      dvd_mul_of_dvd_left (Nat.dvd_of_mem_primeFactors hqx) _
    rw [heq] at hq1
    rcases hqp.dvd_mul.mp hq1 with h | h
    · exact absurd h hqD
    · obtain ⟨p, hp, hdiv⟩ := (Prime.dvd_finsetProd_iff hqp.prime _).mp h
      have := (Nat.prime_dvd_prime_iff_eq hqp (hspec p hp).1).mp hdiv
      subst this
      exact S.le_max' q hp
  · have hmem : P ∈ (x.primeFactors.filter fun p => ¬ p ∣ D) :=
      Finset.mem_filter.mpr ⟨Nat.mem_primeFactors.mpr ⟨hPp, hPx, hx.ne'⟩, hPD⟩
    exact Finset.le_sup (f := id) hmem

theorem main_ind (D : ℕ) : ∀ (n : ℕ) (S : Finset ℕ) (x L : ℕ), S.card = n → 0 < x →
    (∀ p ∈ S, p.Prime ∧ 2 < p ∧ ¬ p ∣ D ∧ p < L) →
    x * (∏ p ∈ S, (p+1)) = D * ∏ p ∈ S, p →
    ((∀ k, n ≤ k → ((adv D)^[k] (x,L)).1 = D) ∧
      ∀ j < n, ((adv D)^[j] (x,L)).1 < D) := by
  intro n
  induction n with
  | zero =>
    intro S x L hcard hx hspec heq
    have hS : S = ∅ := Finset.card_eq_zero.mp hcard
    subst hS
    simp only [Finset.prod_empty, mul_one] at heq
    subst heq
    refine ⟨fun k _ => ?_, fun j hj => absurd hj (Nat.not_lt_zero _)⟩
    rw [Function.iterate_fixed (adv_self x L)]
  | succ n ih =>
    intro S x L hcard hx hspec heq
    have hS : S.Nonempty := Finset.card_pos.mp (by omega)
    set P := S.max' hS with hPdef
    have hPS : P ∈ S := S.max'_mem hS
    have hspec' : ∀ p ∈ S, p.Prime ∧ 2 < p ∧ ¬ p ∣ D := fun p hp =>
      ⟨(hspec p hp).1, (hspec p hp).2.1, (hspec p hp).2.2.1⟩
    obtain ⟨hPp, hP2, hPD, hPL⟩ := hspec P hPS
    have hpiv : piv D x = P := piv_eq hS hx hspec' heq
    have hPx : P ∣ x := max_dvd hS hspec' heq
    obtain ⟨y, rfl⟩ := hPx
    have hPpos : 0 < P := hPp.pos
    have hy : 0 < y := by
      rcases Nat.eq_zero_or_pos y with h | h
      · subst h; simp at hx
      · exact h
    have hstep : adv D (P * y, L) = ((P + 1) * y, P) := by
      unfold adv
      simp only [hpiv]
      rw [if_pos ⟨hP2, hPL⟩]
      congr 1
      rw [Nat.mul_div_cancel_left y hPpos]
      ring
    set S' := S.erase P with hS'
    have hcard' : S'.card = n := by
      rw [Finset.card_erase_of_mem hPS]; omega
    have hspecS' : ∀ p ∈ S', p.Prime ∧ 2 < p ∧ ¬ p ∣ D ∧ p < P := by
      intro p hp
      obtain ⟨hne, hpS⟩ := Finset.mem_erase.mp hp
      obtain ⟨a1, a2, a3, _⟩ := hspec p hpS
      exact ⟨a1, a2, a3, lt_of_le_of_ne (S.le_max' p hpS) hne⟩
    have hprod1 : ∏ p ∈ S, (p+1) = (P + 1) * ∏ p ∈ S', (p+1) :=
      (Finset.mul_prod_erase S (fun p => p + 1) hPS).symm
    have hprod2 : ∏ p ∈ S, p = P * ∏ p ∈ S', p :=
      (Finset.mul_prod_erase S (fun p => p) hPS).symm
    have heq' : ((P + 1) * y) * (∏ p ∈ S', (p+1)) = D * ∏ p ∈ S', p := by
      rw [hprod1, hprod2] at heq
      have : P * (((P + 1) * y) * (∏ p ∈ S', (p+1))) = P * (D * ∏ p ∈ S', p) := by
        calc P * (((P + 1) * y) * (∏ p ∈ S', (p+1)))
            = P * y * ((P + 1) * ∏ p ∈ S', (p+1)) := by ring
          _ = D * (P * ∏ p ∈ S', p) := heq
          _ = P * (D * ∏ p ∈ S', p) := by ring
      exact Nat.eq_of_mul_eq_mul_left hPpos this
    have hx' : 0 < (P + 1) * y := Nat.mul_pos (by omega) hy
    obtain ⟨ih1, ih2⟩ := ih S' ((P + 1) * y) P hcard' hx' hspecS' heq'
    refine ⟨fun k hk => ?_, fun j hj => ?_⟩
    · obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
      rw [Function.iterate_succ_apply, hstep]
      exact ih1 k' (by omega)
    · rcases j with _ | j'
      · simp only [Function.iterate_zero, id]
        -- x < D because the product of primes is smaller than the product of successors
        have hlt : ∏ p ∈ S, p < ∏ p ∈ S, (p+1) :=
          Finset.prod_lt_prod_of_nonempty (fun p hp => (hspec p hp).1.pos)
            (fun p _ => Nat.lt_succ_self p) hS
        have hpos : 0 < ∏ p ∈ S, p := Finset.prod_pos fun p hp => (hspec p hp).1.pos
        by_contra hcon
        rw [not_lt] at hcon
        have h1 : D * ∏ p ∈ S, p ≤ (P * y) * ∏ p ∈ S, p := Nat.mul_le_mul_right _ hcon
        have h2 : (P * y) * ∏ p ∈ S, p < (P * y) * ∏ p ∈ S, (p+1) :=
          Nat.mul_lt_mul_of_pos_left hlt hx
        rw [heq] at h2
        omega
      · rw [Function.iterate_succ_apply, hstep]
        exact ih2 j' (by omega)

end PivotReplayR47

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H2_R2_H1_R2_H1_R3_H2_R47.H1 := by
  intro D x L S hx hspec heq
  exact PivotReplayR47.main_ind D S.card S x L rfl hx hspec heq
