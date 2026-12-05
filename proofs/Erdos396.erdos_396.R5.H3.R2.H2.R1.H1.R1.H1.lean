import OMAReductions.R_Erdos396_erdos_396_R5_H3_R2_H2_R1_H1_R1
import Mathlib

namespace Go1

open Finset

lemma kummer {p m : ℕ} (hp : p.Prime) (h : ¬ p ∣ m.centralBinom) (i : ℕ) (hi : 1 ≤ i) :
    2 * (m % p ^ i) < p ^ i := by
  rw [Nat.centralBinom_eq_two_mul_choose, two_mul] at h
  have hb : Nat.log p (m + m) < max (Nat.log p (m + m)) i + 1 := by
    have := le_max_left (Nat.log p (m + m)) i
    omega
  have h1 := hp.emultiplicity_choose' (n := m) (k := m) hb
  rw [emultiplicity_eq_zero.mpr h] at h1
  have h2 : ((Finset.Ico 1 (max (Nat.log p (m + m)) i + 1)).filter
      (fun j => p ^ j ≤ m % p ^ j + m % p ^ j)).card = 0 := by
    exact_mod_cast h1.symm
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff] at h2
  have h3 := h2 (x := i) (Finset.mem_Ico.mpr ⟨hi, by
    have := le_max_right (Nat.log p (m + m)) i
    omega⟩)
  omega

lemma digit_count {p : ℕ} (hp : 2 ≤ p) : ∀ (t : ℕ) (S : Finset ℕ),
    (∀ r ∈ S, r < p ^ (t + 1) ∧ p ∣ r ∧
      ∀ i, 1 ≤ i → i ≤ t + 1 → 2 * (r % p ^ i) < p ^ i) →
    S.card ≤ ((p + 1) / 2) ^ t := by
  intro t
  induction t with
  | zero =>
    intro S hS
    have hsub : S ⊆ {0} := by
      intro r hr
      obtain ⟨h1, h2, -⟩ := hS r hr
      rw [zero_add, pow_one] at h1
      rw [Finset.mem_singleton]
      exact Nat.eq_zero_of_dvd_of_lt h2 h1
    simpa using Finset.card_le_card hsub
  | succ t ih =>
    intro S hS
    have hpos : 0 < p ^ (t + 1) := Nat.pos_of_ne_zero (pow_ne_zero _ (by omega))
    have hT := ih (S.image (· % p ^ (t + 1))) (by
      intro r hr
      obtain ⟨s, hs, rfl⟩ := Finset.mem_image.mp hr
      obtain ⟨h1, h2, h3⟩ := hS s hs
      refine ⟨Nat.mod_lt _ hpos,
        (Nat.dvd_mod_iff (dvd_pow_self p (Nat.succ_ne_zero t))).mpr h2, ?_⟩
      intro i hi1 hi2
      rw [Nat.mod_mod_of_dvd _ (pow_dvd_pow p hi2)]
      exact h3 i hi1 (by omega))
    have hinj : S.card ≤
        ((S.image (· % p ^ (t + 1))) ×ˢ Finset.range ((p + 1) / 2)).card := by
      apply Finset.card_le_card_of_injOn (fun r => (r % p ^ (t + 1), r / p ^ (t + 1)))
      · intro r hr
        obtain ⟨h1, h2, h3⟩ := hS r hr
        have h4 := h3 (t + 1 + 1) (by omega) le_rfl
        rw [Nat.mod_eq_of_lt h1] at h4
        have h5 : r / p ^ (t + 1) * p ^ (t + 1) ≤ r := Nat.div_mul_le_self _ _
        have h6 : 2 * (r / p ^ (t + 1)) < p := by
          by_contra hc
          have hc := not_lt.mp hc
          have h7 : p * p ^ (t + 1) ≤ 2 * (r / p ^ (t + 1)) * p ^ (t + 1) :=
            Nat.mul_le_mul_right _ hc
          have h8 : p ^ (t + 1 + 1) = p ^ (t + 1) * p := pow_succ _ _
          nlinarith
        have h : (r % p ^ (t + 1), r / p ^ (t + 1)) ∈
            ((S.image (· % p ^ (t + 1))) ×ˢ Finset.range ((p + 1) / 2)) :=
          Finset.mem_product.mpr ⟨Finset.mem_image.mpr ⟨r, hr, rfl⟩,
            Finset.mem_range.mpr (by omega)⟩
        exact h
      · intro a ha b hb hab
        simp only [Prod.mk.injEq] at hab
        have ha' := Nat.mod_add_div a (p ^ (t + 1))
        have hb' := Nat.mod_add_div b (p ^ (t + 1))
        rw [hab.1, hab.2] at ha'
        exact ha'.symm.trans hb'
    rw [Finset.card_product, Finset.card_range] at hinj
    calc S.card ≤ _ := hinj
      _ ≤ ((p + 1) / 2) ^ t * ((p + 1) / 2) := Nat.mul_le_mul_right _ hT
      _ = ((p + 1) / 2) ^ (t + 1) := (pow_succ _ _).symm

lemma sq_bound {p : ℕ} (hp : 2 ≤ p) : 2 * ((p + 1) / 2) ^ 2 ≤ p ^ 2 := by
  rcases Nat.lt_or_ge p 3 with h | h
  · have h2 : p = 2 := by omega
    subst h2
    norm_num
  · have h1 : 2 * ((p + 1) / 2) ≤ p + 1 := Nat.mul_div_le _ _
    generalize (p + 1) / 2 = a at h1 ⊢
    have h3 : (2 * a) * (2 * a) ≤ (p + 1) * (p + 1) := Nat.mul_le_mul h1 h1
    have h4 : 3 * p ≤ p * p := Nat.mul_le_mul_right p h
    nlinarith

lemma pow_bound {p : ℕ} (hp : 2 ≤ p) (t : ℕ) :
    ((p + 1) / 2) ^ t * 2 ^ (t / 2) ≤ p ^ t := by
  have ha : (p + 1) / 2 ≤ p := by omega
  have hsq := sq_bound hp
  have key : ∀ t : ℕ, ((p + 1) / 2) ^ t * 2 ^ (t / 2) ≤ p ^ t ∧
      ((p + 1) / 2) ^ (t + 1) * 2 ^ ((t + 1) / 2) ≤ p ^ (t + 1) := by
    intro t
    induction t with
    | zero => exact ⟨by simp, by simpa using ha⟩
    | succ t ih =>
      refine ⟨ih.2, ?_⟩
      have e0 : (t + 1 + 1) / 2 = t / 2 + 1 := by omega
      have e1 : ((p + 1) / 2) ^ (t + 1 + 1) * 2 ^ (t / 2 + 1) =
          (((p + 1) / 2) ^ t * 2 ^ (t / 2)) * (2 * ((p + 1) / 2) ^ 2) := by ring
      have e2 : p ^ (t + 1 + 1) = p ^ t * p ^ 2 := by ring
      rw [e0, e1, e2]
      exact Nat.mul_le_mul ih.1 hsq
  exact (key t).1

lemma main_count {p X t : ℕ} (hp : p.Prime) (S : Finset ℕ)
    (hS : ∀ m ∈ S, m ≤ X ∧ p ∣ m ∧ ¬ p ∣ m.centralBinom) :
    S.card ≤ (X / p ^ (t + 1) + 1) * ((p + 1) / 2) ^ t := by
  have hN : 0 < p ^ (t + 1) := Nat.pos_of_ne_zero (pow_ne_zero _ hp.ne_zero)
  have hT := digit_count hp.two_le t (S.image (· % p ^ (t + 1))) (by
    intro r hr
    obtain ⟨m, hm, rfl⟩ := Finset.mem_image.mp hr
    obtain ⟨h1, h2, h3⟩ := hS m hm
    refine ⟨Nat.mod_lt _ hN,
      (Nat.dvd_mod_iff (dvd_pow_self p (Nat.succ_ne_zero t))).mpr h2, ?_⟩
    intro i hi1 hi2
    rw [Nat.mod_mod_of_dvd _ (pow_dvd_pow p hi2)]
    exact kummer hp h3 i hi1)
  have hinj : S.card ≤
      (Finset.range (X / p ^ (t + 1) + 1) ×ˢ (S.image (· % p ^ (t + 1)))).card := by
    apply Finset.card_le_card_of_injOn (fun m => (m / p ^ (t + 1), m % p ^ (t + 1)))
    · intro m hm
      have h : (m / p ^ (t + 1), m % p ^ (t + 1)) ∈
          (Finset.range (X / p ^ (t + 1) + 1) ×ˢ (S.image (· % p ^ (t + 1)))) :=
        Finset.mem_product.mpr
          ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right (hS m hm).1)),
            Finset.mem_image.mpr ⟨m, hm, rfl⟩⟩
      exact h
    · intro a ha b hb hab
      simp only [Prod.mk.injEq] at hab
      have ha' := Nat.mod_add_div a (p ^ (t + 1))
      have hb' := Nat.mod_add_div b (p ^ (t + 1))
      rw [hab.1, hab.2] at ha'
      exact ha'.symm.trans hb'
  rw [Finset.card_product, Finset.card_range] at hinj
  exact hinj.trans (Nat.mul_le_mul_left _ hT)

end Go1

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R5_H3_R2_H2_R1_H1_R1.H1 := by
  intro X p hp hpX
  have hp2 := hp.two_le
  have hL : 1 ≤ Nat.log p X := Nat.log_pos hp.one_lt hpX
  obtain ⟨t, ht⟩ : ∃ t, Nat.log p X = t + 1 := ⟨Nat.log p X - 1, by omega⟩
  rw [ht, Nat.add_sub_cancel]
  have hN : 0 < p ^ (t + 1) := Nat.pos_of_ne_zero (pow_ne_zero _ hp.ne_zero)
  have hle : p ^ (t + 1) ≤ X := by
    rw [← ht]
    exact Nat.pow_log_le_self p (by omega)
  have hq1 : 1 ≤ X / p ^ (t + 1) := (Nat.one_le_div_iff hN).mpr hle
  have hqX : X / p ^ (t + 1) * p ^ t ≤ X / p := by
    rw [Nat.le_div_iff_mul_le (by omega)]
    calc X / p ^ (t + 1) * p ^ t * p = X / p ^ (t + 1) * p ^ (t + 1) := by ring
      _ ≤ X := Nat.div_mul_le_self _ _
  rw [Nat.le_div_iff_mul_le (by positivity)]
  refine le_trans (Nat.mul_le_mul_right (2 ^ (t / 2))
    (?_ : _ ≤ (X / p ^ (t + 1) + 1) * ((p + 1) / 2) ^ t)) ?_
  · apply Go1.main_count hp
    intro m hm
    obtain ⟨h1, h2, h3⟩ := Finset.mem_filter.mp hm
    exact ⟨(Finset.mem_Icc.mp h1).2, h2, h3⟩
  · have h9 : p ^ t ≤ X / p ^ (t + 1) * p ^ t := Nat.le_mul_of_pos_left _ hq1
    calc (X / p ^ (t + 1) + 1) * ((p + 1) / 2) ^ t * 2 ^ (t / 2)
        = (X / p ^ (t + 1) + 1) * (((p + 1) / 2) ^ t * 2 ^ (t / 2)) := by ring
      _ ≤ (X / p ^ (t + 1) + 1) * p ^ t := Nat.mul_le_mul_left _ (Go1.pow_bound hp2 t)
      _ = X / p ^ (t + 1) * p ^ t + p ^ t := by ring
      _ ≤ X / p ^ (t + 1) * p ^ t + X / p ^ (t + 1) * p ^ t := Nat.add_le_add_left h9 _
      _ = 2 * (X / p ^ (t + 1) * p ^ t) := by ring
      _ ≤ 2 * (X / p) := Nat.mul_le_mul_left _ hqX
