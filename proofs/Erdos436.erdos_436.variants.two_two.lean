import FormalConjectures.ErdosProblems.«436»

/-! The bound comes from small squares and is attained on a prime progression. -/

open Erdos436 Filter

lemma OMA.nz {p a : ℕ} (ha : 0 < a) (hp : a < p) : (a : ZMod p) ≠ 0 := fun h =>
  hp.not_ge (Nat.le_of_dvd ha ((ZMod.natCast_eq_zero_iff a p).1 h))

lemma OMA.qs {p a : ℕ} (h : IsPowerResidue 2 p a) : IsSquare (a : ZMod p) :=
  let ⟨_, x, h⟩ := h; ⟨x, by rw [← h, sq]⟩

lemma OMA.rs {p a : ℕ} (hz : (a : ZMod p) ≠ 0) (h : IsSquare (a : ZMod p)) : IsPowerResidue 2 p a :=
  let ⟨x, h⟩ := h; ⟨hz, x, by rw [h, sq]⟩

lemma OMA.sm {p a b : ℕ} (hsq : b ^ 2 = a := by decide) (ha : 0 < a := by decide)
    (hp : a < p := by omega) : IsPowerResidue 2 p a :=
  OMA.rs (OMA.nz ha hp) ⟨b, by rw [← hsq]; push_cast; ring⟩

lemma OMA.pb {p : ℕ} (n : ℕ) (h₀ : IsPowerResidue 2 p n) (h₁ : IsPowerResidue 2 p (n + 1))
    (hn : 1 ≤ n := by decide) : r 2 2 p ≤ n :=
  iInf₂_le n ⟨hn, fun i hi => by interval_cases i; exacts [h₀, h₁]⟩

lemma OMA.up (p : ℕ) (hp : p.Prime) (h : 10 < p) : r 2 2 p ≤ 9 := by
  have := Fact.mk hp
  by_cases h2 : IsPowerResidue 2 p 2
  · exact (OMA.pb 1 (OMA.sm (b := 1)) h2).trans (by decide)
  by_cases h3 : IsPowerResidue 2 p 3
  · exact (OMA.pb 3 h3 (OMA.sm (b := 2))).trans (by decide)
  by_cases h5 : IsPowerResidue 2 p 5
  · exact (OMA.pb 4 (OMA.sm (b := 2)) h5).trans (by decide)
  have z := OMA.nz (p := p) (a := 10) (by decide) (by omega)
  refine OMA.pb 9 (OMA.sm (b := 3)) (OMA.rs z ((quadraticChar_one_iff_isSquare z).1 ?_))
  rw [show (10 : ℕ) = 2 * 5 from rfl, Nat.cast_mul, map_mul,
    quadraticChar_neg_one_iff_not_isSquare.2 (mt (OMA.rs (OMA.nz (by decide) (by omega))) h2),
    quadraticChar_neg_one_iff_not_isSquare.2 (mt (OMA.rs (OMA.nz (by decide) (by omega))) h5)]
  rfl

lemma OMA.nr {p q a : ℕ} [Fact p.Prime] [Fact q.Prime] (hp4 : p % 4 = 1) (hmod : p ≡ a [MOD q])
    (hq : q ≠ 2 := by decide)
    (hno : ¬ IsSquare (a : ZMod q) := by rw [isSquare_iff_exists_sq]; decide) :
    ¬ IsPowerResidue 2 p q := fun hr =>
  hno (((ZMod.natCast_eq_natCast_iff p a q).2 hmod) ▸
    (ZMod.exists_sq_eq_prime_iff_of_mod_four_eq_one hp4 hq).1 (OMA.qs hr))

lemma OMA.low (p : ℕ) (hp : p.Prime) (h10 : 10 < p) (hpmod : p ≡ 437 [MOD 840]) : 9 ≤ r 2 2 p := by
  have := Fact.mk hp
  let : Fact (Nat.Prime 5) := ⟨by decide⟩
  let : Fact (Nat.Prime 7) := ⟨by decide⟩
  unfold Nat.ModEq at hpmod
  have s2 : ¬ IsSquare (2 : ZMod p) := fun h => by
    have := (ZMod.exists_sq_eq_two_iff (by omega : p ≠ 2)).1 h
    omega
  have h2 : ¬ IsPowerResidue 2 p 2 := fun h => s2 (by simpa using OMA.qs h)
  have h3 : ¬ IsPowerResidue 2 p 3 := OMA.nr (q := 3) (a := 2) (by omega) (by unfold Nat.ModEq; omega)
  have h5 : ¬ IsPowerResidue 2 p 5 := OMA.nr (q := 5) (a := 2) (by omega) (by unfold Nat.ModEq; omega)
  have h7 : ¬ IsPowerResidue 2 p 7 := OMA.nr (q := 7) (a := 3) (by omega) (by unfold Nat.ModEq; omega)
  have h8 : ¬ IsPowerResidue 2 p 8 := fun h => s2 (by
    obtain ⟨x, hx⟩ := OMA.qs h
    have : (2 : ZMod p) ≠ 0 := by simpa using OMA.nz (p := p) (a := 2) (by decide) (by omega)
    refine ⟨x / 2, ?_⟩
    field_simp
    simp at hx
    linear_combination hx)
  refine le_iInf₂ fun n ⟨hn, h⟩ => ?_
  have a0 := h 0 (by decide)
  have a1 := h 1 (by decide)
  have : 9 ≤ n := by
    by_contra hlt
    interval_cases n <;> simp only [Nat.reduceAdd, add_zero] at a0 a1 <;> contradiction
  exact_mod_cast this

theorem OMA.solution : type_of% @Erdos436.erdos_436.variants.two_two := by
  rw [runLimsup, limsup_eq]
  apply le_antisymm
  · exact sInf_le (eventually_inf_principal.2 ((eventually_ge_atTop 11).mono fun p hp hq => OMA.up p hq (by omega)))
  · refine le_sInf fun b hb => ?_
    obtain ⟨B, hB⟩ := eventually_atTop.1 (eventually_inf_principal.1 hb)
    obtain ⟨p, hp, hprime, hmod⟩ := Nat.forall_exists_prime_gt_and_modEq (max B 10)
      (q := 840) (a := 437) (by decide) (by decide)
    exact (OMA.low p hprime ((le_max_right B 10).trans_lt hp) hmod).trans
      (hB p ((le_max_left B 10).trans hp.le) hprime)
