import OMAStatements.S_oeis_a214016
import Mathlib

namespace OMA.R_oeis_a214016_R1

open OMA.S_oeis_a214016

/-- Unbounded counts of prime pairs p, 2p-1 (Cunningham pairs of the second kind). -/
def H1 : Prop := ∀ B : ℕ, ∃ X : ℕ,
    B < ((Finset.range X).filter (fun p => p.Prime ∧ (2*p-1).Prime)).card

/-- A positive share in the class 37 mod 60, allowing a bounded initial error. -/
def H2 : Prop := ∃ C : ℕ, ∀ X : ℕ,
    ((Finset.range X).filter (fun p => p.Prime ∧ (2*p-1).Prime)).card ≤
      C * (((Finset.range X).filter (fun p => p.Prime ∧ (2*p-1).Prime ∧ p%60=37)).card + 1)

lemma two_nonzero (p : ℕ) (h : 2 < p) : (2 : ZMod p) ≠ 0 := by
  intro he
  have hd : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp (by simpa using he)
  have := Nat.le_of_dvd (by decide : 0 < 2) hd
  omega

/-- At an odd prime pair q = 2p-1, the Fermat test on pq is exactly the
supplementary quadratic-residue test for 2 at q. -/
lemma poulet_iff {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (h : q+1=2*p)
    (hp2 : 2 < p) : IsPoulet (p*q) ↔ q%8=1 ∨ q%8=7 := by
  haveI : Fact p.Prime := ⟨hp⟩
  haveI : Fact q.Prime := ⟨hq⟩
  have hpq : p < q := by omega
  have cp := (Nat.coprime_primes hp hq).mpr hpq.ne
  have f₁ := ZMod.pow_card_sub_one_eq_one (two_nonzero p hp2)
  have f₂ := ZMod.pow_card_sub_one_eq_one (two_nonzero q (by omega))
  have he : p*q-1 = (p-1)*(2*p+1) := by
    obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hp.ne_zero
    have : q = 2*k+1 := by omega
    subst q
    simp only [Nat.succ_eq_add_one, Nat.add_sub_cancel]
    apply Nat.sub_eq_of_eq_add
    ring
  have he' : p*q-1 = (q-1)*p + q/2 := by
    have hqhalf : q/2 = p-1 := by omega
    rw [hqhalf]
    obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hp.ne_zero
    have : q = 2*k+1 := by omega
    subst q
    simp only [Nat.succ_eq_add_one, Nat.add_sub_cancel]
    apply Nat.sub_eq_of_eq_add
    ring
  have m₁ : 2^(p*q-1) ≡ 1 [MOD p] := by
    apply (ZMod.natCast_eq_natCast_iff _ _ _).mp
    push_cast
    rw [he, pow_mul, f₁, one_pow]
  have m₂ : (2^(p*q-1) ≡ 1 [MOD q]) ↔ q%8=1 ∨ q%8=7 := by
    rw [← ZMod.natCast_eq_natCast_iff]
    push_cast
    rw [he', pow_add, pow_mul, f₂, one_pow, one_mul,
      ← ZMod.euler_criterion q (two_nonzero q (by omega)),
      ZMod.exists_sq_eq_two_iff (by omega : q ≠ 2)]
  constructor
  · intro hm
    exact m₂.mp ((Nat.modEq_and_modEq_iff_modEq_mul cp).mpr hm.2.2).2
  · intro hs
    refine ⟨by nlinarith, ?_, (Nat.modEq_and_modEq_iff_modEq_mul cp).mp ⟨m₁, m₂.mpr hs⟩⟩
    exact Nat.not_prime_mul (by omega) (by omega)

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a214016.main := by
  rintro hab ⟨C, hdist⟩
  apply Set.infinite_of_forall_exists_gt
  intro B
  obtain ⟨X, hx⟩ := hab (C*(B+2))
  let s := (Finset.range X).filter (fun p => p.Prime ∧ (2*p-1).Prime ∧ p%60=37)
  have hc : B+1 < s.card := by
    by_contra! hsmall
    have := (hdist X).trans (Nat.mul_le_mul_left C (show s.card+1 ≤ B+2 by omega))
    omega
  have hex : ∃ p ∈ s, B < p := by
    by_contra! hb
    have hsub : s ⊆ Finset.range (B+1) := fun p hp =>
      Finset.mem_range.mpr (by have := hb p hp; omega)
    simpa using (not_le.mpr hc (by simpa using Finset.card_le_card hsub))
  obtain ⟨p, hps, hBp⟩ := hex
  obtain ⟨hp, hq, hr⟩ := (Finset.mem_filter.mp hps).2
  let n := p/60
  have hn : p=60*n+37 := by dsimp [n]; omega
  have hq' : 2*p-1=120*n+73 := by omega
  have hfac : quadratic n = p*(2*p-1) := by rw [hq', hn]; unfold quadratic; ring
  refine ⟨quadratic n, ⟨?_, n, rfl⟩, ?_⟩
  · rw [hfac]
    exact (poulet_iff hp hq (by omega) (by omega)).mpr (Or.inl (by omega))
  · rw [hfac]
    exact lt_of_lt_of_le hBp (Nat.le_mul_of_pos_right _ (by omega))

end OMA.R_oeis_a214016_R1
