import OMAStatements.S_oeis_a060715
import Mathlib

/-!
For a prime p the divisor process produces every integer from 1 through p−1.
For each 1 < d < p its predecessor e = d − p % d lies strictly between 0 and d,
and p + e is the next multiple of d after p. This gives the reverse inclusion
by strong induction. Translation by p then identifies the two sets counted.
-/
namespace PrimeDivisorCount
open OMA.S_oeis_a060715

private lemma proper_bound {p t d : ℕ} (ht : t < 2*p) (hdt : d ∣ t)
    (hd : d < t) : 1 ≤ d ∧ d < p := by
  obtain ⟨k, rfl⟩ := hdt
  have hk : 2 ≤ k := by
    by_contra! h
    interval_cases k <;> simp_all
  have hle := Nat.mul_le_mul_left d hk
  have hpos : d ≠ 0 := by rintro rfl; simp at hd
  omega

theorem generated {p : ℕ} (hp : p.Prime) :
    D p = {d | 1 ≤ d ∧ d < p} := by
  have hp2 := hp.two_le
  ext d
  constructor
  · intro hd
    apply (Set.mem_sInter.mp hd) {e | 1 ≤ e ∧ e < p}
    constructor
    · intro e he hel
      exact proper_bound (by omega : p + 1 < 2*p) he hel
    · rintro e ⟨_, he⟩ f hf hfl
      exact proper_bound (by omega : p + e < 2*p) hf hfl
  · rintro ⟨hd, hdp⟩
    apply Set.mem_sInter.mpr
    rintro S ⟨hbase, hclose⟩
    induction d using Nat.strong_induction_on with
    | h d ih =>
      by_cases hone : d = 1
      · subst d; exact hbase 1 (one_dvd _) (by omega)
      · have hnd : ¬ d ∣ p := by
          intro h
          rcases (Nat.dvd_prime hp).mp h with h | h <;> omega
        have hrem : 0 < p % d := Nat.pos_of_ne_zero (fun h => hnd (Nat.dvd_of_mod_eq_zero h))
        have hlt := Nat.mod_lt p (by omega : 0 < d)
        let e := d - p%d
        have hpred : e ∈ S := ih e (by dsimp [e]; omega) (by dsimp [e]; omega) (by dsimp [e]; omega)
        apply hclose e hpred d _ (by dsimp [e]; omega)
        refine ⟨p/d+1, ?_⟩
        rw [Nat.mul_add, Nat.mul_one]
        have := Nat.mod_add_div p d
        dsimp [e]; omega

end PrimeDivisorCount

theorem OMA.solution : type_of% @OMA.S_oeis_a060715.main := by
  intro p hp
  unfold OMA.S_oeis_a060715.a OMA.S_oeis_a060715.primeSums
  rw [PrimeDivisorCount.generated hp, ← Set.ncard_coe_finset]
  symm
  apply Set.ncard_congr (fun d _ => p+d)
  · rintro d ⟨⟨hd, hdp⟩, hprime⟩
    exact Finset.mem_filter.mpr ⟨Finset.mem_Ioo.mpr (by omega),hprime⟩
  · intros; omega
  · intro x hx
    obtain ⟨hI,hprime⟩ := Finset.mem_filter.mp hx
    obtain ⟨hpx, hxp⟩ := Finset.mem_Ioo.mp hI
    have he : p + (x - p) = x := by omega
    refine ⟨x-p, ⟨⟨by omega,by omega⟩,?_⟩,he⟩
    rwa [he]
