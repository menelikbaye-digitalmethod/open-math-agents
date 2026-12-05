import OMAReductions.R_oeis_a339991_R1

-- Reduction oeis-a339991.R1.H2.R1 of step oeis-a339991.R1.H2
-- Credit: @Alewawa

namespace OMA.R_oeis_a339991_R1_H2_R1

open OMA.S_oeis_a339991
open OMA.R_oeis_a339991_R1 (f_even f_comp)

/-- Every orbit starting at a prime congruent to 3 modulo 4 is bounded. -/
def H1 : Prop :=
  ∀ p : ℕ, p.Prime → p % 4 = 3 → ∃ B : ℕ, ∀ j : ℕ, f^[j] p ≤ B

/-- No odd prime on such an orbit is periodic. -/
def H2 : Prop :=
  ∀ p : ℕ, p.Prime → p % 4 = 3 →
    ∀ j k : ℕ, 0 < k → (f^[j] p) % 2 = 1 → (f^[j] p).Prime →
      f^[k] (f^[j] p) ≠ f^[j] p

private lemma step_pos {n : ℕ} (hn : 1 < n) : 0 < f n := by
  by_cases he : n % 2 = 0
  · rw [f_even n he]
    omega
  have ho : n % 2 = 1 := by omega
  by_cases hp : n.Prime
  · have hnEven : ¬ Even n := by
      rw [Nat.not_even_iff_odd]
      exact Nat.odd_iff.mpr ho
    rw [f, if_neg hnEven, if_pos hp]
    have hsq : 1 < n ^ 2 := Nat.one_lt_pow (by decide) hn
    omega
  · rw [f_comp n ho hp]
    omega

theorem main : H1 → H2 → OMA.R_oeis_a339991_R1.H2 := by
  classical
  intro hb hc p hp hp4
  by_contra! havoid
  have hlarge : ∀ i : ℕ, 1 < f^[i] p := by
    intro i
    induction i with
    | zero => simpa using hp.one_lt
    | succ i hi =>
      have hpos : 0 < f (f^[i] p) := step_pos hi
      have hne : f (f^[i] p) ≠ 1 := by
        simpa only [Function.iterate_succ_apply'] using havoid (i + 1)
      rw [Function.iterate_succ_apply']
      omega
  obtain ⟨B, hB⟩ := hb p hp hp4
  let orbit (i : ℕ) : Fin (B + 1) := ⟨f^[i] p, Nat.lt_succ_of_le (hB i)⟩
  have hrepeat : ∃ i j : ℕ, i < j ∧ f^[i] p = f^[j] p := by
    obtain ⟨a, b, hab, heq⟩ := Finite.exists_ne_map_eq_of_infinite orbit
    have heq' : f^[a] p = f^[b] p := congrArg Fin.val heq
    rcases lt_or_gt_of_ne hab with hlt | hgt
    · exact ⟨a, b, hlt, heq'⟩
    · exact ⟨b, a, hgt, heq'.symm⟩
  obtain ⟨i, j, hij, heq⟩ := hrepeat
  let d := j - i
  have hd : 0 < d := by omega
  have hdi : d + i = j := by omega
  have hperiod : ∃ q : ℕ, (∃ t : ℕ, f^[t] p = q) ∧ f^[d] q = q := by
    refine ⟨f^[i] p, ⟨i, rfl⟩, ?_⟩
    rw [← Function.iterate_add_apply, hdi]
    exact heq.symm
  let q := Nat.find hperiod
  have hq : (∃ t : ℕ, f^[t] p = q) ∧ f^[d] q = q := Nat.find_spec hperiod
  obtain ⟨⟨t, ht⟩, hret⟩ := hq
  have hq_large : 1 < q := by
    rw [← ht]
    exact hlarge t
  have hmin : q ≤ f q := by
    apply Nat.find_min' hperiod
    constructor
    · exact ⟨t + 1, by rw [Function.iterate_succ_apply', ht]⟩
    · rw [← Function.iterate_succ_apply, Function.iterate_succ_apply', hret]
  have ho : q % 2 = 1 := by
    by_contra hn
    rw [f_even q (by omega)] at hmin
    omega
  have hprime : q.Prime := by
    by_contra hn
    rw [f_comp q ho hn] at hmin
    omega
  have hforbid := hc p hp hp4 t d hd
  rw [ht] at hforbid
  exact hforbid ho hprime hret

end OMA.R_oeis_a339991_R1_H2_R1
