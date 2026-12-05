import OMAReductions.R_oeis_a339991_R1

-- Reduction oeis-a339991.R1.H1.R1 of step oeis-a339991.R1.H1
-- Credit: @Alewawa

namespace OMA.R_oeis_a339991_R1_H1_R1

open OMA.S_oeis_a339991

/-- Each starting prime has arbitrarily late visits to a finite interval. -/
def H1 : Prop :=
  ∀ p : ℕ, p.Prime → p % 4 = 1 →
    ∃ B : ℕ, ∀ N : ℕ, ∃ k : ℕ, N ≤ k ∧ f^[k] p ≤ B

/-- An odd prime reachable from a starting prime cannot be the minimum of a cycle. -/
def H2 : Prop :=
  ∀ p : ℕ, p.Prime → p % 4 = 1 →
    ∀ q : ℕ, q.Prime → q % 2 = 1 →
      (∃ j : ℕ, f^[j] p = q) →
      (∀ k : ℕ, q ≤ f^[k] q) →
      ∀ t : ℕ, 0 < t → f^[t] q ≠ q

private lemma f_pos_of_two_le {n : ℕ} (hn : 2 ≤ n) : 0 < f n := by
  by_cases he : n % 2 = 0
  · rw [OMA.R_oeis_a339991_R1.f_even n he]
    omega
  by_cases hp : n.Prime
  · have hodd : ¬ Even n := fun h => he (Nat.even_iff.mp h)
    rw [f, if_neg hodd, if_pos hp, pow_two]
    have hsq : 2 * 2 ≤ n * n := Nat.mul_le_mul hn hn
    omega
  · rw [OMA.R_oeis_a339991_R1.f_comp n (by omega) hp]
    omega

theorem main : H1 → H2 → OMA.R_oeis_a339991_R1.H1 := by
  classical
  intro h1 h2 p hp hp4
  by_contra hmiss
  have hge (m : ℕ) : 2 ≤ f^[m] p := by
    induction m with
    | zero => simpa using hp.two_le
    | succ m ih =>
        change 2 ≤ f^[m.succ] p
        have hpos : 0 < f^[m.succ] p := by
          rw [Function.iterate_succ_apply']
          exact f_pos_of_two_le ih
        have hne : f^[m.succ] p ≠ 1 := fun heq => hmiss ⟨m.succ, heq⟩
        omega
  obtain ⟨B, hB⟩ := h1 p hp hp4
  let visits : Set ℕ := {k | f^[k] p ≤ B}
  have hInf : visits.Infinite := Set.infinite_of_forall_exists_gt fun n => by
    obtain ⟨k, hk, hvalue⟩ := hB (n + 1)
    exact ⟨k, hvalue, by omega⟩
  obtain ⟨i, -, j, -, hij, heq⟩ := hInf.exists_lt_map_eq_of_mapsTo
    (f := fun k => f^[k] p) (t := Set.Iic B) (fun _ hk => hk) (Set.finite_Iic B)
  let x := f^[i] p
  have hcycle : f^[j - i] x = x := by
    dsimp [x]
    rw [← Function.iterate_add_apply, Nat.sub_add_cancel hij.le, heq]
  have hx : ∃ m : ℕ, ∃ k : ℕ, f^[k] x = m := ⟨x, 0, rfl⟩
  let q := Nat.find hx
  obtain ⟨k, hk⟩ : ∃ k : ℕ, f^[k] x = q := Nat.find_spec hx
  have hmin (s : ℕ) : q ≤ f^[s] q := by
    apply Nat.find_min' hx
    exact ⟨s + k, by rw [Function.iterate_add_apply, hk]⟩
  have hq : f^[k + i] p = q := by
    rw [Function.iterate_add_apply]
    exact hk
  have hq2 : 2 ≤ q := hq ▸ hge (k + i)
  have hnext : q ≤ f q := by simpa using hmin 1
  have hodd : q % 2 = 1 := by
    by_contra hodd
    have he : q % 2 = 0 := by omega
    rw [OMA.R_oeis_a339991_R1.f_even q he] at hnext
    omega
  have hprime : q.Prime := by
    by_contra hc
    rw [OMA.R_oeis_a339991_R1.f_comp q hodd hc] at hnext
    omega
  have hreturn : f^[j - i] q = q := by
    rw [← hk, ← Function.iterate_add_apply, Nat.add_comm (j - i) k,
      Function.iterate_add_apply, hcycle]
  exact h2 p hp hp4 q hprime hodd ⟨k + i, hq⟩ hmin (j - i) (by omega) hreturn

end OMA.R_oeis_a339991_R1_H1_R1
