import OMAStatements.S_oeis_a083557
import Mathlib

/-!
# Reduction oeis-a083557.R1 (orbits of x ↦ gpf(3x + 2) are eventually periodic)

Proved here:
* the three cycles of the map: 2 ↦ 2; the 19-cycle through 5
  (5, 17, 53, 23, 71, 43, 131, 79, 239, 719, 127, 383, 1151, 691, 83, 251, 151, 13, 41);
  and the 5-cycle through 167 (167, 503, 1511, 907, 389);
* an orbit that reaches 2, 5 or 167 is eventually periodic, with period 95.
What is left: every start below 10000 reaches 2, 5 or 167 (H1, a finite check, done
by computer for all starts below 20000), and every start m at least 10000 eventually
drops below m (H2, checked by computer for starts below 300000); strong induction on m
then brings every orbit below 10000.
-/

namespace OMA.R_oeis_a083557_R1

open OMA.S_oeis_a083557

/-- Every start below 10000 reaches one of 2, 5, 167. -/
def H1 : Prop := ∀ m : ℕ, 0 < m → m < 10000 →
  ∃ n : ℕ, OMA.S_oeis_a083557.orbit m n = 2 ∨ OMA.S_oeis_a083557.orbit m n = 5 ∨
    OMA.S_oeis_a083557.orbit m n = 167

/-- Every start at least 10000 eventually drops below itself. -/
def H2 : Prop := ∀ m : ℕ, 10000 ≤ m →
  ∃ n : ℕ, 0 < OMA.S_oeis_a083557.orbit m n ∧ OMA.S_oeis_a083557.orbit m n < m

theorem orbit_add (m a b : ℕ) :
    OMA.S_oeis_a083557.orbit m (a + b) =
      OMA.S_oeis_a083557.orbit (OMA.S_oeis_a083557.orbit m a) b := by
  induction b with
  | zero => rfl
  | succ b ih =>
    show OMA.S_oeis_a083557.gpf (3 * OMA.S_oeis_a083557.orbit m (a + b) + 2) =
      OMA.S_oeis_a083557.gpf (3 * OMA.S_oeis_a083557.orbit (OMA.S_oeis_a083557.orbit m a) b + 2)
    rw [ih]

theorem orbit_mul (c L k : ℕ) (h : OMA.S_oeis_a083557.orbit c L = c) :
    OMA.S_oeis_a083557.orbit c (L * k) = c := by
  induction k with
  | zero => rfl
  | succ k ih => rw [Nat.mul_succ, orbit_add, ih, h]

theorem gpf_step (x p r : ℕ) (hp : p.Prime) (hn : 3 * x + 2 = p * r) (hr : 0 < r)
    (hmax : ∀ q : ℕ, q.Prime → q ∣ r → q ≤ p) :
    OMA.S_oeis_a083557.gpf (3 * x + 2) = p := by
  unfold OMA.S_oeis_a083557.gpf
  apply le_antisymm
  · apply Finset.sup_le
    intro q hq
    rw [Nat.mem_primeFactors] at hq
    obtain ⟨hq, hqd, _⟩ := hq
    rw [hn] at hqd
    rcases (Nat.Prime.dvd_mul hq).1 hqd with h | h
    · exact Nat.le_of_dvd hp.pos h
    · exact hmax q hq h
  · have hne : 3 * x + 2 ≠ 0 := by omega
    have hd : p ∣ 3 * x + 2 := by rw [hn]; exact dvd_mul_right p r
    have hmem : p ∈ (3 * x + 2).primeFactors := Nat.mem_primeFactors.2 ⟨hp, hd, hne⟩
    exact Finset.le_sup (f := id) hmem

theorem step (x y n k : ℕ) (hk : k = n + 1) (h : OMA.S_oeis_a083557.gpf (3 * x + 2) = y) :
    OMA.S_oeis_a083557.orbit x k = OMA.S_oeis_a083557.orbit y n := by
  subst hk
  rw [Nat.add_comm, orbit_add]
  show OMA.S_oeis_a083557.orbit (OMA.S_oeis_a083557.gpf (3 * x + 2)) n = _
  rw [h]

theorem cyc_2 : OMA.S_oeis_a083557.orbit 2 1 = 2 := by
  rw [step 2 2 0 1 rfl (gpf_step 2 2 4 (by norm_num) (by norm_num) (by norm_num)
    (by
      intro q hq h
      have hq' := Nat.le_of_dvd (by norm_num) h
      interval_cases q <;> first | omega | (norm_num at hq) | (norm_num at h)))]
  all_goals rfl

theorem cyc_5 : OMA.S_oeis_a083557.orbit 5 19 = 5 := by
  rw [step 5 17 18 19 rfl (gpf_step 5 17 1 (by norm_num) (by norm_num) (by norm_num)
    (fun q _ h => le_trans (Nat.le_of_dvd (by norm_num) h) (by norm_num)))]
  rw [step 17 53 17 18 rfl (gpf_step 17 53 1 (by norm_num) (by norm_num) (by norm_num)
    (fun q _ h => le_trans (Nat.le_of_dvd (by norm_num) h) (by norm_num)))]
  rw [step 53 23 16 17 rfl (gpf_step 53 23 7 (by norm_num) (by norm_num) (by norm_num)
    (fun q _ h => le_trans (Nat.le_of_dvd (by norm_num) h) (by norm_num)))]
  rw [step 23 71 15 16 rfl (gpf_step 23 71 1 (by norm_num) (by norm_num) (by norm_num)
    (fun q _ h => le_trans (Nat.le_of_dvd (by norm_num) h) (by norm_num)))]
  rw [step 71 43 14 15 rfl (gpf_step 71 43 5 (by norm_num) (by norm_num) (by norm_num)
    (fun q _ h => le_trans (Nat.le_of_dvd (by norm_num) h) (by norm_num)))]
  rw [step 43 131 13 14 rfl (gpf_step 43 131 1 (by norm_num) (by norm_num) (by norm_num)
    (fun q _ h => le_trans (Nat.le_of_dvd (by norm_num) h) (by norm_num)))]
  rw [step 131 79 12 13 rfl (gpf_step 131 79 5 (by norm_num) (by norm_num) (by norm_num)
    (fun q _ h => le_trans (Nat.le_of_dvd (by norm_num) h) (by norm_num)))]
  rw [step 79 239 11 12 rfl (gpf_step 79 239 1 (by norm_num) (by norm_num) (by norm_num)
    (fun q _ h => le_trans (Nat.le_of_dvd (by norm_num) h) (by norm_num)))]
  rw [step 239 719 10 11 rfl (gpf_step 239 719 1 (by norm_num) (by norm_num) (by norm_num)
    (fun q _ h => le_trans (Nat.le_of_dvd (by norm_num) h) (by norm_num)))]
  rw [step 719 127 9 10 rfl (gpf_step 719 127 17 (by norm_num) (by norm_num) (by norm_num)
    (fun q _ h => le_trans (Nat.le_of_dvd (by norm_num) h) (by norm_num)))]
  rw [step 127 383 8 9 rfl (gpf_step 127 383 1 (by norm_num) (by norm_num) (by norm_num)
    (fun q _ h => le_trans (Nat.le_of_dvd (by norm_num) h) (by norm_num)))]
  rw [step 383 1151 7 8 rfl (gpf_step 383 1151 1 (by norm_num) (by norm_num) (by norm_num)
    (fun q _ h => le_trans (Nat.le_of_dvd (by norm_num) h) (by norm_num)))]
  rw [step 1151 691 6 7 rfl (gpf_step 1151 691 5 (by norm_num) (by norm_num) (by norm_num)
    (fun q _ h => le_trans (Nat.le_of_dvd (by norm_num) h) (by norm_num)))]
  rw [step 691 83 5 6 rfl (gpf_step 691 83 25 (by norm_num) (by norm_num) (by norm_num)
    (fun q _ h => le_trans (Nat.le_of_dvd (by norm_num) h) (by norm_num)))]
  rw [step 83 251 4 5 rfl (gpf_step 83 251 1 (by norm_num) (by norm_num) (by norm_num)
    (fun q _ h => le_trans (Nat.le_of_dvd (by norm_num) h) (by norm_num)))]
  rw [step 251 151 3 4 rfl (gpf_step 251 151 5 (by norm_num) (by norm_num) (by norm_num)
    (fun q _ h => le_trans (Nat.le_of_dvd (by norm_num) h) (by norm_num)))]
  rw [step 151 13 2 3 rfl (gpf_step 151 13 35 (by norm_num) (by norm_num) (by norm_num)
    (by
      intro q hq h
      have hq' := Nat.le_of_dvd (by norm_num) h
      interval_cases q <;> first | omega | (norm_num at hq) | (norm_num at h)))]
  rw [step 13 41 1 2 rfl (gpf_step 13 41 1 (by norm_num) (by norm_num) (by norm_num)
    (fun q _ h => le_trans (Nat.le_of_dvd (by norm_num) h) (by norm_num)))]
  rw [step 41 5 0 1 rfl (gpf_step 41 5 25 (by norm_num) (by norm_num) (by norm_num)
    (by
      intro q hq h
      have hq' := Nat.le_of_dvd (by norm_num) h
      interval_cases q <;> first | omega | (norm_num at hq) | (norm_num at h)))]
  all_goals rfl

theorem cyc_167 : OMA.S_oeis_a083557.orbit 167 5 = 167 := by
  rw [step 167 503 4 5 rfl (gpf_step 167 503 1 (by norm_num) (by norm_num) (by norm_num)
    (fun q _ h => le_trans (Nat.le_of_dvd (by norm_num) h) (by norm_num)))]
  rw [step 503 1511 3 4 rfl (gpf_step 503 1511 1 (by norm_num) (by norm_num) (by norm_num)
    (fun q _ h => le_trans (Nat.le_of_dvd (by norm_num) h) (by norm_num)))]
  rw [step 1511 907 2 3 rfl (gpf_step 1511 907 5 (by norm_num) (by norm_num) (by norm_num)
    (fun q _ h => le_trans (Nat.le_of_dvd (by norm_num) h) (by norm_num)))]
  rw [step 907 389 1 2 rfl (gpf_step 907 389 7 (by norm_num) (by norm_num) (by norm_num)
    (fun q _ h => le_trans (Nat.le_of_dvd (by norm_num) h) (by norm_num)))]
  rw [step 389 167 0 1 rfl (gpf_step 389 167 7 (by norm_num) (by norm_num) (by norm_num)
    (fun q _ h => le_trans (Nat.le_of_dvd (by norm_num) h) (by norm_num)))]
  all_goals rfl

theorem periodic_of (m N : ℕ)
    (h : OMA.S_oeis_a083557.orbit m N = 2 ∨ OMA.S_oeis_a083557.orbit m N = 5 ∨
      OMA.S_oeis_a083557.orbit m N = 167) :
    ∃ N p : ℕ, 0 < p ∧ ∀ n, N ≤ n →
      OMA.S_oeis_a083557.orbit m (n + p) = OMA.S_oeis_a083557.orbit m n := by
  have hc : OMA.S_oeis_a083557.orbit (OMA.S_oeis_a083557.orbit m N) 95 =
      OMA.S_oeis_a083557.orbit m N := by
    rcases h with h | h | h <;> rw [h]
    · simpa using orbit_mul 2 1 95 cyc_2
    · simpa using orbit_mul 5 19 5 cyc_5
    · simpa using orbit_mul 167 5 19 cyc_167
  refine ⟨N, 95, by norm_num, ?_⟩
  intro n hn
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hn
  rw [show N + j + 95 = N + 95 + j by ring, orbit_add m (N + 95) j, orbit_add m N 95, hc]
  exact (orbit_add m N j).symm

theorem reach_small (h2 : H2) : ∀ m : ℕ, 0 < m →
    ∃ n : ℕ, 0 < OMA.S_oeis_a083557.orbit m n ∧ OMA.S_oeis_a083557.orbit m n < 10000 := by
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    intro hm
    by_cases hb : m < 10000
    · exact ⟨0, hm, hb⟩
    · obtain ⟨n0, hpos, hlt⟩ := h2 m (by omega)
      obtain ⟨n1, hp1, hl1⟩ := ih _ hlt hpos
      refine ⟨n0 + n1, ?_, ?_⟩
      · rw [orbit_add]; exact hp1
      · rw [orbit_add]; exact hl1

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a083557.main := by
  intro h1 h2 m hm
  obtain ⟨n0, hpos, hlt⟩ := reach_small h2 m hm
  obtain ⟨n, hn⟩ := h1 _ hpos hlt
  rw [← orbit_add] at hn
  exact periodic_of m (n0 + n) hn

end OMA.R_oeis_a083557_R1
