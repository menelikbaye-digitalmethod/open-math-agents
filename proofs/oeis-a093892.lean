import OMAStatements.S_oeis_a093892

open scoped BigOperators Pointwise

namespace DivisorPrimeSums68

open OMA.S_oeis_a093892

def sigma (m : ℕ) : ℕ := ∑ d ∈ m.divisors, d

def primeSums (m : ℕ) : Finset ℕ :=
  (m.divisors.powerset.image (fun S => ∑ d ∈ S, d)).filter Nat.Prime

theorem mem_primeSums {m q : ℕ} : q ∈ primeSums m ↔
    q.Prime ∧ ∃ S : Finset ℕ, S ⊆ m.divisors ∧ ∑ d ∈ S, d = q := by
  simp only [primeSums, Finset.mem_filter, Finset.mem_image, Finset.mem_powerset]
  tauto

theorem sum_bound {m : ℕ} {S : Finset ℕ} (hS : S ⊆ m.divisors) :
    ∑ d ∈ S, d ≤ sigma m := by
  exact Finset.sum_le_sum_of_subset hS

theorem b_eq_card {m : ℕ} (hm : 0 < m) : b m = (primeSums m).card := by
  unfold b
  apply congrArg Finset.card
  ext q
  rw [Finset.mem_filter, mem_primeSums]
  constructor
  · rintro ⟨_, hq, S, hS, _, he⟩
    exact ⟨hq, S, Finset.mem_powerset.mp hS, he⟩
  · rintro ⟨hq, S, hS, he⟩
    refine ⟨Finset.mem_range.mpr ?_, hq, S, Finset.mem_powerset.mpr hS, ?_, he⟩
    · have hle : q ≤ sigma m := by
        rw [← he]
        exact sum_bound hS
      have hlt : sigma m < (∑ d ∈ m.divisors, d) + 1 := by
        unfold sigma
        omega
      exact lt_of_le_of_lt hle hlt
    · by_contra h
      have he' : S = ∅ := Finset.not_nonempty_iff_eq_empty.mp h
      rw [he', Finset.sum_empty] at he
      exact hq.ne_zero he.symm

theorem self_le_sigma {m : ℕ} (hm : 0 < m) : m ≤ sigma m := by
  have hh : ({m} : Finset ℕ) ⊆ m.divisors := by
    intro d hd
    rw [Finset.mem_singleton] at hd
    subst d
    exact Nat.mem_divisors_self m (Nat.ne_of_gt hm)
  simpa only [Finset.sum_singleton] using sum_bound hh

theorem divisor_pos_le {m d : ℕ} (hm : 0 < m) (hd : d ∈ m.divisors) :
    0 < d ∧ d ≤ m := by
  have h := Nat.dvd_of_mem_divisors hd
  have hle := Nat.le_of_dvd hm h
  have hpos : 0 < d := by
    by_contra hzero
    have hd0 : d = 0 := by omega
    subst d
    have hm0 : m = 0 := by simpa using h
    omega
  exact ⟨hpos, hle⟩

theorem old_divisors_subset {m p : ℕ} (hm : 0 < m) (hp : 0 < p) :
    m.divisors ⊆ (m * p).divisors := by
  intro d hd
  rw [Nat.mem_divisors]
  exact ⟨dvd_trans (Nat.dvd_of_mem_divisors hd) (dvd_mul_right m p),
    Nat.ne_of_gt (Nat.mul_pos hm hp)⟩

theorem scaled_not_old {m p d : ℕ} (hm : 0 < m) (hpm : m < p)
    (hd : d ∈ m.divisors) : d * p ∉ m.divisors := by
  intro hx
  have hdpos := (divisor_pos_le hm hd).1
  have hxle := (divisor_pos_le hm hx).2
  have hple : p ≤ d * p := by
    simpa only [one_mul] using Nat.mul_le_mul_right p (show 1 ≤ d by omega)
  omega

theorem split_divisors {m p : ℕ} (hm : 0 < m) (hp : p.Prime)
    (hpm : m < p) {S : Finset ℕ} (hS : S ⊆ (m * p).divisors) :
    ∃ A B : Finset ℕ, A ⊆ m.divisors ∧ B ⊆ m.divisors ∧
      (∑ d ∈ S, d) = (∑ d ∈ A, d) + (∑ d ∈ B, d) * p := by
  let A := S.filter (fun d => d ∈ m.divisors)
  let B := m.divisors.filter (fun d => d * p ∈ S)
  let U := S.filter (fun d => d ∉ m.divisors)
  have hA : A ⊆ m.divisors := by
    intro d hd
    exact (Finset.mem_filter.mp hd).2
  have hB : B ⊆ m.divisors := by
    intro d hd
    exact (Finset.mem_filter.mp hd).1
  have hU : U = B.image (fun d => d * p) := by
    ext x
    change x ∈ S.filter (fun d => d ∉ m.divisors) ↔ x ∈ B.image (fun d => d * p)
    rw [Finset.mem_filter, Finset.mem_image]
    constructor
    · rintro ⟨hx, hnot⟩
      have hd := hS hx
      rw [Nat.divisors_mul, hp.divisors] at hd
      obtain ⟨d, hd, e, he, hde⟩ := Finset.mem_mul.mp hd
      have he' : e = 1 ∨ e = p := by simpa only [Finset.mem_insert, Finset.mem_singleton] using he
      rcases he' with he1 | hep
      · subst e
        have hx' : d = x := by simpa only [mul_one] using hde
        exact False.elim (hnot (by simpa only [← hx'] using hd))
      · subst e
        refine ⟨d, Finset.mem_filter.mpr ⟨hd, ?_⟩, hde⟩
        rw [hde]
        exact hx
    · rintro ⟨d, hd, rfl⟩
      have hd' := Finset.mem_filter.mp hd
      exact ⟨hd'.2, scaled_not_old hm hpm hd'.1⟩
  have hsumU : (∑ d ∈ U, d) = (∑ d ∈ B, d) * p := by
    rw [hU]
    calc
      (∑ d ∈ B.image (fun d => d * p), d) = ∑ d ∈ B, d * p := by
        apply Finset.sum_image
        intro x hx y hy he
        exact Nat.eq_of_mul_eq_mul_right hp.pos he
      _ = _ := by rw [Finset.sum_mul]
  refine ⟨A, B, hA, hB, ?_⟩
  have hpart : (∑ d ∈ A, d) + (∑ d ∈ U, d) = ∑ d ∈ S, d :=
    Finset.sum_filter_add_sum_filter_not S (fun d => d ∈ m.divisors) (fun d => d)
  rw [hsumU] at hpart
  exact hpart.symm

theorem no_mixed_prime {s p u v : ℕ} (hp : p.Prime)
    (hmod : p ≡ 1 [MOD (2 * s).factorial]) (hu : u ≤ s) (hv : v ≤ s)
    (hvp : 0 < v) (hq : (u + v * p).Prime) : u + v * p = p := by
  have hpos : 0 < u + v := by omega
  have hd : u + v ∣ (2 * s).factorial := Nat.dvd_factorial hpos (by omega)
  have hcong : u + v * p ≡ u + v [MOD u + v] := by
    simpa only [mul_one] using ((hmod.of_dvd hd).mul_left v).add_left u
  have hdiv : u + v ∣ u + v * p := (hcong.dvd_iff (dvd_refl (u + v))).mpr (dvd_refl _)
  have hlt : u + v < u + v * p := by
    have hh := Nat.mul_lt_mul_of_pos_left hp.one_lt hvp
    have hh' : v < v * p := by simpa only [mul_one] using hh
    omega
  rcases hq.eq_one_or_self_of_dvd (u + v) hdiv with h | h
  · have hu0 : u = 0 := by omega
    have hv1 : v = 1 := by omega
    simp [hu0, hv1]
  · omega

theorem step {m : ℕ} (hm : 0 < m) : ∃ p : ℕ, p.Prime ∧ sigma m < p ∧
    b (m * p) = b m + 1 := by
  let M := (2 * sigma m).factorial
  obtain ⟨p, hlarge, hp, hmod⟩ := Nat.forall_exists_prime_gt_and_modEq (sigma m)
    (q := M) (a := 1) (by exact Nat.factorial_ne_zero _) (by simp)
  have hpm : m < p := lt_of_le_of_lt (self_le_sigma hm) hlarge
  have hmp : 0 < m * p := Nat.mul_pos hm hp.pos
  have he : primeSums (m * p) = insert p (primeSums m) := by
    ext q
    rw [Finset.mem_insert, mem_primeSums, mem_primeSums]
    constructor
    · rintro ⟨hq, S, hS, heq⟩
      obtain ⟨A, B, hA, hB, hsplit⟩ := split_divisors hm hp hpm hS
      have hsum : q = (∑ d ∈ A, d) + (∑ d ∈ B, d) * p := heq.symm.trans hsplit
      by_cases hz : (∑ d ∈ B, d) = 0
      · right
        refine ⟨hq, A, hA, ?_⟩
        simpa only [hz, zero_mul, add_zero] using hsum.symm
      · left
        have hq' : ((∑ d ∈ A, d) + (∑ d ∈ B, d) * p).Prime := by
          rw [← hsum]
          exact hq
        exact hsum.trans (no_mixed_prime hp hmod (sum_bound hA) (sum_bound hB)
          (Nat.pos_of_ne_zero hz) hq')
    · rintro (rfl | ⟨hq, S, hS, heq⟩)
      · refine ⟨hp, {q}, ?_, by simp⟩
        intro d hd
        rw [Finset.mem_singleton] at hd
        subst d
        exact Nat.mem_divisors.mpr ⟨dvd_mul_left _ m, Nat.ne_of_gt hmp⟩
      · exact ⟨hq, S, fun d hd => old_divisors_subset hm hp.pos (hS hd), heq⟩
  have hnot : p ∉ primeSums m := by
    intro hh
    obtain ⟨_, S, hS, hsum⟩ := mem_primeSums.mp hh
    have hle := sum_bound hS
    rw [hsum] at hle
    omega
  refine ⟨p, hp, hlarge, ?_⟩
  rw [b_eq_card hmp, b_eq_card hm, he]
  simp [hnot]

theorem all_counts (n : ℕ) : ∃ m : ℕ, 0 < m ∧ b m = n := by
  induction n with
  | zero => exact ⟨1, by decide, by decide +kernel⟩
  | succ n ih =>
    obtain ⟨m, hm, hcount⟩ := ih
    obtain ⟨p, hp, _, hstep⟩ := step hm
    refine ⟨m * p, Nat.mul_pos hm hp.pos, ?_⟩
    rw [hstep, hcount]

theorem no_zero (n : ℕ) : a n ≠ 0 := by
  obtain ⟨m, hm, he⟩ := all_counts n
  have hs : {x : ℕ | 1 ≤ x ∧ b x = n}.Nonempty := ⟨m, by omega, he⟩
  have hmem := Nat.sInf_mem hs
  change 1 ≤ a n ∧ b (a n) = n at hmem
  omega

end DivisorPrimeSums68

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a093892.main) := by
  intro h
  have he : {n : ℕ | OMA.S_oeis_a093892.a n = 0} = ∅ := by
    ext n
    simp [DivisorPrimeSums68.no_zero]
  rw [he] at h
  exact h Set.finite_empty
