import OMAReductions.R_oeis_a364201_R1

-- Step oeis-a364201.R1.H1: hypothesis H1 of reduction oeis-a364201.R1
-- Credit: @sonyafarmer54-art
-- H1 := every list of positive integers admits a new positive integer m, not in the list, such that
-- the binary expansion of (sum of the list) + m is a contiguous block of the concatenated binary
-- expansions of the list followed by m.

-- Proof. For the empty list take m = 1. Otherwise let t be the last term, S the sum, j the number
-- of binary digits of t, and pick K with S + 2 ^ j ≤ 2 ^ K. Divide 2 ^ (K + 1) * t - S by 2 ^ j - 1:
-- quotient q, remainder r. Then 2 ^ K ≤ q < 2 ^ (K + 1), so q has exactly K + 1 binary digits, and
-- with m = 2 ^ j * q + r one gets S + m = 2 ^ (K + 1) * t + q. Hence the binary expansion of S + m
-- is that of t followed by that of q, while the binary expansion of m starts with that of q. The
-- block made of the last term and the first K + 1 digits of m is the expansion of the new sum.
-- Finally m > S, so m is positive and exceeds every term of the list.

open OMA.S_oeis_a364201

/-- A number between `2 ^ K` and `2 ^ (K + 1)` has exactly `K + 1` binary digits. -/
theorem OMA.digits_length_of_bounds {K q : ℕ} (h1 : 2 ^ K ≤ q) (h2 : q < 2 ^ (K + 1)) :
    (Nat.digits 2 q).length = K + 1 := by
  have hq0 : q ≠ 0 := by
    have : 0 < 2 ^ K := Nat.pos_of_ne_zero (pow_ne_zero K (by norm_num))
    omega
  have hlt := Nat.lt_base_pow_length_digits (b := 2) (m := q) (by norm_num)
  have hle := Nat.base_pow_length_digits_le 2 q (by norm_num) hq0
  have a1 : K < (Nat.digits 2 q).length := by
    by_contra hcon
    rw [not_lt] at hcon
    have := Nat.pow_le_pow_right (by norm_num : 0 < 2) hcon
    omega
  have a2 : (Nat.digits 2 q).length < K + 2 := by
    by_contra hcon
    rw [not_lt] at hcon
    have h3 := Nat.pow_le_pow_right (by norm_num : 0 < 2) hcon
    have e : 2 ^ (K + 2) = 2 * 2 ^ (K + 1) := by rw [pow_succ]; ring
    omega
  omega

/-- The arithmetic behind the construction. Here `S` is the sum of the list, `t` its last term,
`P = 2 ^ j` where `j` is the number of binary digits of `t`, and `M` is a large power of two.
Dividing `2 * M * t - S` by `P - 1` gives a quotient `q` with exactly as many digits as `M` and a
remainder `r < P`, and the new term `m = r + P * q` satisfies `S + m = q + 2 * M * t`. -/
theorem OMA.construct (S t P M : ℕ) (ht : 0 < t) (hS : t ≤ S) (htP : t < P) (hP : P ≤ 2 * t)
    (hM : S + P ≤ M) :
    ∃ q r : ℕ, r < P ∧ M ≤ q ∧ q < 2 * M ∧ S + (r + P * q) = q + 2 * M * t := by
  obtain ⟨D, rfl⟩ : ∃ D, P = D + 1 := ⟨P - 1, by omega⟩
  have hD : 0 < D := by omega
  have hX : S ≤ t * (2 * M) := by
    have : 1 * (2 * M) ≤ t * (2 * M) := Nat.mul_le_mul_right _ ht
    omega
  obtain ⟨X, hXdef⟩ : ∃ X, X + S = t * (2 * M) := ⟨t * (2 * M) - S, by omega⟩
  have h1 : D * (X / D) + X % D = X := Nat.div_add_mod X D
  have h2 : X % D < D := Nat.mod_lt _ hD
  obtain ⟨q, hq⟩ : ∃ q, q = X / D := ⟨_, rfl⟩
  obtain ⟨r, hr⟩ : ∃ r, r = X % D := ⟨_, rfl⟩
  rw [← hq, ← hr] at h1
  rw [← hr] at h2
  have e2 : t * (2 * M) ≤ D * (2 * M) := Nat.mul_le_mul_right _ (by omega)
  have e3 : (D + 1) * M ≤ t * (2 * M) := by
    have h3 : (D + 1) * M ≤ (2 * t) * M := Nat.mul_le_mul_right _ hP
    have e : t * (2 * M) = (2 * t) * M := by ring
    omega
  have e4 : (D + 1) * M = D * M + M := by ring
  have hupper : q < 2 * M := by
    have h3 : D * q < D * (2 * M) := by omega
    exact Nat.lt_of_mul_lt_mul_left h3
  have hlower : M ≤ q := by
    by_contra hcon
    rw [not_le] at hcon
    have h5 : D * (q + 1) ≤ D * M := Nat.mul_le_mul_left _ hcon
    have e5 : D * (q + 1) = D * q + D := by ring
    omega
  refine ⟨q, r, by omega, hlower, hupper, ?_⟩
  have e6 : (D + 1) * q = D * q + q := by ring
  have e7 : 2 * M * t = t * (2 * M) := by ring
  omega

theorem OMA.solution : OMA.R_oeis_a364201_R1.H1 := by
  intro L hL
  by_cases hnil : L = []
  · subst hnil
    exact ⟨1, by norm_num, by simp, [], [], by simp⟩
  · obtain ⟨L', t, rfl⟩ : ∃ L' t, L = L' ++ [t] :=
      ⟨L.dropLast, L.getLast hnil, (List.dropLast_append_getLast hnil).symm⟩
    have ht : 0 < t := hL t (by simp)
    obtain ⟨S, hSdef⟩ : ∃ S, S = (L' ++ [t]).sum := ⟨_, rfl⟩
    have hmax : ∀ x ∈ L' ++ [t], x ≤ S := by
      intro x hx
      rw [hSdef]
      exact List.single_le_sum (fun _ _ => Nat.zero_le _) x hx
    have hS : t ≤ S := hmax t (by simp)
    obtain ⟨j, hj⟩ : ∃ j, j = (Nat.digits 2 t).length := ⟨_, rfl⟩
    have htP : t < 2 ^ j := by
      rw [hj]
      exact Nat.lt_base_pow_length_digits (by norm_num)
    have hP : 2 ^ j ≤ 2 * t := by
      rw [hj]
      exact Nat.base_pow_length_digits_le 2 t (by norm_num) (by omega)
    obtain ⟨K, hK⟩ : ∃ K, S + 2 ^ j ≤ 2 ^ K := ⟨S + 2 ^ j, Nat.lt_two_pow_self.le⟩
    obtain ⟨q, r, hr, hq1, hq2, hsum⟩ := OMA.construct S t (2 ^ j) (2 ^ K) ht hS htP hP hK
    have hq2' : q < 2 ^ (K + 1) := by
      rw [pow_succ]
      omega
    have hlen : (Nat.digits 2 q).length = K + 1 := OMA.digits_length_of_bounds hq1 hq2'
    have hqpos : 0 < q := by
      have : 0 < 2 ^ K := Nat.pos_of_ne_zero (pow_ne_zero K (by norm_num))
      omega
    obtain ⟨m, hm⟩ : ∃ m, m = r + 2 ^ j * q := ⟨_, rfl⟩
    have hmS : S < m := by
      have h3 : 1 * q ≤ 2 ^ j * q := Nat.mul_le_mul_right q (by omega)
      omega
    -- the binary digits of the new sum: those of `q` below those of `t`
    have hd1 : Nat.digits 2 (S + m) = Nat.digits 2 q ++ Nat.digits 2 t := by
      have e : q + 2 ^ (K + 1) * t = S + m := by
        rw [hm, hsum]
        ring
      rw [Nat.digits_append_digits (by norm_num : 0 < 2), hlen, e]
    -- the binary digits of the new term: `j` low digits coming from `r`, then those of `q`
    have hrlen : (Nat.digits 2 r).length ≤ j := by
      by_contra hcon
      rw [not_le] at hcon
      have hr0 : r ≠ 0 := by
        rintro rfl
        simp at hcon
      have h3 := Nat.base_pow_length_digits_le 2 r (by norm_num) hr0
      have h4 := Nat.pow_le_pow_right (by norm_num : 0 < 2) (Nat.succ_le_of_lt hcon)
      rw [pow_succ] at h4
      omega
    have hd2 : Nat.digits 2 m =
        Nat.digits 2 r ++ List.replicate (j - (Nat.digits 2 r).length) 0 ++ Nat.digits 2 q := by
      rw [Nat.digits_append_zeroes_append_digits (by norm_num : 1 < 2) hqpos,
        Nat.add_sub_cancel' hrlen, hm]
    refine ⟨m, by omega, ?_, ?_⟩
    · intro hmem
      have := hmax m hmem
      omega
    · rw [← hSdef]
      refine ⟨L'.flatMap bin,
        (Nat.digits 2 r ++ List.replicate (j - (Nat.digits 2 r).length) 0).reverse, ?_⟩
      simp only [bin, hd1, hd2, List.reverse_append, List.flatMap_append, List.flatMap_cons,
        List.flatMap_nil, List.append_nil, List.append_assoc]
