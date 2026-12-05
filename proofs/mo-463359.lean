import OMAStatements.S_mo_463359

/-!
# Proof of mo-463359

We prove both conjectures of MathOverflow 463359:

1. Disjointness / non-repetition (`((List.range M).flatMap indices).Nodup`): every index `k ≥ 1`
   appearing in `indices m` lies in `[2^N, 2^(N+1))` with `N = Nat.log2 k` and binary
   complement `d = 2^(N+1) - 1 - k` encoding `(m, i, j - 1)` uniquely. Hence the map from tagged
   triples `(m, i, u)` to `ℕ` admits a deterministic left inverse `decodeIdx`, so no index `k`
   is ever repeated within or across summations.
2. Exact equality `c m = a m`: lifting the binary-digit loop `bLoop` to `ℤ × ℤ`, summing over
   `j ∈ Finset.range (2 ^ t)` produces `5 * SX t + 2^t = luc (3t + 1)` and
   `5 * SY t + 3 * 2^t = luc (3t + 2)` because the combined linear operator of bits `0` and `1`
   is `Q^3`. Applying the top `0`-bit and `r` `1`-bits gives `5 * S(r, t) = lucZ (3t + 2r + 3) +
   2^t * lucZ (2r - 3)`. Summing over `i` telescopes via `luc (k + 2) = fib (k + 4) - fib k`
   together with a 4-line geometric Fibonacci induction, yielding `5 * c m = 5 * F(m)^2 * F(m + 1)`.
-/

namespace OMA.P_mo_463359

open OMA.S_mo_463359

-- =========================================================================
-- Part 1: Index disjointness via deterministic binary decoding
-- =========================================================================

private def encodeTag (x : ℕ × ℕ × ℕ) : ℕ :=
  let m := x.1
  let i := x.2.1
  let u := x.2.2
  if m % 2 = 1 then
    let n := m / 2
    if i = 0 then 2 ^ (n + 1) - 1 else 2 ^ (n + i + 1) - 4 ^ i + u
  else
    let n := m / 2
    if i = 0 then 2 ^ (n + 1) - 2 else 2 ^ (n + i + 1) - 2 * 4 ^ i + u

private def taggedIndices (m : ℕ) : List (ℕ × ℕ × ℕ) :=
  if m % 2 = 1 then
    let n := m / 2
    [(m, 0, 0)] ++
      ((List.range' 1 n).flatMap fun i =>
        (List.range (4 ^ i / 2)).map fun u => (m, i, u))
  else
    let n := m / 2
    [(m, 0, 0)] ++
      ((List.range' 1 (n - 1)).flatMap fun i =>
        (List.range (4 ^ i)).map fun u => (m, i, u))

private lemma list_flatMap_congr {α β : Type} {l : List α} {f g : α → List β}
    (h : ∀ x ∈ l, f x = g x) : l.flatMap f = l.flatMap g := by
  induction l with
  | nil => rfl
  | cons a as ih =>
    simp only [List.flatMap_cons]
    rw [h a (by simp), ih (fun x hx => h x (by simp [hx]))]

private lemma indices_eq_map_encodeTag (m : ℕ) :
    indices m = (taggedIndices m).map encodeTag := by
  by_cases hm : m % 2 = 1
  · simp only [indices, taggedIndices, hm, ↓reduceIte, List.map_append, List.map_cons,
      List.map_nil, List.map_flatMap, encodeTag]
    congr 1
    refine list_flatMap_congr ?_
    intro i hi
    have hi1 : i ≠ 0 := by
      rw [List.mem_range'] at hi
      omega
    rw [List.range'_eq_map_range, List.map_map, List.map_map]
    refine List.map_congr_left ?_
    intro u _
    have hpow : 4 ^ i ≤ 2 ^ (m / 2 + i + 1) := by
      rw [List.mem_range'] at hi
      calc
        4 ^ i = 2 ^ (2 * i) := by rw [show (4 : ℕ) = 2 ^ 2 by decide, ← pow_mul]
        _ ≤ 2 ^ (m / 2 + i + 1) := Nat.pow_le_pow_right (by decide) (by omega)
    simp [encodeTag, hm, hi1]
    omega
  · simp only [indices, taggedIndices, hm, ↓reduceIte, List.map_append, List.map_cons,
      List.map_nil, List.map_flatMap, encodeTag]
    congr 1
    refine list_flatMap_congr ?_
    intro i hi
    have hi1 : i ≠ 0 := by
      rw [List.mem_range'] at hi
      omega
    rw [List.range'_eq_map_range, List.map_map, List.map_map]
    refine List.map_congr_left ?_
    intro u _
    have hpow : 2 * 4 ^ i ≤ 2 ^ (m / 2 + i + 1) := by
      rw [List.mem_range'] at hi
      calc
        2 * 4 ^ i = 2 ^ (2 * i + 1) := by
          rw [show (4 : ℕ) = 2 ^ 2 by decide, ← pow_mul, pow_succ, mul_comm]
        _ ≤ 2 ^ (m / 2 + i + 1) := Nat.pow_le_pow_right (by decide) (by omega)
    simp [encodeTag, hm, hi1]
    omega

private lemma taggedIndices_nodup (m : ℕ) : (taggedIndices m).Nodup := by
  by_cases hm : m % 2 = 1
  · simp only [taggedIndices, hm, ↓reduceIte, List.singleton_append, List.nodup_cons,
      List.mem_flatMap, not_exists, not_and, List.nodup_flatMap]
    refine ⟨?_, ?_, ?_⟩
    · intro i hi hmem
      rw [List.mem_range'] at hi
      rw [List.mem_map] at hmem
      rcases hmem with ⟨u, _, hu⟩
      have h0 : i = 0 := congrArg (fun x => x.2.1) hu
      omega
    · intro i _
      refine (List.nodup_range : (List.range (4 ^ i / 2)).Nodup).map ?_
      intro u₁ u₂ hu
      exact congrArg (fun x => x.2.2) hu
    · have hnd : (List.range' 1 (m / 2)).Nodup := by
        rw [List.range'_eq_map_range]
        exact (List.nodup_range : (List.range (m / 2)).Nodup).map (fun _ _ h => by omega)
      refine hnd.pairwise_of_forall_ne ?_
      intro i₁ _ i₂ _ hne x hx₁ hx₂
      rw [List.mem_map] at hx₁ hx₂
      rcases hx₁ with ⟨u₁, _, rfl⟩
      rcases hx₂ with ⟨u₂, _, hu⟩
      exact hne (congrArg (fun x => x.2.1) hu).symm
  · simp only [taggedIndices, hm, ↓reduceIte, List.singleton_append, List.nodup_cons,
      List.mem_flatMap, not_exists, not_and, List.nodup_flatMap]
    refine ⟨?_, ?_, ?_⟩
    · intro i hi hmem
      rw [List.mem_range'] at hi
      rw [List.mem_map] at hmem
      rcases hmem with ⟨u, _, hu⟩
      have h0 : i = 0 := congrArg (fun x => x.2.1) hu
      omega
    · intro i _
      refine (List.nodup_range : (List.range (4 ^ i)).Nodup).map ?_
      intro u₁ u₂ hu
      exact congrArg (fun x => x.2.2) hu
    · have hnd : (List.range' 1 (m / 2 - 1)).Nodup := by
        rw [List.range'_eq_map_range]
        exact (List.nodup_range : (List.range (m / 2 - 1)).Nodup).map (fun _ _ h => by omega)
      refine hnd.pairwise_of_forall_ne ?_
      intro i₁ _ i₂ _ hne x hx₁ hx₂
      rw [List.mem_map] at hx₁ hx₂
      rcases hx₁ with ⟨u₁, _, rfl⟩
      rcases hx₂ with ⟨u₂, _, hu⟩
      exact hne (congrArg (fun x => x.2.1) hu).symm

private lemma mem_taggedIndices_first {m : ℕ} {x : ℕ × ℕ × ℕ} (hx : x ∈ taggedIndices m) :
    x.1 = m := by
  by_cases hm : m % 2 = 1
  · simp only [taggedIndices, hm, ↓reduceIte, List.mem_append, List.mem_singleton,
      List.mem_flatMap, List.mem_map] at hx
    rcases hx with rfl | ⟨i, _, u, _, rfl⟩ <;> rfl
  · simp only [taggedIndices, hm, ↓reduceIte, List.mem_append, List.mem_singleton,
      List.mem_flatMap, List.mem_map] at hx
    rcases hx with rfl | ⟨i, _, u, _, rfl⟩ <;> rfl

private def decodeIdx (k : ℕ) : ℕ × ℕ × ℕ :=
  if k = 0 then (0, 0, 0)
  else
    let N := Nat.log2 k
    let d := 2 ^ (N + 1) - 1 - k
    if d = 0 then (2 * N + 1, 0, 0)
    else
      let t := Nat.log2 d
      (2 * N - t, (t + 1) / 2, 2 ^ (t + 1) - 1 - d)

private lemma decodeIdx_encodeTag {m : ℕ} {x : ℕ × ℕ × ℕ} (hx : x ∈ taggedIndices m) :
    decodeIdx (encodeTag x) = x := by
  by_cases hm : m % 2 = 1
  · simp only [taggedIndices, hm, ↓reduceIte, List.mem_append, List.mem_singleton,
      List.mem_flatMap, List.mem_map, List.mem_range', List.mem_range] at hx
    rcases hx with rfl | ⟨i, ⟨a, ha, rfl⟩, u, hu, rfl⟩
    · have hk_ne : 2 ^ (m / 2 + 1) - 1 ≠ 0 := by
        have := Nat.one_le_two_pow (n := m / 2)
        rw [pow_succ]
        omega
      have hk_lo : 2 ^ (m / 2) ≤ 2 ^ (m / 2 + 1) - 1 := by
        rw [pow_succ]
        have := Nat.one_le_two_pow (n := m / 2)
        omega
      have hk_hi : 2 ^ (m / 2 + 1) - 1 < 2 ^ (m / 2 + 1) := by
        have := Nat.one_le_two_pow (n := m / 2 + 1)
        omega
      have hlog : Nat.log2 (2 ^ (m / 2 + 1) - 1) = m / 2 :=
        (Nat.log2_eq_iff hk_ne).mpr ⟨hk_lo, hk_hi⟩
      simp only [encodeTag, hm, ↓reduceIte, decodeIdx, hk_ne, hlog]
      have hd : 2 ^ (m / 2 + 1) - 1 - (2 ^ (m / 2 + 1) - 1) = 0 := by omega
      rw [if_pos hd]
      ext
      · simp; omega
      · simp
      · simp
    · set i := 1 + 1 * a
      have hi1 : 1 ≤ i := by omega
      have hin : i ≤ m / 2 := by omega
      have h4i : 4 ^ i = 2 ^ (2 * i) := by
        rw [show (4 : ℕ) = 2 ^ 2 by decide, ← pow_mul]
      have hhalf : 4 ^ i / 2 = 2 ^ (2 * i - 1) := by
        conv_lhs => rw [h4i, show 2 * i = (2 * i - 1) + 1 by omega, pow_succ]
        exact Nat.mul_div_left _ (by decide)
      have hu' : u < 2 ^ (2 * i - 1) := by rwa [← hhalf]
      have hlo : 2 ^ (m / 2 + i) ≤ 2 ^ (m / 2 + i + 1) - 4 ^ i := by
        rw [h4i]
        have hsum : m / 2 + i + 1 = (m / 2 - i + 1) + (2 * i) := by omega
        have hsum2 : m / 2 + i = (m / 2 - i) + (2 * i) := by omega
        have hpow_le : 2 ^ (m / 2 - i) + 1 ≤ 2 ^ (m / 2 - i + 1) := by
          rw [pow_succ]
          have := Nat.one_le_two_pow (n := m / 2 - i)
          omega
        calc
          2 ^ (m / 2 + i) = 2 ^ (m / 2 - i) * 2 ^ (2 * i) := by rw [hsum2, pow_add]
          _ ≤ (2 ^ (m / 2 - i + 1) - 1) * 2 ^ (2 * i) := Nat.mul_le_mul_right _ (by omega)
          _ = 2 ^ (m / 2 + i + 1) - 2 ^ (2 * i) := by
              rw [Nat.sub_mul, one_mul, ← pow_add, hsum]
      have hhi : 2 ^ (m / 2 + i + 1) - 4 ^ i + u < 2 ^ (m / 2 + i + 1) := by
        have h2i : 2 ^ (2 * i - 1) ≤ 4 ^ i := by
          conv_rhs => rw [h4i, show 2 * i = (2 * i - 1) + 1 by omega, pow_succ]
          omega
        have hpow_le : 4 ^ i ≤ 2 ^ (m / 2 + i + 1) := by
          rw [h4i]
          exact Nat.pow_le_pow_right (by decide) (by omega)
        omega
      have hk_ne : 2 ^ (m / 2 + i + 1) - 4 ^ i + u ≠ 0 := by
        have := Nat.one_le_two_pow (n := m / 2 + i)
        omega
      have hlogk : Nat.log2 (2 ^ (m / 2 + i + 1) - 4 ^ i + u) = m / 2 + i :=
        (Nat.log2_eq_iff hk_ne).mpr ⟨by omega, hhi⟩
      have hd_eq : 2 ^ (m / 2 + i + 1) - 1 - (2 ^ (m / 2 + i + 1) - 4 ^ i + u) =
          4 ^ i - 1 - u := by
        have : 4 ^ i ≤ 2 ^ (m / 2 + i + 1) := by
          have := Nat.one_le_two_pow (n := m / 2 + i)
          omega
        omega
      have hd_pos : 4 ^ i - 1 - u ≠ 0 := by
        rw [h4i, show 2 * i = (2 * i - 1) + 1 by omega, pow_succ]
        omega
      have hd_lo : 2 ^ (2 * i - 1) ≤ 4 ^ i - 1 - u := by
        conv_rhs => rw [h4i, show 2 * i = (2 * i - 1) + 1 by omega, pow_succ]
        omega
      have hd_hi : 4 ^ i - 1 - u < 2 ^ ((2 * i - 1) + 1) := by
        rw [show (2 * i - 1) + 1 = 2 * i by omega, ← h4i]
        have := Nat.one_le_two_pow (n := 2 * i)
        rw [← h4i] at this
        omega
      have hlogd : Nat.log2 (4 ^ i - 1 - u) = 2 * i - 1 :=
        (Nat.log2_eq_iff hd_pos).mpr ⟨hd_lo, hd_hi⟩
      have hi0 : i ≠ 0 := by omega
      simp only [encodeTag, hm, ↓reduceIte, hi0, decodeIdx, hk_ne, hlogk, hd_eq, hd_pos, hlogd]
      ext
      · simp; omega
      · simp; omega
      · simp
        rw [show (2 * i - 1) + 1 = 2 * i by omega, ← h4i]
        have := Nat.one_le_two_pow (n := 2 * i)
        rw [← h4i] at this
        omega
  · simp only [taggedIndices, hm, ↓reduceIte, List.mem_append, List.mem_singleton,
      List.mem_flatMap, List.mem_map, List.mem_range', List.mem_range] at hx
    rcases hx with rfl | ⟨i, ⟨a, ha, rfl⟩, u, hu, rfl⟩
    · by_cases hm0 : m = 0
      · subst hm0
        decide
      · have hm2 : 1 ≤ m / 2 := by omega
        have hk_lo : 2 ^ (m / 2) ≤ 2 ^ (m / 2 + 1) - 2 := by
          rw [pow_succ]
          have hpow : 2 ≤ 2 ^ (m / 2) := by
            simpa using Nat.pow_le_pow_right (by decide : 1 ≤ 2) hm2
          omega
        have hk_ne : 2 ^ (m / 2 + 1) - 2 ≠ 0 := by
          have := Nat.one_le_two_pow (n := m / 2)
          omega
        have hk_hi : 2 ^ (m / 2 + 1) - 2 < 2 ^ (m / 2 + 1) := by
          have := Nat.one_le_two_pow (n := m / 2 + 1)
          omega
        have hlogk : Nat.log2 (2 ^ (m / 2 + 1) - 2) = m / 2 :=
          (Nat.log2_eq_iff hk_ne).mpr ⟨hk_lo, hk_hi⟩
        have hd_eq : 2 ^ (m / 2 + 1) - 1 - (2 ^ (m / 2 + 1) - 2) = 1 := by
          have := Nat.one_le_two_pow (n := m / 2 + 1)
          omega
        have hlog1 : Nat.log2 1 = 0 := rfl
        simp only [encodeTag, hm, ↓reduceIte, decodeIdx, hk_ne, hlogk, hd_eq, hlog1]
        ext
        · simp; omega
        · simp
        · simp
    · set i := 1 + 1 * a
      have hi1 : 1 ≤ i := by omega
      have hin : i ≤ m / 2 - 1 := by omega
      have h4i : 4 ^ i = 2 ^ (2 * i) := by
        rw [show (4 : ℕ) = 2 ^ 2 by decide, ← pow_mul]
      have hlo : 2 ^ (m / 2 + i) ≤ 2 ^ (m / 2 + i + 1) - 2 * 4 ^ i := by
        rw [h4i]
        have h24 : 2 * 2 ^ (2 * i) = 2 ^ (2 * i + 1) := by rw [pow_succ, mul_comm]
        rw [h24]
        have hsum : m / 2 + i + 1 = (m / 2 - i) + (2 * i + 1) := by omega
        have hsum2 : m / 2 + i = (m / 2 - i - 1) + (2 * i + 1) := by omega
        have hle1 : 1 ≤ m / 2 - i := by omega
        have hpow_le : 2 ^ (m / 2 - i - 1) + 1 ≤ 2 ^ (m / 2 - i) := by
          conv_rhs => rw [show m / 2 - i = (m / 2 - i - 1) + 1 by omega, pow_succ]
          have := Nat.one_le_two_pow (n := m / 2 - i - 1)
          omega
        calc
          2 ^ (m / 2 + i) = 2 ^ (m / 2 - i - 1) * 2 ^ (2 * i + 1) := by rw [hsum2, pow_add]
          _ ≤ (2 ^ (m / 2 - i) - 1) * 2 ^ (2 * i + 1) := Nat.mul_le_mul_right _ (by omega)
          _ = 2 ^ (m / 2 + i + 1) - 2 ^ (2 * i + 1) := by
              rw [Nat.sub_mul, one_mul, ← pow_add, hsum]
      have hu' : u < 2 ^ (2 * i) := by rwa [← h4i]
      have hk_ne : 2 ^ (m / 2 + i + 1) - 2 * 4 ^ i + u ≠ 0 := by
        have := Nat.one_le_two_pow (n := m / 2 + i)
        omega
      have hk_hi : 2 ^ (m / 2 + i + 1) - 2 * 4 ^ i + u < 2 ^ (m / 2 + i + 1) := by
        have : 2 * 4 ^ i ≤ 2 ^ (m / 2 + i + 1) := by
          have := Nat.one_le_two_pow (n := m / 2 + i)
          omega
        omega
      have hlogk : Nat.log2 (2 ^ (m / 2 + i + 1) - 2 * 4 ^ i + u) = m / 2 + i :=
        (Nat.log2_eq_iff hk_ne).mpr ⟨by omega, hk_hi⟩
      have hd_eq : 2 ^ (m / 2 + i + 1) - 1 - (2 ^ (m / 2 + i + 1) - 2 * 4 ^ i + u) =
          2 * 4 ^ i - 1 - u := by
        have : 2 * 4 ^ i ≤ 2 ^ (m / 2 + i + 1) := by
          have := Nat.one_le_two_pow (n := m / 2 + i)
          omega
        omega
      have hd_pos : 2 * 4 ^ i - 1 - u ≠ 0 := by
        rw [h4i]
        omega
      have hd_lo : 2 ^ (2 * i) ≤ 2 * 4 ^ i - 1 - u := by
        rw [h4i]
        omega
      have hd_hi : 2 * 4 ^ i - 1 - u < 2 ^ (2 * i + 1) := by
        rw [pow_succ, mul_comm, ← h4i]
        have := Nat.one_le_two_pow (n := 2 * i)
        rw [← h4i] at this
        omega
      have hlogd : Nat.log2 (2 * 4 ^ i - 1 - u) = 2 * i :=
        (Nat.log2_eq_iff hd_pos).mpr ⟨hd_lo, hd_hi⟩
      have hi0 : i ≠ 0 := by omega
      simp only [encodeTag, hm, ↓reduceIte, hi0, decodeIdx, hk_ne, hlogk, hd_eq, hd_pos, hlogd]
      ext
      · simp; omega
      · simp; omega
      · simp
        rw [pow_succ, mul_comm, ← h4i]
        have := Nat.one_le_two_pow (n := 2 * i)
        rw [← h4i] at this
        omega

private lemma indices_nodup_all (M : ℕ) : ((List.range M).flatMap indices).Nodup := by
  have hflat : (List.range M).flatMap indices =
      ((List.range M).flatMap taggedIndices).map encodeTag := by
    rw [List.map_flatMap]
    exact list_flatMap_congr (fun m _ => indices_eq_map_encodeTag m)
  rw [hflat]
  have htag_nodup : ((List.range M).flatMap taggedIndices).Nodup := by
    rw [List.nodup_flatMap]
    refine ⟨fun m _ => taggedIndices_nodup m, ?_⟩
    refine (List.nodup_range : (List.range M).Nodup).pairwise_of_forall_ne ?_
    intro m₁ _ m₂ _ hne x hx₁ hx₂
    have h1 := mem_taggedIndices_first hx₁
    have h2 := mem_taggedIndices_first hx₂
    omega
  refine htag_nodup.map_on ?_
  intro x hx y hy heq
  rw [List.mem_flatMap] at hx hy
  rcases hx with ⟨m₁, _, hx₁⟩
  rcases hy with ⟨m₂, _, hy₂⟩
  have hdx := decodeIdx_encodeTag hx₁
  have hdy := decodeIdx_encodeTag hy₂
  rw [← hdx, ← hdy, heq]

-- =========================================================================
-- Part 2: Fibonacci / Lucas algebra and binary matrix sums
-- =========================================================================

private def luc : ℕ → ℕ
  | 0 => 2
  | 1 => 1
  | n + 2 => luc (n + 1) + luc n

private def lucZ : ℤ → ℤ
  | Int.ofNat k => (luc k : ℤ)
  | Int.negSucc k => (-1 : ℤ) ^ (k + 1) * (luc (k + 1) : ℤ)

private lemma lucZ_nat (k : ℕ) : lucZ (k : ℤ) = (luc k : ℤ) := rfl

private lemma lucZ_add_two (k : ℤ) : lucZ (k + 2) = lucZ (k + 1) + lucZ k := by
  rcases k with n | n
  · simp only [lucZ, Int.ofNat_eq_natCast]
    norm_cast
  · rcases n with _ | _ | m
    · decide
    · decide
    · rw [show Int.negSucc (m + 2) + 2 = Int.negSucc m by omega,
        show Int.negSucc (m + 2) + 1 = Int.negSucc (m + 1) by omega]
      simp only [lucZ]
      have hluc : (luc (m + 3) : ℤ) = (luc (m + 2) : ℤ) + (luc (m + 1) : ℤ) := by
        exact_mod_cast (show luc (m + 3) = luc (m + 2) + luc (m + 1) from rfl)
      rw [hluc]
      have hpow : (-1 : ℤ) ^ (m + 3) = (-1 : ℤ) ^ (m + 1) := by
        rw [pow_succ, pow_succ]; ring
      have hpow2 : (-1 : ℤ) ^ (m + 2) = -(-1 : ℤ) ^ (m + 1) := by
        rw [pow_succ]; ring
      rw [hpow, hpow2]
      ring

private lemma luc_eq_fib_sub (k : ℕ) :
    (luc (k + 2) : ℤ) = (Nat.fib (k + 4) : ℤ) - (Nat.fib k : ℤ) := by
  induction k using Nat.strong_induction_on with
  | h k ih =>
    rcases k with _ | _ | k
    · decide
    · decide
    · have h1 := ih (k + 1) (by omega)
      have h0 := ih k (by omega)
      have hluc : (luc (k + 4) : ℤ) = (luc (k + 3) : ℤ) + (luc (k + 2) : ℤ) := by
        exact_mod_cast (show luc (k + 4) = luc (k + 3) + luc (k + 2) from rfl)
      have hf6 : (Nat.fib (k + 6) : ℤ) = (Nat.fib (k + 5) : ℤ) + (Nat.fib (k + 4) : ℤ) := by
        exact_mod_cast (Nat.fib_add_two (n := k + 4)).trans (add_comm _ _)
      have hf2 : (Nat.fib (k + 2) : ℤ) = (Nat.fib (k + 1) : ℤ) + (Nat.fib k : ℤ) := by
        exact_mod_cast (Nat.fib_add_two (n := k)).trans (add_comm _ _)
      linarith

private lemma luc_eq_fib_add (k : ℕ) :
    (luc (k + 1) : ℤ) = (Nat.fib (k + 2) : ℤ) + (Nat.fib k : ℤ) := by
  induction k using Nat.strong_induction_on with
  | h k ih =>
    rcases k with _ | _ | k
    · decide
    · decide
    · have h1 := ih (k + 1) (by omega)
      have h0 := ih k (by omega)
      have hluc : (luc (k + 3) : ℤ) = (luc (k + 2) : ℤ) + (luc (k + 1) : ℤ) := by
        exact_mod_cast (show luc (k + 3) = luc (k + 2) + luc (k + 1) from rfl)
      have hf4 : (Nat.fib (k + 4) : ℤ) = (Nat.fib (k + 3) : ℤ) + (Nat.fib (k + 2) : ℤ) := by
        exact_mod_cast (Nat.fib_add_two (n := k + 2)).trans (add_comm _ _)
      have hf2 : (Nat.fib (k + 2) : ℤ) = (Nat.fib (k + 1) : ℤ) + (Nat.fib k : ℤ) := by
        exact_mod_cast (Nat.fib_add_two (n := k)).trans (add_comm _ _)
      linarith

private lemma lucZ_add_sub_six (k : ℤ) :
    lucZ (k + 6) + lucZ k = 2 * (lucZ (k + 4) + lucZ (k + 2)) := by
  have h2 := lucZ_add_two k
  have h3 := lucZ_add_two (k + 1)
  have h4 := lucZ_add_two (k + 2)
  have h5 := lucZ_add_two (k + 3)
  have h6 := lucZ_add_two (k + 4)
  ring_nf at h2 h3 h4 h5 h6 ⊢
  linarith

private lemma lucZ_sum_step4 (r : ℕ) :
    ∀ k : ℕ, ∑ i ∈ Finset.range k, (luc (r + 2 + 4 * i) : ℤ) =
      (Nat.fib (r + 4 * k) : ℤ) - (Nat.fib r : ℤ)
  | 0 => by simp
  | k + 1 => by
      have hsub : r + 2 + 4 * k = r + 4 * k + 2 := by omega
      rw [Finset.sum_range_succ, lucZ_sum_step4 r k, hsub, luc_eq_fib_sub (r + 4 * k)]
      have h1 : r + 4 * k + 4 = r + 4 * (k + 1) := by omega
      rw [h1]
      ring

private def bStepZ (bit : Bool) (p : ℤ × ℤ) : ℤ × ℤ :=
  let q := (p.2 + 1, p.1 + p.2)
  if bit then (q.2, q.1 + q.2) else q

private def bLoopZ : ℕ → ℤ × ℤ → ℤ × ℤ
  | 0, p => p
  | n + 1, p => bLoopZ ((n + 1) / 2) (bStepZ (decide ((n + 1) % 2 = 1)) p)
decreasing_by omega

private lemma bLoopZ_succ (n : ℕ) (hn : n ≠ 0) (p : ℤ × ℤ) :
    bLoopZ n p = bLoopZ (n / 2) (bStepZ (decide (n % 2 = 1)) p) := by
  cases n with
  | zero => contradiction
  | succ m => conv_lhs => unfold bLoopZ

private def bLoopN : ℕ → ℕ → ℤ × ℤ → ℤ × ℤ
  | 0, _, p => p
  | t + 1, j, p => bLoopN t (j / 2) (bStepZ (decide (j % 2 = 1)) p)

private lemma bStep_coe (bit : Bool) (p : ℕ × ℕ) :
    (((bStep bit p).1 : ℤ), ((bStep bit p).2 : ℤ)) = bStepZ bit ((p.1 : ℤ), (p.2 : ℤ)) := by
  cases bit <;> simp [bStep, bStepZ]

private lemma bLoop_coe (n : ℕ) (p : ℕ × ℕ) :
    (((bLoop n p).1 : ℤ), ((bLoop n p).2 : ℤ)) = bLoopZ n ((p.1 : ℤ), (p.2 : ℤ)) := by
  induction n using Nat.strong_induction_on generalizing p with
  | h n ih =>
    cases n with
    | zero => simp [bLoop, bLoopZ]
    | succ m =>
      unfold bLoop bLoopZ
      rw [ih ((m + 1) / 2) (by omega), bStep_coe]

private lemma b_coe (n : ℕ) : (b n : ℤ) = (bLoopZ n (0, 0)).2 := by
  unfold b
  exact congrArg Prod.snd (bLoop_coe n (0, 0))

private lemma bLoopZ_split (t K j : ℕ) (hK : 1 ≤ K) (hj : j < 2 ^ t) (p : ℤ × ℤ) :
    bLoopZ (2 ^ t * K + j) p = bLoopZ K (bLoopN t j p) := by
  induction t generalizing j p with
  | zero =>
    have hj0 : j = 0 := by simpa using hj
    subst hj0
    simp [bLoopN]
  | succ t ih =>
    have hpos : 2 ^ (t + 1) * K + j ≠ 0 := by
      have := Nat.one_le_two_pow (n := t + 1)
      nlinarith
    have hsplit : 2 ^ (t + 1) * K + j = 2 * (2 ^ t * K) + j := by
      rw [pow_succ]
      ring
    have hmod : (2 ^ (t + 1) * K + j) % 2 = j % 2 := by
      rw [hsplit, Nat.mul_add_mod]
    have hdiv : (2 ^ (t + 1) * K + j) / 2 = 2 ^ t * K + j / 2 := by
      rw [hsplit, Nat.mul_add_div (by decide : 0 < 2)]
    rw [bLoopZ_succ _ hpos, hmod, hdiv]
    have hj2 : j / 2 < 2 ^ t := by
      rw [pow_succ] at hj
      omega
    exact ih (j / 2) hj2 _

private lemma bLoopN_msb (t : ℕ) (bit : Bool) (j : ℕ) (hj : j < 2 ^ t) (p : ℤ × ℤ) :
    bLoopN (t + 1) ((if bit then 2 ^ t else 0) + j) p = bStepZ bit (bLoopN t j p) := by
  induction t generalizing j p with
  | zero =>
    have hj0 : j = 0 := by simpa using hj
    subst hj0
    cases bit <;> simp [bLoopN]
  | succ t ih =>
    have hmod : ((if bit then 2 ^ (t + 1) else 0) + j) % 2 = j % 2 := by
      cases bit
      · simp
      · simp [pow_succ, mul_comm]
    have hdiv : ((if bit then 2 ^ (t + 1) else 0) + j) / 2 =
        (if bit then 2 ^ t else 0) + j / 2 := by
      cases bit
      · simp
      · simp only [↓reduceIte, pow_succ, mul_comm _ 2]
        rw [Nat.mul_add_div (by decide : 0 < 2)]
    unfold bLoopN
    rw [hmod, hdiv]
    have hj2 : j / 2 < 2 ^ t := by
      rw [pow_succ] at hj
      omega
    exact ih (j / 2) hj2 _

private lemma sum_bLoopN (t : ℕ) :
    5 * (∑ j ∈ Finset.range (2 ^ t), (bLoopN t j (0, 0)).1) + (2 : ℤ) ^ t =
        (luc (3 * t + 1) : ℤ) ∧
      5 * (∑ j ∈ Finset.range (2 ^ t), (bLoopN t j (0, 0)).2) + 3 * (2 : ℤ) ^ t =
        (luc (3 * t + 2) : ℤ) := by
  induction t with
  | zero => decide
  | succ t ih =>
    rcases ih with ⟨ihX, ihY⟩
    set SX := ∑ j ∈ Finset.range (2 ^ t), (bLoopN t j (0, 0)).1
    set SY := ∑ j ∈ Finset.range (2 ^ t), (bLoopN t j (0, 0)).2
    have hpow : 2 ^ (t + 1) = 2 ^ t + 2 ^ t := by rw [pow_succ]; omega
    have hX_split : ∑ j ∈ Finset.range (2 ^ (t + 1)), (bLoopN (t + 1) j (0, 0)).1 =
        SX + 2 * SY + (2 : ℤ) ^ t := by
      rw [hpow, Finset.sum_range_add]
      have h0 : ∑ j ∈ Finset.range (2 ^ t), (bLoopN (t + 1) j (0, 0)).1 = SY + (2 : ℤ) ^ t := by
        calc
          ∑ j ∈ Finset.range (2 ^ t), (bLoopN (t + 1) j (0, 0)).1
            = ∑ j ∈ Finset.range (2 ^ t), ((bLoopN t j (0, 0)).2 + 1) := by
              refine Finset.sum_congr rfl ?_
              intro j hj
              rw [Finset.mem_range] at hj
              simpa [bStepZ] using congrArg Prod.fst (bLoopN_msb t false j hj (0, 0))
          _ = SY + (2 : ℤ) ^ t := by
              rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range]
              simp [SY]
      have h1 : ∑ j ∈ Finset.range (2 ^ t), (bLoopN (t + 1) (2 ^ t + j) (0, 0)).1 = SX + SY := by
        calc
          ∑ j ∈ Finset.range (2 ^ t), (bLoopN (t + 1) (2 ^ t + j) (0, 0)).1
            = ∑ j ∈ Finset.range (2 ^ t), ((bLoopN t j (0, 0)).1 + (bLoopN t j (0, 0)).2) := by
              refine Finset.sum_congr rfl ?_
              intro j hj
              rw [Finset.mem_range] at hj
              simpa [bStepZ] using congrArg Prod.fst (bLoopN_msb t true j hj (0, 0))
          _ = SX + SY := Finset.sum_add_distrib
      rw [h0, h1]
      ring
    have hY_split : ∑ j ∈ Finset.range (2 ^ (t + 1)), (bLoopN (t + 1) j (0, 0)).2 =
        2 * SX + 3 * SY + (2 : ℤ) ^ t := by
      rw [hpow, Finset.sum_range_add]
      have h0 : ∑ j ∈ Finset.range (2 ^ t), (bLoopN (t + 1) j (0, 0)).2 = SX + SY := by
        calc
          ∑ j ∈ Finset.range (2 ^ t), (bLoopN (t + 1) j (0, 0)).2
            = ∑ j ∈ Finset.range (2 ^ t), ((bLoopN t j (0, 0)).1 + (bLoopN t j (0, 0)).2) := by
              refine Finset.sum_congr rfl ?_
              intro j hj
              rw [Finset.mem_range] at hj
              simpa [bStepZ] using congrArg Prod.snd (bLoopN_msb t false j hj (0, 0))
          _ = SX + SY := Finset.sum_add_distrib
      have h1 : ∑ j ∈ Finset.range (2 ^ t), (bLoopN (t + 1) (2 ^ t + j) (0, 0)).2 =
          SX + 2 * SY + (2 : ℤ) ^ t := by
        calc
          ∑ j ∈ Finset.range (2 ^ t), (bLoopN (t + 1) (2 ^ t + j) (0, 0)).2
            = ∑ j ∈ Finset.range (2 ^ t),
                ((bLoopN t j (0, 0)).1 + 2 * (bLoopN t j (0, 0)).2 + 1) := by
              refine Finset.sum_congr rfl ?_
              intro j hj
              rw [Finset.mem_range] at hj
              have hm := congrArg Prod.snd (bLoopN_msb t true j hj (0, 0))
              simp only [↓reduceIte, bStepZ] at hm
              rw [hm]
              ring
          _ = SX + 2 * SY + (2 : ℤ) ^ t := by
              rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
                Finset.sum_const, Finset.card_range]
              simp [SX, SY]
      rw [h0, h1]
      ring
    have hl3 : (luc (3 * t + 3) : ℤ) = (luc (3 * t + 2) : ℤ) + (luc (3 * t + 1) : ℤ) := by
      exact_mod_cast (show luc (3 * t + 3) = luc (3 * t + 2) + luc (3 * t + 1) from rfl)
    have hl4 : (luc (3 * (t + 1) + 1) : ℤ) =
        (luc (3 * t + 3) : ℤ) + (luc (3 * t + 2) : ℤ) := by
      exact_mod_cast (show luc (3 * (t + 1) + 1) = luc (3 * t + 3) + luc (3 * t + 2) from rfl)
    have hl5 : (luc (3 * (t + 1) + 2) : ℤ) =
        (luc (3 * (t + 1) + 1) : ℤ) + (luc (3 * t + 3) : ℤ) := by
      exact_mod_cast (show luc (3 * (t + 1) + 2) = luc (3 * t + 4) + luc (3 * t + 3) from rfl)
    rw [hX_split, hY_split]
    constructor <;> rw [pow_succ] <;> linarith

private def stepT1C (C : ℤ) (p : ℤ × ℤ) : ℤ × ℤ :=
  (p.1 + p.2, p.1 + 2 * p.2 + C)

private lemma bLoopZ_ones (r : ℕ) (p : ℤ × ℤ) :
    bLoopZ (2 ^ r - 1) p = (stepT1C 1)^[r] p := by
  induction r generalizing p with
  | zero => simp [bLoopZ]
  | succ r ih =>
    have hpos : 1 ≤ 2 ^ r := Nat.one_le_two_pow
    have hmod : (2 ^ (r + 1) - 1) % 2 = 1 := by
      rw [pow_succ]
      omega
    have hdiv : (2 ^ (r + 1) - 1) / 2 = 2 ^ r - 1 := by
      rw [pow_succ]
      omega
    have hne : 2 ^ (r + 1) - 1 ≠ 0 := by
      rw [pow_succ]
      omega
    rw [bLoopZ_succ _ hne, hmod, hdiv, ih, Function.iterate_succ_apply]
    have hb1 : bStepZ (decide (1 = 1)) p = stepT1C 1 p := by
      simp [bStepZ, stepT1C]
      ring
    rw [hb1]

private lemma bLoopZ_two_mul_ones {r : ℕ} (hr : 1 ≤ r) (p : ℤ × ℤ) :
    bLoopZ (2 ^ (r + 1) - 2) p = (stepT1C 1)^[r] (bStepZ false p) := by
  have hpos : 2 ≤ 2 ^ (r + 1) - 2 := by
    have hpow : 4 ≤ 2 ^ (r + 1) := by
      simpa using Nat.pow_le_pow_right (by decide : 1 ≤ 2) (by omega : 2 ≤ r + 1)
    omega
  have hmod : (2 ^ (r + 1) - 2) % 2 = 0 := by
    rw [pow_succ]
    omega
  have hdiv : (2 ^ (r + 1) - 2) / 2 = 2 ^ r - 1 := by
    rw [pow_succ]
    omega
  rw [bLoopZ_succ _ (by omega), hmod, hdiv]
  simp [bLoopZ_ones]

private lemma sum_stepT1C (r N : ℕ) (f : ℕ → ℤ × ℤ) :
    (∑ j ∈ Finset.range N, ((stepT1C 1)^[r] (f j)).1,
      ∑ j ∈ Finset.range N, ((stepT1C 1)^[r] (f j)).2) =
      (stepT1C (N : ℤ))^[r] (∑ j ∈ Finset.range N, (f j).1, ∑ j ∈ Finset.range N, (f j).2) := by
  induction r with
  | zero => rfl
  | succ r ih =>
    rw [Function.iterate_succ_apply', ← ih]
    simp only [Function.iterate_succ_apply', stepT1C, Finset.sum_add_distrib, Finset.sum_const,
      Finset.card_range, nsmul_eq_mul, mul_one, ← Finset.mul_sum]

private lemma stepT1C_lucZ (C u v : ℤ) (p : ℤ × ℤ)
    (h1 : 5 * p.1 + 5 * C = lucZ u + C * lucZ v)
    (h2 : 5 * p.2 = lucZ (u + 1) + C * lucZ (v + 1)) :
    ∀ r : ℕ,
      5 * ((stepT1C C)^[r] p).1 + 5 * C = lucZ (u + 2 * (r : ℤ)) + C * lucZ (v + 2 * (r : ℤ)) ∧
      5 * ((stepT1C C)^[r] p).2 = lucZ (u + 1 + 2 * (r : ℤ)) + C * lucZ (v + 1 + 2 * (r : ℤ))
  | 0 => by simpa using ⟨h1, h2⟩
  | r + 1 => by
      obtain ⟨ih1, ih2⟩ := stepT1C_lucZ C u v p h1 h2 r
      rw [Function.iterate_succ_apply']
      simp only [stepT1C]
      have hu2 : lucZ (u + 2 * (r : ℤ) + 2) = lucZ (u + 1 + 2 * (r : ℤ)) + lucZ (u + 2 * (r : ℤ)) := by
        simpa [add_assoc, add_comm, add_left_comm] using lucZ_add_two (u + 2 * (r : ℤ))
      have hu3 := lucZ_add_two (u + 1 + 2 * (r : ℤ))
      have hv2 : lucZ (v + 2 * (r : ℤ) + 2) = lucZ (v + 1 + 2 * (r : ℤ)) + lucZ (v + 2 * (r : ℤ)) := by
        simpa [add_assoc, add_comm, add_left_comm] using lucZ_add_two (v + 2 * (r : ℤ))
      have hv3 := lucZ_add_two (v + 1 + 2 * (r : ℤ))
      push_cast
      constructor
      · rw [show u + 2 * ((r : ℤ) + 1) = (u + 2 * (r : ℤ)) + 2 by ring,
          show v + 2 * ((r : ℤ) + 1) = (v + 2 * (r : ℤ)) + 2 by ring, hu2, hv2]
        linear_combination ih1 + ih2
      · rw [show u + 1 + 2 * ((r : ℤ) + 1) = (u + 1 + 2 * (r : ℤ)) + 2 by ring,
          show v + 1 + 2 * ((r : ℤ) + 1) = (v + 1 + 2 * (r : ℤ)) + 2 by ring, hu3, hv3]
        have heq1 : u + 1 + 2 * (r : ℤ) + 1 = u + 2 * (r : ℤ) + 2 := by ring
        have heq2 : v + 1 + 2 * (r : ℤ) + 1 = v + 2 * (r : ℤ) + 2 := by ring
        rw [heq1, heq2, hu2, hv2]
        linear_combination ih1 + 2 * ih2

private lemma sum_block_b (t r : ℕ) (hr : 1 ≤ r) :
    5 * ∑ j ∈ Finset.range (2 ^ t), (b (2 ^ t * (2 ^ (r + 1) - 2) + j) : ℤ) =
      lucZ (3 * (t : ℤ) + 2 * (r : ℤ) + 3) + (2 : ℤ) ^ t * lucZ (2 * (r : ℤ) - 3) := by
  have hK : 1 ≤ 2 ^ (r + 1) - 2 := by
    have hpow : 4 ≤ 2 ^ (r + 1) := by
      simpa using Nat.pow_le_pow_right (by decide : 1 ≤ 2) (by omega : 2 ≤ r + 1)
    omega
  have hstep : ∀ j ∈ Finset.range (2 ^ t),
      (b (2 ^ t * (2 ^ (r + 1) - 2) + j) : ℤ) =
        ((stepT1C 1)^[r] (bStepZ false (bLoopN t j (0, 0)))).2 := by
    intro j hj
    rw [Finset.mem_range] at hj
    rw [b_coe, bLoopZ_split t (2 ^ (r + 1) - 2) j hK hj (0, 0), bLoopZ_two_mul_ones hr]
  rw [Finset.sum_congr rfl hstep]
  have hsum := congrArg Prod.snd
    (sum_stepT1C r (2 ^ t) (fun j => bStepZ false (bLoopN t j (0, 0))))
  simp only at hsum
  rw [hsum]
  set SX := ∑ j ∈ Finset.range (2 ^ t), (bLoopN t j (0, 0)).1
  set SY := ∑ j ∈ Finset.range (2 ^ t), (bLoopN t j (0, 0)).2
  have hX_eq : ∑ j ∈ Finset.range (2 ^ t), (bStepZ false (bLoopN t j (0, 0))).1 =
      SY + (2 : ℤ) ^ t := by
    simp only [bStepZ, Bool.false_eq_true, ↓reduceIte, Finset.sum_add_distrib, Finset.sum_const,
      Finset.card_range, nsmul_eq_mul, mul_one, SY]
    push_cast
    rfl
  have hY_eq : ∑ j ∈ Finset.range (2 ^ t), (bStepZ false (bLoopN t j (0, 0))).2 = SX + SY := by
    simp only [bStepZ, Bool.false_eq_true, ↓reduceIte, Finset.sum_add_distrib, SX, SY]
  rw [hX_eq, hY_eq]
  obtain ⟨hSX, hSY⟩ := sum_bLoopN t
  have hluc_neg4 : lucZ (-4) = 7 := by decide
  have hluc_neg3 : lucZ (-3) = -4 := by decide
  have h1 : 5 * (SY + (2 : ℤ) ^ t) + 5 * ((2 : ℤ) ^ t) =
      lucZ (3 * (t : ℤ) + 2) + (2 : ℤ) ^ t * lucZ (-4) := by
    rw [show (3 * (t : ℤ) + 2) = ((3 * t + 2 : ℕ) : ℤ) by push_cast; ring, lucZ_nat, hluc_neg4]
    linarith
  have h2 : 5 * (SX + SY) = lucZ (3 * (t : ℤ) + 2 + 1) + (2 : ℤ) ^ t * lucZ (-4 + 1) := by
    have hl3 : (luc (3 * t + 3) : ℤ) = (luc (3 * t + 2) : ℤ) + (luc (3 * t + 1) : ℤ) := by
      exact_mod_cast (show luc (3 * t + 3) = luc (3 * t + 2) + luc (3 * t + 1) from rfl)
    rw [show 3 * (t : ℤ) + 2 + 1 = ((3 * t + 3 : ℕ) : ℤ) by push_cast; ring,
      show (-4 + 1 : ℤ) = -3 by norm_num, hluc_neg3, lucZ_nat]
    linarith
  have hres := (stepT1C_lucZ ((2 : ℤ) ^ t) (3 * (t : ℤ) + 2) (-4) (SY + (2 : ℤ) ^ t, SX + SY)
    h1 h2 r).2
  push_cast at hres ⊢
  rw [show 3 * (t : ℤ) + 2 * (r : ℤ) + 3 = 3 * (t : ℤ) + 2 + 1 + 2 * (r : ℤ) by ring,
    show 2 * (r : ℤ) - 3 = -4 + 1 + 2 * (r : ℤ) by ring]
  exact hres

private lemma bLoopZ_ones_fib (r : ℕ) :
    bLoopZ (2 ^ r - 1) (0, 0) =
      if r = 0 then (0, 0) else ((Nat.fib (2 * r - 1) : ℤ) - 1, (Nat.fib (2 * r) : ℤ)) := by
  induction r with
  | zero => simp [bLoopZ]
  | succ r ih =>
    rw [bLoopZ_ones, Function.iterate_succ_apply', ← bLoopZ_ones, ih]
    rcases eq_or_ne r 0 with rfl | hr
    · decide
    · simp only [hr, ↓reduceIte, Nat.add_eq_zero_iff, one_ne_zero, and_false, stepT1C]
      have hf1 : (Nat.fib (2 * r + 1) : ℤ) =
          (Nat.fib (2 * r) : ℤ) + (Nat.fib (2 * r - 1) : ℤ) := by
        have h : 2 * r + 1 = (2 * r - 1) + 2 := by omega
        rw [h, Nat.fib_add_two]
        have h2 : 2 * r - 1 + 1 = 2 * r := by omega
        rw [h2]
        push_cast
        ring
      have hf2 : (Nat.fib (2 * (r + 1)) : ℤ) =
          (Nat.fib (2 * r + 1) : ℤ) + (Nat.fib (2 * r) : ℤ) := by
        rw [show 2 * (r + 1) = 2 * r + 2 by omega, Nat.fib_add_two]
        push_cast
        ring
      have hsub : 2 * (r + 1) - 1 = 2 * r + 1 := by omega
      rw [hsub]
      ext <;> simp <;> linarith

private lemma b_ones {r : ℕ} (hr : 1 ≤ r) : (b (2 ^ r - 1) : ℤ) = (Nat.fib (2 * r) : ℤ) := by
  rw [b_coe, bLoopZ_ones_fib, if_neg (by omega)]

private lemma fib_add_two_Z (k : ℕ) :
    (Nat.fib (k + 2) : ℤ) = (Nat.fib (k + 1) : ℤ) + (Nat.fib k : ℤ) := by
  exact_mod_cast (Nat.fib_add_two (n := k)).trans (add_comm _ _)

private lemma fib_add_two_sub {k : ℕ} (hk : 2 ≤ k) :
    (Nat.fib k : ℤ) = (Nat.fib (k - 1) : ℤ) + (Nat.fib (k - 2) : ℤ) := by
  have h := fib_add_two_Z (k - 2)
  have h1 : k - 2 + 2 = k := by omega
  have h2 : k - 2 + 1 = k - 1 := by omega
  rwa [h1, h2] at h

private lemma b_two_mul_ones {n : ℕ} (hn : 1 ≤ n) :
    (b (2 ^ (n + 1) - 2) : ℤ) = 2 * (Nat.fib (2 * n) : ℤ) := by
  have hsum := sum_block_b 0 n hn
  simp only [pow_zero, one_mul, Finset.range_one, Finset.sum_singleton, add_zero,
    Nat.cast_zero, mul_zero, zero_add] at hsum
  have h1 : lucZ (2 * (n : ℤ) + 3) + lucZ (2 * (n : ℤ) - 3) =
      2 * (lucZ (2 * (n : ℤ) + 1) + lucZ (2 * (n : ℤ) - 1)) := by
    simpa [show (2 * (n : ℤ) - 3) + 6 = 2 * (n : ℤ) + 3 by ring,
      show (2 * (n : ℤ) - 3) + 4 = 2 * (n : ℤ) + 1 by ring,
      show (2 * (n : ℤ) - 3) + 2 = 2 * (n : ℤ) - 1 by ring] using
      lucZ_add_sub_six (2 * (n : ℤ) - 3)
  have h2 : lucZ (2 * (n : ℤ) + 1) + lucZ (2 * (n : ℤ) - 1) = 5 * (Nat.fib (2 * n) : ℤ) := by
    rw [show 2 * (n : ℤ) + 1 = ((2 * n + 1 : ℕ) : ℤ) by push_cast; ring,
      show 2 * (n : ℤ) - 1 = ((2 * n - 1 : ℕ) : ℤ) by omega,
      lucZ_nat, lucZ_nat]
    have ha := luc_eq_fib_add (2 * n)
    have hb := luc_eq_fib_add (2 * n - 2)
    have hidx1 : 2 * n - 2 + 1 = 2 * n - 1 := by omega
    have hidx2 : 2 * n - 2 + 2 = 2 * n := by omega
    rw [hidx1, hidx2] at hb
    have hfib1 := fib_add_two_Z (2 * n)
    have hfib2 := fib_add_two_Z (2 * n - 1)
    have hfib3 := fib_add_two_Z (2 * n - 2)
    rw [show 2 * n - 1 + 2 = 2 * n + 1 by omega, show 2 * n - 1 + 1 = 2 * n by omega] at hfib2
    rw [hidx1, hidx2] at hfib3
    linarith
  linarith

private lemma sum_Icc_eq_sum_range (b : ℕ) (f : ℕ → ℤ) :
    ∑ i ∈ Finset.Icc 1 b, f i = ∑ k ∈ Finset.range b, f (k + 1) := by
  induction b with
  | zero => simp
  | succ b ih =>
    rw [Finset.sum_Icc_succ_top (by omega : 1 ≤ b + 1), Finset.sum_range_succ, ih]

private lemma odd_sum_B (n : ℕ) :
    ∑ k ∈ Finset.range n, (2 : ℤ) ^ (2 * k + 1) * lucZ (2 * (n : ℤ) - 2 * (k : ℤ) - 3) =
      -2 * (Nat.fib (2 * n) : ℤ) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ']
    have hshift :
        ∑ k ∈ Finset.range n,
            (2 : ℤ) ^ (2 * (k + 1) + 1) * lucZ (2 * ((n + 1 : ℕ) : ℤ) - 2 * ((k + 1 : ℕ) : ℤ) - 3) =
          4 * ∑ k ∈ Finset.range n,
            (2 : ℤ) ^ (2 * k + 1) * lucZ (2 * (n : ℤ) - 2 * (k : ℤ) - 3) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl ?_
      intro k _
      push_cast
      rw [show 2 * (k + 1) + 1 = (2 * k + 1) + 2 by omega, pow_add]
      ring_nf
    rw [hshift, ih]
    simp only [mul_zero, Nat.cast_zero, sub_zero, Nat.cast_add, Nat.cast_one]
    norm_num
    rcases eq_or_ne n 0 with rfl | hn
    · decide
    · have hluc : lucZ (2 * ((n : ℤ) + 1) - 3) =
          (Nat.fib (2 * n) : ℤ) + (Nat.fib (2 * n - 2) : ℤ) := by
        rw [show 2 * ((n : ℤ) + 1) - 3 = ((2 * n - 1 : ℕ) : ℤ) by omega]
        change (luc (2 * n - 1) : ℤ) = _
        have h := luc_eq_fib_add (2 * n - 2)
        have h1 : 2 * n - 2 + 1 = 2 * n - 1 := by omega
        have h2 : 2 * n - 2 + 2 = 2 * n := by omega
        rwa [h1, h2] at h
      have hfib_prev := fib_add_two_sub (by omega : 2 ≤ 2 * n)
      have hfib1 : (Nat.fib (2 * n + 1) : ℤ) =
          (Nat.fib (2 * n) : ℤ) + (Nat.fib (2 * n - 1) : ℤ) := by
        have h := fib_add_two_Z (2 * n - 1)
        rwa [show 2 * n - 1 + 2 = 2 * n + 1 by omega, show 2 * n - 1 + 1 = 2 * n by omega] at h
      have hfib2 : (Nat.fib (2 * (n + 1)) : ℤ) =
          (Nat.fib (2 * n + 1) : ℤ) + (Nat.fib (2 * n) : ℤ) := by
        rw [show 2 * (n + 1) = 2 * n + 2 by omega]
        exact fib_add_two_Z (2 * n)
      rw [hluc]
      linarith

private lemma even_sum_B (m : ℕ) :
    ∑ k ∈ Finset.range m, (4 : ℤ) ^ (k + 1) * lucZ (2 * (m : ℤ) - 2 * (k : ℤ) - 3) =
      -4 * (Nat.fib (2 * m) : ℤ) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ']
    have hshift :
        ∑ k ∈ Finset.range m,
            (4 : ℤ) ^ ((k + 1) + 1) * lucZ (2 * ((m + 1 : ℕ) : ℤ) - 2 * ((k + 1 : ℕ) : ℤ) - 3) =
          4 * ∑ k ∈ Finset.range m,
            (4 : ℤ) ^ (k + 1) * lucZ (2 * (m : ℤ) - 2 * (k : ℤ) - 3) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl ?_
      intro k _
      push_cast
      rw [pow_succ']
      ring_nf
    rw [hshift, ih]
    simp only [zero_add, pow_one, Nat.cast_zero, mul_zero, sub_zero, Nat.cast_add, Nat.cast_one]
    rcases eq_or_ne m 0 with rfl | hm
    · decide
    · have hluc : lucZ (2 * ((m : ℤ) + 1) - 3) =
          (Nat.fib (2 * m) : ℤ) + (Nat.fib (2 * m - 2) : ℤ) := by
        rw [show 2 * ((m : ℤ) + 1) - 3 = ((2 * m - 1 : ℕ) : ℤ) by omega]
        change (luc (2 * m - 1) : ℤ) = _
        have h := luc_eq_fib_add (2 * m - 2)
        have h1 : 2 * m - 2 + 1 = 2 * m - 1 := by omega
        have h2 : 2 * m - 2 + 2 = 2 * m := by omega
        rwa [h1, h2] at h
      have hfib_prev := fib_add_two_sub (by omega : 2 ≤ 2 * m)
      have hfib1 : (Nat.fib (2 * m + 1) : ℤ) =
          (Nat.fib (2 * m) : ℤ) + (Nat.fib (2 * m - 1) : ℤ) := by
        have h := fib_add_two_Z (2 * m - 1)
        rwa [show 2 * m - 1 + 2 = 2 * m + 1 by omega, show 2 * m - 1 + 1 = 2 * m by omega] at h
      have hfib2 : (Nat.fib (2 * (m + 1)) : ℤ) =
          (Nat.fib (2 * m + 1) : ℤ) + (Nat.fib (2 * m) : ℤ) := by
        rw [show 2 * (m + 1) = 2 * m + 2 by omega]
        exact fib_add_two_Z (2 * m)
      rw [hluc]
      linarith

private lemma fib_sq_sub (m : ℕ) :
    (Nat.fib (m + 1) : ℤ) ^ 2 - (Nat.fib (m + 1) : ℤ) * (Nat.fib m : ℤ) - (Nat.fib m : ℤ) ^ 2 =
      (-1 : ℤ) ^ m := by
  induction m with
  | zero => simp
  | succ m ih =>
    have hf := fib_add_two_Z m
    have hpow : (-1 : ℤ) ^ (m + 1) = -(-1 : ℤ) ^ m := by rw [pow_succ]; ring
    rw [hf, hpow, ← ih]
    ring

private lemma fib_two_mul (m : ℕ) :
    (Nat.fib (2 * m) : ℤ) = (Nat.fib m : ℤ) * (2 * (Nat.fib (m + 1) : ℤ) - (Nat.fib m : ℤ)) := by
  rcases eq_or_ne m 0 with rfl | hm
  · simp
  · have h := Nat.fib_add (m - 1) m
    have hidx1 : m - 1 + m + 1 = 2 * m := by omega
    have hidx2 : m - 1 + 1 = m := by omega
    rw [hidx1, hidx2] at h
    have hprev := fib_add_two_sub (by omega : 2 ≤ m + 1)
    have heq1 : m + 1 - 1 = m := by omega
    have heq2 : m + 1 - 2 = m - 1 := by omega
    rw [heq1, heq2] at hprev
    have hq : (Nat.fib (2 * m) : ℤ) =
        (Nat.fib (m - 1) : ℤ) * (Nat.fib m : ℤ) + (Nat.fib m : ℤ) * (Nat.fib (m + 1) : ℤ) := by
      exact_mod_cast h
    have hsub : (Nat.fib (m - 1) : ℤ) = (Nat.fib (m + 1) : ℤ) - (Nat.fib m : ℤ) := by linarith
    rw [hq, hsub]
    ring

private lemma five_mul_a (m : ℕ) :
    5 * (a m : ℤ) = (Nat.fib (3 * m + 1) : ℤ) - (-1 : ℤ) ^ m * (Nat.fib (m + 2) : ℤ) := by
  have h3m : (Nat.fib (3 * m + 1) : ℤ) =
      (Nat.fib (2 * m) : ℤ) * (Nat.fib m : ℤ) +
        (Nat.fib (2 * m + 1) : ℤ) * (Nat.fib (m + 1) : ℤ) := by
    have h := Nat.fib_add (2 * m) m
    rw [show 2 * m + m + 1 = 3 * m + 1 by omega] at h
    exact_mod_cast h
  have h2m1 : (Nat.fib (2 * m + 1) : ℤ) =
      (Nat.fib m : ℤ) ^ 2 + (Nat.fib (m + 1) : ℤ) ^ 2 := by
    have h := Nat.fib_add m m
    rw [show m + m + 1 = 2 * m + 1 by omega] at h
    have hq : (Nat.fib (2 * m + 1) : ℤ) =
        (Nat.fib m : ℤ) * (Nat.fib m : ℤ) + (Nat.fib (m + 1) : ℤ) * (Nat.fib (m + 1) : ℤ) := by
      exact_mod_cast h
    linarith [sq (Nat.fib m : ℤ), sq (Nat.fib (m + 1) : ℤ)]
  have hfm2 := fib_add_two_Z m
  have hsq := fib_sq_sub m
  have h2m := fib_two_mul m
  have ha : (a m : ℤ) = (Nat.fib m : ℤ) ^ 2 * (Nat.fib (m + 1) : ℤ) := by
    unfold a; push_cast; ring
  rw [ha, h3m, h2m, h2m1, hfm2, ← hsq]
  ring

private lemma c_eq_a (m : ℕ) : c m = a m := by
  suffices h5 : 5 * (c m : ℤ) = 5 * (a m : ℤ) by omega
  by_cases hm : m % 2 = 1
  · set n := m / 2
    have hm_eq : m = 2 * n + 1 := by omega
    rw [hm_eq]
    simp only [c, show (2 * n + 1) % 2 = 1 by omega, ↓reduceIte,
      show (2 * n + 1) / 2 = n by omega]
    push_cast
    rw [b_ones (by omega : 1 ≤ n + 1), show 2 * (n + 1) = 2 * n + 2 by omega]
    rw [mul_add, Finset.mul_sum]
    have hinner : ∀ i ∈ Finset.Icc 1 n,
        5 * ∑ j ∈ Finset.Icc 1 (4 ^ i / 2), (b (2 ^ (n + i + 1) - 4 ^ i + j - 1) : ℤ) =
          (luc (2 * n + 4 * i + 2) : ℤ) +
            (2 : ℤ) ^ (2 * i - 1) * lucZ (2 * (n : ℤ) - 2 * (i : ℤ) - 1) := by
      intro i hi
      rw [Finset.mem_Icc] at hi
      have h4i : 4 ^ i = 2 ^ (2 * i) := by
        rw [show (4 : ℕ) = 2 ^ 2 by decide, ← pow_mul]
      have hhalf : 4 ^ i / 2 = 2 ^ (2 * i - 1) := by
        rw [h4i, show 2 * i = (2 * i - 1) + 1 by omega, pow_succ]
        exact Nat.mul_div_left _ (by decide)
      rw [hhalf, sum_Icc_eq_sum_range]
      have hcongr : ∑ u ∈ Finset.range (2 ^ (2 * i - 1)),
            (b (2 ^ (n + i + 1) - 4 ^ i + (u + 1) - 1) : ℤ) =
          ∑ u ∈ Finset.range (2 ^ (2 * i - 1)),
            (b (2 ^ (2 * i - 1) * (2 ^ (n + 1 - i + 1) - 2) + u) : ℤ) := by
        refine Finset.sum_congr rfl ?_
        intro u _
        have hmul : 2 ^ (2 * i - 1) * (2 ^ (n + 1 - i + 1) - 2) =
            2 ^ (n + i + 1) - 4 ^ i := by
          rw [Nat.mul_sub_left_distrib, ← pow_add, ← pow_succ, h4i]
          have h1 : 2 * i - 1 + (n + 1 - i + 1) = n + i + 1 := by omega
          have h2 : 2 * i - 1 + 1 = 2 * i := by omega
          rw [h1, h2]
        rw [hmul]
        have heq : 2 ^ (n + i + 1) - 4 ^ i + (u + 1) - 1 = 2 ^ (n + i + 1) - 4 ^ i + u := by
          omega
        rw [heq]
      rw [hcongr, sum_block_b (2 * i - 1) (n + 1 - i) (by omega)]
      have he1 : 3 * ((2 * i - 1 : ℕ) : ℤ) + 2 * ((n + 1 - i : ℕ) : ℤ) + 3 =
          ((2 * n + 4 * i + 2 : ℕ) : ℤ) := by
        have h2i : 1 ≤ 2 * i := by omega
        have hle : i ≤ n + 1 := by omega
        push_cast [h2i, hle]
        omega
      have he2 : 2 * ((n + 1 - i : ℕ) : ℤ) - 3 = 2 * (n : ℤ) - 2 * (i : ℤ) - 1 := by
        have : i ≤ n + 1 := by omega
        push_cast [this]
        omega
      rw [he1, he2, lucZ_nat]
    have houter :
        ∑ i ∈ Finset.Icc 1 n, 5 * ∑ j ∈ Finset.Icc 1 (4 ^ i / 2),
            (b (2 ^ (n + i + 1) - 4 ^ i + j - 1) : ℤ) =
          ∑ i ∈ Finset.Icc 1 n, ((luc (2 * n + 4 * i + 2) : ℤ) +
            (2 : ℤ) ^ (2 * i - 1) * lucZ (2 * (n : ℤ) - 2 * (i : ℤ) - 1)) :=
      Finset.sum_congr rfl hinner
    rw [houter, Finset.sum_add_distrib, sum_Icc_eq_sum_range, sum_Icc_eq_sum_range]
    have hA : ∑ k ∈ Finset.range n, (luc (2 * n + 4 * (k + 1) + 2) : ℤ) =
        (Nat.fib (6 * n + 4) : ℤ) - (Nat.fib (2 * n + 4) : ℤ) := by
      have h := lucZ_sum_step4 (2 * n + 4) n
      have hidx : 2 * n + 4 + 4 * n = 6 * n + 4 := by omega
      rw [hidx] at h
      rw [← h]
      refine Finset.sum_congr rfl ?_
      intro k _
      ring_nf
    have hB : ∑ k ∈ Finset.range n,
          (2 : ℤ) ^ (2 * (k + 1) - 1) * lucZ (2 * (n : ℤ) - 2 * ((k + 1 : ℕ) : ℤ) - 1) =
        -2 * (Nat.fib (2 * n) : ℤ) := by
      have h := odd_sum_B n
      rw [← h]
      refine Finset.sum_congr rfl ?_
      intro k _
      have he1 : 2 * (k + 1) - 1 = 2 * k + 1 := by omega
      have he2 : 2 * (n : ℤ) - 2 * ((k + 1 : ℕ) : ℤ) - 1 = 2 * (n : ℤ) - 2 * (k : ℤ) - 3 := by
        push_cast; ring
      rw [he1, he2]
    rw [hA, hB, five_mul_a (2 * n + 1)]
    have hpow : (-1 : ℤ) ^ (2 * n + 1) = -1 := by
      rw [pow_add, pow_mul]
      norm_num
    rw [hpow, show 3 * (2 * n + 1) + 1 = 6 * n + 4 by omega,
      show 2 * n + 1 + 2 = 2 * n + 3 by omega]
    have hf24 := fib_add_two_Z (2 * n + 2)
    have hf22 := fib_add_two_Z (2 * n)
    have hf23 := fib_add_two_Z (2 * n + 1)
    linarith
  · set n := m / 2
    have hm_eq : m = 2 * n := by omega
    rw [hm_eq]
    rcases eq_or_ne n 0 with hn0 | hn
    · rw [hn0]
      simp [c, a, b, bLoop]
    · simp only [c, show 2 * n % 2 = 0 by omega, show (0 : ℕ) ≠ 1 by decide, ↓reduceIte,
        show 2 * n / 2 = n by omega]
      push_cast
      rw [b_two_mul_ones (by omega : 1 ≤ n), mul_add, Finset.mul_sum]
      have hinner : ∀ i ∈ Finset.Icc 1 (n - 1),
          5 * ∑ j ∈ Finset.Icc 1 (4 ^ i), (b (2 ^ (n + i + 1) - 2 * 4 ^ i + j - 1) : ℤ) =
            (luc (2 * n + 4 * i + 3) : ℤ) +
              (2 : ℤ) ^ (2 * i) * lucZ (2 * (n : ℤ) - 2 * (i : ℤ) - 3) := by
        intro i hi
        rw [Finset.mem_Icc] at hi
        have h4i : 4 ^ i = 2 ^ (2 * i) := by
          rw [show (4 : ℕ) = 2 ^ 2 by decide, ← pow_mul]
        rw [h4i, sum_Icc_eq_sum_range]
        have hcongr : ∑ u ∈ Finset.range (2 ^ (2 * i)),
              (b (2 ^ (n + i + 1) - 2 * 2 ^ (2 * i) + (u + 1) - 1) : ℤ) =
            ∑ u ∈ Finset.range (2 ^ (2 * i)),
              (b (2 ^ (2 * i) * (2 ^ (n - i + 1) - 2) + u) : ℤ) := by
          refine Finset.sum_congr rfl ?_
          intro u _
          have hmul : 2 ^ (2 * i) * (2 ^ (n - i + 1) - 2) =
              2 ^ (n + i + 1) - 2 * 2 ^ (2 * i) := by
            rw [Nat.mul_sub_left_distrib, ← pow_add, mul_comm _ 2]
            have h1 : 2 * i + (n - i + 1) = n + i + 1 := by omega
            rw [h1]
          rw [hmul]
          have heq : 2 ^ (n + i + 1) - 2 * 2 ^ (2 * i) + (u + 1) - 1 =
              2 ^ (n + i + 1) - 2 * 2 ^ (2 * i) + u := by
            omega
          rw [heq]
        rw [hcongr, sum_block_b (2 * i) (n - i) (by omega)]
        have he1 : 3 * ((2 * i : ℕ) : ℤ) + 2 * ((n - i : ℕ) : ℤ) + 3 =
            ((2 * n + 4 * i + 3 : ℕ) : ℤ) := by
          have : i ≤ n := by omega
          push_cast [this]
          omega
        have he2 : 2 * ((n - i : ℕ) : ℤ) - 3 = 2 * (n : ℤ) - 2 * (i : ℤ) - 3 := by
          have : i ≤ n := by omega
          push_cast [this]
          omega
        rw [he1, he2, lucZ_nat]
      have houter :
          ∑ i ∈ Finset.Icc 1 (n - 1), 5 * ∑ j ∈ Finset.Icc 1 (4 ^ i),
              (b (2 ^ (n + i + 1) - 2 * 4 ^ i + j - 1) : ℤ) =
            ∑ i ∈ Finset.Icc 1 (n - 1), ((luc (2 * n + 4 * i + 3) : ℤ) +
              (2 : ℤ) ^ (2 * i) * lucZ (2 * (n : ℤ) - 2 * (i : ℤ) - 3)) :=
        Finset.sum_congr rfl hinner
      rw [houter, Finset.sum_add_distrib, sum_Icc_eq_sum_range, sum_Icc_eq_sum_range]
      have hA : ∑ k ∈ Finset.range (n - 1), (luc (2 * n + 4 * (k + 1) + 3) : ℤ) =
          (Nat.fib (6 * n + 1) : ℤ) - (Nat.fib (2 * n + 5) : ℤ) := by
        have h := lucZ_sum_step4 (2 * n + 5) (n - 1)
        have hidx : 2 * n + 5 + 4 * (n - 1) = 6 * n + 1 := by omega
        rw [hidx] at h
        rw [← h]
        refine Finset.sum_congr rfl ?_
        intro k _
        ring_nf
      have hB : ∑ k ∈ Finset.range (n - 1),
            (2 : ℤ) ^ (2 * (k + 1)) * lucZ (2 * (n : ℤ) - 2 * ((k + 1 : ℕ) : ℤ) - 3) =
          -4 * (Nat.fib (2 * n - 2) : ℤ) := by
        have h := even_sum_B (n - 1)
        have hidx : 2 * (n - 1) = 2 * n - 2 := by omega
        rw [hidx] at h
        rw [← h]
        refine Finset.sum_congr rfl ?_
        intro k _
        have h2pow : (2 : ℤ) ^ (2 * (k + 1)) = (4 : ℤ) ^ (k + 1) := by
          rw [show (4 : ℤ) = 2 ^ 2 by norm_num, ← pow_mul]
        have he2 : 2 * (n : ℤ) - 2 * ((k + 1 : ℕ) : ℤ) - 3 =
            2 * ((n - 1 : ℕ) : ℤ) - 2 * (k : ℤ) - 3 := by
          have : 1 ≤ n := by omega
          push_cast [this]
          ring
        rw [h2pow, he2]
      rw [hA, hB, five_mul_a (2 * n)]
      have hpow : (-1 : ℤ) ^ (2 * n) = 1 := by
        rw [pow_mul]
        norm_num
      rw [hpow, one_mul, show 3 * (2 * n) + 1 = 6 * n + 1 by omega]
      have hf25 := fib_add_two_Z (2 * n + 3)
      have hf24 := fib_add_two_Z (2 * n + 2)
      have hf23 := fib_add_two_Z (2 * n + 1)
      have hf22 := fib_add_two_Z (2 * n)
      have hf21 : (Nat.fib (2 * n + 1) : ℤ) =
          (Nat.fib (2 * n) : ℤ) + (Nat.fib (2 * n - 1) : ℤ) := by
        have h := fib_add_two_Z (2 * n - 1)
        rwa [show 2 * n - 1 + 2 = 2 * n + 1 by omega, show 2 * n - 1 + 1 = 2 * n by omega] at h
      have hf20 := fib_add_two_sub (by omega : 2 ≤ 2 * n)
      linarith

theorem main_proof :
    (∀ m : ℕ, c m = a m) ∧
    (∀ M : ℕ, ((List.range M).flatMap indices).Nodup) :=
  ⟨c_eq_a, indices_nodup_all⟩

end OMA.P_mo_463359

theorem OMA.solution : type_of% @OMA.S_mo_463359.main :=
  OMA.P_mo_463359.main_proof
