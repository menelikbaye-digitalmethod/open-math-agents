import OMAStatements.S_oeis_a387331

namespace OMA.A387331Cover

open OMA.S_oeis_a387331

def noDiv (p : ℕ) : ℕ → ℕ → Bool
  | 0, _ => false
  | f + 1, d => if p < d * d then true else (p % d != 0) && noDiv p f (d + 1)

theorem noDiv_spec (p : ℕ) : ∀ f d, noDiv p f d = true → ∀ m, d ≤ m → m * m ≤ p → ¬ m ∣ p := by
  intro f
  induction f with
  | zero => intro d h; simp [noDiv] at h
  | succ f ih =>
    intro d h m hdm hmp hdiv
    simp only [noDiv] at h
    split_ifs at h with hlt
    · have : d * d ≤ m * m := Nat.mul_le_mul hdm hdm
      omega
    · simp only [Bool.and_eq_true, bne_iff_ne, ne_eq] at h
      rcases Nat.eq_or_lt_of_le hdm with rfl | hlt2
      · exact h.1 (Nat.mod_eq_zero_of_dvd hdiv)
      · exact ih (d + 1) h.2 m hlt2 hmp hdiv

def primeB (p : ℕ) : Bool := decide (2 ≤ p) && noDiv p p 2

theorem primeB_spec (p : ℕ) (h : primeB p = true) : p.Prime := by
  simp only [primeB, Bool.and_eq_true, decide_eq_true_eq] at h
  by_contra hp
  have h0 : 0 < p := by omega
  have hsq := Nat.minFac_sq_le_self h0 hp
  have h2 : 2 ≤ p.minFac := (Nat.minFac_prime (by omega)).two_le
  exact noDiv_spec p p 2 h.2 p.minFac h2 (by nlinarith) (Nat.minFac_dvd p)

theorem pow_eq_one_iff (p e : ℕ) (hp : 1 < p) : (2 : ZMod p) ^ e = 1 ↔ 2 ^ e % p = 1 := by
  have : (2 : ZMod p) ^ e = ((2 ^ e : ℕ) : ZMod p) := by push_cast; rfl
  rw [this, ← Nat.cast_one, ZMod.natCast_eq_natCast_iff', Nat.mod_eq_of_lt hp]

/-- The same Lucas witnesses prove primality of `L.prod + 1` and maximal order of 2. -/
def lucas (L : List ℕ) : Bool :=
  let m := L.prod
  decide (1 < m) && (2 ^ m % (m + 1) == 1) &&
    L.all (fun q => primeB q && (2 ^ (m / q) % (m + 1) != 1))

private theorem good_of_dvd (L : List ℕ) {n : ℕ} (hc : lucas L = true) (hd : n ∣ L.prod) :
    ∃ k, Good n k := by
  obtain ⟨k, hk⟩ := hd
  let m := L.prod
  simp only [lucas, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, List.all_eq_true,
    bne_iff_ne] at hc
  obtain ⟨⟨hm, hfull⟩, hproper⟩ := hc
  have hm' : 1 < m := hm
  have hpow := (pow_eq_one_iff (m + 1) m (by omega)).2 hfull
  have hsub (q : ℕ) (hq : q.Prime) (hqm : q ∣ m) : (2 : ZMod (m + 1)) ^ (m / q) ≠ 1 := by
    have hqL := mem_list_primes_of_dvd_prod (L := L) (Nat.prime_iff.mp hq)
      (fun r hr => Nat.prime_iff.mp (primeB_spec r (hproper r hr).1)) hqm
    exact fun he => (hproper q hqL).2 ((pow_eq_one_iff _ _ (by omega)).1 he)
  refine ⟨k, ?_⟩
  unfold Good
  rw [← hk]
  exact ⟨lucas_primality (m+1) 2 (by simpa using hpow) (by simpa using hsub),
    (by change 2 < m+1; omega), orderOf_eq_of_pow_and_pow_div_prime (by omega : 0 < m) hpow hsub⟩

/-- Trial factors are only proposed here. Their product, primality, and Lucas tests
are all verified by `valid`, so its soundness is independent of this implementation. -/
private def factors : ℕ → ℕ → ℕ → List ℕ
  | 0, m, _ => [m]
  | fuel+1, m, q =>
    if m = 1 then []
    else if m < q*q then [m]
    else if m % q = 0 then q :: factors fuel (m/q) q
    else factors fuel m (q+1)

private def valid (n k : ℕ) : Bool :=
  let m := n*k
  let L := factors m m 2
  (L.prod == m) && lucas L

private theorem valid_spec {n k : ℕ} (h : valid n k = true) : ∃ j, Good n j := by
  simp only [valid, Bool.and_eq_true, beq_iff_eq] at h
  apply good_of_dvd _ h.2
  rw [h.1]
  exact Nat.dvd_mul_right n k

private def rows : ℕ → List ℕ → Bool
  | _, [] => true
  | n, k :: ks => (n % 8 == 0 || valid n k) && rows (n+1) ks

private def Covered (lo hi : ℕ) : Prop :=
  ∀ n, lo ≤ n → n < hi → ¬ 8 ∣ n → ∃ k, Good n k

private theorem rows_spec (ks : List ℕ) (lo : ℕ) (h : rows lo ks = true) :
    Covered lo (lo + ks.length) := by
  induction ks generalizing lo with
  | nil => intro n hlo hhi; simp at hhi; omega
  | cons k ks ih =>
    simp only [rows, Bool.and_eq_true] at h
    intro n hlo hhi h8
    by_cases he : n = lo
    · subst n
      have head := h.1
      simp only [Bool.or_eq_true, beq_iff_eq] at head
      rcases head with hzero | hgood
      · exact (h8 (Nat.dvd_of_mod_eq_zero hzero)).elim
      · exact valid_spec hgood
    · simp only [List.length_cons] at hhi
      exact ih (lo+1) h.2 n (by omega) (by omega) h8

private theorem append {a b c : ℕ} (h : Covered a b) (h' : Covered b c) : Covered a c := by
  intro n ha hc h8
  by_cases hb : n < b
  · exact h n ha hb h8
  · exact h' n (by omega) hc h8

/- The multipliers select 586 distinct prime moduli. Consecutive inputs are checked in small
blocks, so every check scans only its own multiplier list. -/
set_option maxRecDepth 4000 in
set_option maxHeartbeats 8000000 in
private theorem block0 : Covered 1 101 :=
  rows_spec [
    1228, 614, 582, 307, 290, 291, 268, 0, 194, 145, 206, 185, 226, 134, 148, 0, 194, 97,
    118, 111, 186, 103, 62, 0, 58, 113, 94, 67, 50, 74, 46, 0, 106, 97, 164, 103, 60, 59,
    118, 0, 140, 93, 46, 99, 196, 31, 54, 0, 132, 29, 68, 73, 66, 47, 100, 0, 58, 25, 38,
    37, 58, 23, 62, 0, 114, 53, 28, 51, 74, 82, 60, 0, 52, 30, 132, 51, 84, 59, 84, 0,
    146, 70, 102, 77, 172, 23, 38, 0, 68, 98, 76, 95, 42, 27, 78, 0, 18, 66, 44, 55] 1 (by decide +kernel)

set_option maxRecDepth 4000 in
set_option maxHeartbeats 8000000 in
private theorem block1 : Covered 101 201 :=
  rows_spec [
    42, 34, 22, 0, 84, 33, 156, 67, 154, 50, 20, 0, 26, 29, 76, 87, 108, 19, 78, 0, 36,
    29, 52, 43, 44, 31, 28, 0, 52, 57, 30, 33, 52, 14, 116, 0, 36, 37, 52, 41, 18, 30,
    110, 0, 10, 26, 44, 15, 180, 66, 28, 0, 116, 42, 140, 41, 60, 42, 22, 0, 42, 73, 100,
    35, 60, 51, 14, 0, 220, 86, 180, 31, 20, 19, 70, 0, 18, 34, 44, 49, 60, 38, 84, 0, 12,
    21, 94, 185, 90, 39, 12, 0, 10, 9, 38, 33, 18, 22, 70, 0] 101 (by decide +kernel)

set_option maxRecDepth 4000 in
set_option maxHeartbeats 8000000 in
private theorem block2 : Covered 201 301 :=
  rows_spec [
    20, 21, 126, 17, 28, 11, 84, 0, 138, 42, 70, 39, 20, 78, 68, 0, 18, 77, 54, 25, 42,
    10, 12, 0, 44, 13, 84, 17, 42, 38, 28, 0, 180, 54, 148, 17, 28, 39, 14, 0, 60, 18, 52,
    19, 36, 26, 28, 0, 34, 22, 60, 35, 114, 14, 70, 0, 84, 26, 28, 63, 60, 15, 140, 0, 42,
    26, 28, 7, 50, 58, 12, 0, 34, 18, 20, 63, 18, 26, 14, 0, 18, 9, 60, 15, 26, 55, 20, 0,
    12, 5, 6, 13, 12, 22, 84, 0, 108, 90, 30, 33] 201 (by decide +kernel)

set_option maxRecDepth 4000 in
set_option maxHeartbeats 8000000 in
private theorem block3 : Covered 301 401 :=
  rows_spec [
    90, 14, 14, 0, 20, 58, 4, 21, 12, 70, 12, 0, 300, 30, 28, 21, 300, 11, 60, 0, 52, 21,
    12, 39, 60, 50, 286, 0, 180, 30, 148, 35, 44, 7, 12, 0, 10, 110, 60, 43, 122, 90, 84,
    0, 26, 10, 44, 29, 10, 35, 36, 0, 180, 9, 12, 17, 26, 22, 44, 0, 60, 30, 12, 19, 42,
    42, 84, 0, 90, 6, 30, 19, 4, 47, 52, 0, 60, 45, 108, 23, 26, 6, 110, 0, 90, 5, 36,
    285, 42, 19, 660, 0, 10, 9, 20, 11, 84, 35, 100, 0] 301 (by decide +kernel)

set_option maxRecDepth 4000 in
set_option maxHeartbeats 8000000 in
private theorem block4 : Covered 401 501 :=
  rows_spec [
    12, 10, 132, 17, 42, 63, 36, 0, 204, 14, 12, 9, 60, 42, 28, 0, 18, 69, 68, 21, 156,
    35, 6, 0, 42, 10, 36, 39, 84, 34, 108, 0, 4, 9, 36, 85, 20, 27, 84, 0, 20, 21, 6, 5,
    132, 6, 60, 0, 42, 22, 60, 11, 132, 42, 36, 0, 36, 21, 52, 19, 156, 14, 12, 0, 60, 90,
    6, 27, 4, 74, 20, 0, 84, 14, 84, 53, 100, 7, 12, 0, 36, 30, 14, 9, 26, 26, 60, 0, 84,
    18, 78, 13, 36, 14, 20, 0, 20, 17, 4, 11] 401 (by decide +kernel)

set_option maxRecDepth 4000 in
set_option maxHeartbeats 8000000 in
private theorem block5 : Covered 501 601 :=
  rows_spec [
    10, 30, 6, 0, 36, 57, 84, 7, 42, 35, 30, 0, 60, 42, 84, 13, 34, 14, 12, 0, 36, 30, 12,
    65, 34, 70, 36, 0, 52, 21, 6, 13, 12, 14, 126, 0, 36, 25, 12, 29, 132, 6, 20, 0, 68,
    17, 84, 9, 28, 10, 6, 0, 12, 9, 4, 13, 90, 7, 12, 0, 42, 9, 36, 93, 36, 30, 30, 0, 12,
    13, 60, 63, 4, 10, 236, 0, 36, 6, 12, 27, 18, 3, 6, 0, 28, 6, 54, 11, 12, 42, 6, 0,
    42, 54, 30, 45, 36, 15, 78, 0] 501 (by decide +kernel)

set_option maxRecDepth 4000 in
set_option maxHeartbeats 8000000 in
private theorem block6 : Covered 601 701 :=
  rows_spec [
    42, 45, 12, 7, 26, 7, 6, 0, 42, 10, 78, 29, 42, 2, 44, 0, 84, 6, 54, 35, 28, 6, 12, 0,
    36, 150, 46, 15, 12, 14, 12, 0, 132, 150, 36, 13, 90, 30, 12, 0, 162, 26, 12, 27, 42,
    6, 54, 0, 12, 30, 6, 25, 36, 143, 6, 0, 18, 90, 60, 15, 12, 74, 14, 0, 60, 22, 70, 11,
    4, 6, 62, 0, 4, 5, 230, 55, 44, 30, 22, 0, 28, 61, 6, 45, 28, 42, 14, 0, 12, 13, 12,
    5, 34, 22, 20, 0, 58, 5, 60, 31] 601 (by decide +kernel)

set_option maxRecDepth 4000 in
set_option maxHeartbeats 8000000 in
private theorem block7 : Covered 701 801 :=
  rows_spec [
    18, 18, 54, 0, 84, 90, 6, 11, 4, 6, 20, 0, 2, 13, 22, 11, 20, 22, 14, 0, 60, 30, 20,
    15, 2, 6, 4, 0, 44, 21, 20, 21, 10, 42, 12, 0, 20, 45, 4, 3, 10, 15, 44, 0, 36, 2, 14,
    25, 90, 26, 6, 0, 20, 30, 20, 23, 18, 54, 38, 0, 2, 13, 22, 3, 26, 55, 6, 0, 10, 45,
    28, 9, 20, 18, 28, 0, 66, 21, 12, 21, 76, 330, 20, 0, 12, 5, 6, 35, 50, 10, 36, 0, 36,
    42, 14, 27, 44, 50, 22, 0] 701 (by decide +kernel)

set_option maxRecDepth 4000 in
set_option maxHeartbeats 8000000 in
private theorem block8 : Covered 801 901 :=
  rows_spec [
    12, 6, 36, 5, 58, 66, 44, 0, 2, 21, 12, 53, 4, 18, 20, 0, 58, 102, 20, 7, 20, 6, 30,
    0, 12, 30, 14, 21, 10, 14, 6, 0, 122, 9, 6, 47, 66, 34, 12, 0, 12, 78, 6, 99, 44, 3,
    60, 0, 20, 21, 6, 5, 4, 18, 36, 0, 18, 42, 22, 17, 28, 54, 6, 0, 4, 2, 4, 21, 44, 18,
    6, 0, 2, 10, 14, 23, 18, 42, 4, 0, 18, 10, 4, 27, 28, 3, 68, 0, 4, 66, 36, 3, 44, 30,
    84, 0, 10, 21, 12, 11] 801 (by decide +kernel)

set_option maxRecDepth 4000 in
set_option maxHeartbeats 8000000 in
private theorem block9 : Covered 901 1001 :=
  rows_spec [
    28, 30, 30, 0, 12, 66, 6, 21, 20, 18, 36, 0, 76, 18, 36, 13, 84, 26, 4, 0, 58, 78, 14,
    7, 18, 6, 4, 0, 42, 30, 70, 45, 4, 3, 20, 0, 10, 2, 100, 37, 50, 10, 94, 0, 18, 42, 6,
    7, 4, 42, 100, 0, 2, 50, 22, 15, 20, 6, 20, 0, 18, 18, 22, 15, 2, 7, 28, 0, 4, 13, 6,
    13, 12, 30, 20, 0, 20, 42, 60, 9, 100, 39, 14, 0, 28, 18, 60, 7, 2, 10, 22, 0, 90, 10,
    14, 43, 4, 2, 38, 0] 901 (by decide +kernel)

set_option maxRecDepth 4000 in
set_option maxHeartbeats 8000000 in
private theorem block10 : Covered 1001 1101 :=
  rows_spec [
    36, 5, 4, 15, 4, 3, 30, 0, 10, 18, 6, 81, 2, 42, 46, 0, 20, 21, 38, 107, 12, 15, 52,
    0, 36, 30, 36, 21, 28, 42, 12, 0, 4, 17, 150, 7, 98, 6, 4, 0, 50, 18, 44, 15, 60, 6,
    36, 0, 2, 17, 12, 35, 12, 18, 14, 0, 4, 26, 60, 45, 20, 3, 4, 0, 4, 6, 14, 7, 10, 63,
    22, 0, 36, 18, 52, 33, 90, 6, 30, 0, 82, 66, 20, 3, 20, 10, 4, 0, 4, 34, 6, 15, 4, 42,
    14, 0, 68, 14, 22, 5] 1001 (by decide +kernel)

set_option maxRecDepth 4000 in
set_option maxHeartbeats 8000000 in
private theorem block11 : Covered 1101 1201 :=
  rows_spec [
    28, 3, 6, 0, 18, 6, 30, 7, 18, 2, 22, 0, 10, 45, 6, 17, 10, 6, 14, 0, 2, 21, 4, 35,
    20, 18, 6, 0, 4, 18, 20, 15, 2, 15, 22, 0, 36, 6, 38, 19, 36, 30, 20, 0, 18, 2, 6, 5,
    42, 118, 6, 0, 52, 18, 30, 3, 114, 6, 4, 0, 12, 9, 86, 95, 36, 3, 14, 0, 2, 14, 6, 3,
    220, 27, 38, 0, 18, 6, 54, 21, 12, 3, 36, 0, 12, 21, 14, 27, 34, 15, 28, 0, 26, 18,
    12, 23, 84, 39, 14, 0] 1101 (by decide +kernel)

set_option maxRecDepth 4000 in
set_option maxHeartbeats 8000000 in
private theorem block12 : Covered 1201 1301 :=
  rows_spec [
    10, 21, 4, 33, 12, 6, 6, 0, 44, 13, 12, 15, 12, 3, 14, 0, 26, 21, 54, 5, 12, 39, 14,
    0, 10, 21, 68, 1, 2, 22, 30, 0, 4, 42, 6, 3, 36, 27, 20, 0, 20, 14, 4, 3, 26, 6, 38,
    0, 10, 18, 6, 75, 60, 23, 12, 0, 50, 6, 14, 7, 10, 6, 52, 0, 84, 66, 36, 75, 2, 18,
    36, 0, 34, 45, 14, 15, 20, 6, 12, 0, 12, 81, 44, 13, 36, 6, 28, 0, 2, 21, 36, 3, 36,
    27, 38, 0, 4, 6, 22, 15] 1201 (by decide +kernel)

set_option maxRecDepth 4000 in
set_option maxHeartbeats 8000000 in
private theorem block13 : Covered 1301 1401 :=
  rows_spec [
    20, 3, 84, 0, 12, 18, 20, 75, 18, 3, 22, 0, 20, 9, 28, 45, 28, 30, 38, 0, 156, 6, 76,
    37, 36, 7, 4, 0, 2, 30, 60, 11, 4, 35, 44, 0, 26, 2, 12, 3, 20, 31, 20, 0, 10, 2, 14,
    7, 42, 115, 22, 0, 20, 22, 78, 15, 100, 11, 44, 0, 12, 14, 6, 39, 12, 3, 14, 0, 4, 14,
    12, 21, 12, 7, 4, 0, 28, 6, 20, 61, 12, 6, 52, 0, 20, 17, 30, 11, 4, 10, 12, 0, 10,
    29, 20, 27, 18, 30, 70, 0] 1301 (by decide +kernel)

set_option maxRecDepth 4000 in
set_option maxHeartbeats 8000000 in
private theorem block14 : Covered 1401 1501 :=
  rows_spec [
    2, 9, 60, 9, 28, 27, 6, 0, 2, 42, 6, 45, 26, 3, 12, 0, 66, 2, 28, 3, 18, 10, 4, 0, 28,
    1, 6, 27, 4, 11, 46, 0, 20, 10, 4, 11, 4, 7, 44, 0, 10, 30, 12, 15, 26, 10, 100, 0,
    12, 1, 20, 3, 4, 2, 76, 0, 36, 22, 12, 17, 20, 10, 44, 0, 154, 5, 28, 21, 2, 6, 22, 0,
    26, 10, 92, 25, 10, 2, 12, 0, 2, 5, 46, 17, 130, 22, 6, 0, 10, 18, 38, 1, 90, 7, 6, 0,
    18, 45, 12, 13] 1401 (by decide +kernel)

set_option maxRecDepth 4000 in
set_option maxHeartbeats 8000000 in
private theorem block15 : Covered 1501 1601 :=
  rows_spec [
    12, 3, 54, 0, 18, 10, 4, 15, 2, 10, 62, 0, 4, 9, 12, 27, 20, 19, 12, 0, 28, 1, 36, 15,
    4, 11, 14, 0, 74, 13, 52, 53, 10, 3, 14, 0, 28, 5, 20, 33, 2, 14, 4, 0, 28, 10, 6, 9,
    4, 14, 22, 0, 12, 33, 22, 47, 4, 6, 20, 0, 18, 38, 12, 165, 60, 10, 4, 0, 4, 6, 38,
    49, 10, 3, 22, 0, 44, 25, 4, 5, 12, 18, 30, 0, 60, 18, 70, 21, 12, 7, 6, 0, 2, 22, 12,
    25, 4, 11, 4, 0] 1501 (by decide +kernel)

set_option maxRecDepth 4000 in
set_option maxHeartbeats 8000000 in
private theorem block16 : Covered 1601 1701 :=
  rows_spec [
    2, 6, 6, 3, 42, 18, 6, 0, 28, 29, 12, 33, 20, 22, 76, 0, 4, 1, 20, 19, 28, 6, 44, 0,
    12, 2, 36, 9, 28, 10, 38, 0, 12, 29, 60, 51, 60, 10, 28, 0, 28, 10, 6, 3, 36, 15, 20,
    0, 2, 6, 6, 15, 2, 7, 54, 0, 76, 5, 4, 7, 36, 3, 4, 0, 10, 61, 14, 7, 12, 3, 30, 0, 2,
    33, 4, 17, 4, 6, 12, 0, 12, 6, 14, 39, 2, 3, 28, 0, 12, 22, 78, 31, 10, 30, 12, 0, 20,
    10, 22, 11] 1601 (by decide +kernel)

set_option maxRecDepth 4000 in
set_option maxHeartbeats 8000000 in
private theorem block17 : Covered 1701 1801 :=
  rows_spec [
    10, 3, 20, 0, 52, 2, 4, 9, 12, 18, 6, 0, 20, 9, 38, 21, 4, 11, 38, 0, 20, 14, 22, 27,
    90, 3, 14, 0, 4, 2, 12, 1, 2, 2, 30, 0, 4, 22, 20, 9, 52, 3, 6, 0, 2, 1, 46, 5, 2, 7,
    12, 0, 4, 9, 110, 21, 20, 2, 22, 0, 18, 9, 12, 5, 36, 2, 4, 0, 2, 14, 60, 5, 2, 34,
    14, 0, 4, 2, 14, 33, 18, 18, 12, 0, 10, 22, 6, 15, 10, 42, 12, 0, 44, 5, 54, 41, 26,
    6, 12, 0] 1701 (by decide +kernel)

set_option maxRecDepth 4000 in
set_option maxHeartbeats 8000000 in
private theorem block18 : Covered 1801 1901 :=
  rows_spec [
    12, 14, 14, 15, 12, 15, 4, 0, 4, 6, 6, 33, 4, 3, 28, 0, 20, 10, 60, 9, 2, 18, 14, 0,
    10, 38, 14, 9, 2, 18, 6, 0, 26, 42, 30, 13, 4, 2, 14, 0, 20, 29, 60, 39, 18, 7, 6, 0,
    12, 9, 28, 3, 20, 2, 6, 0, 18, 21, 20, 15, 90, 35, 44, 0, 26, 2, 36, 5, 4, 10, 30, 0,
    10, 5, 12, 1, 50, 50, 4, 0, 26, 25, 62, 5, 12, 47, 4, 0, 2, 9, 22, 21, 4, 3, 86, 0, 4,
    2, 44, 21] 1801 (by decide +kernel)

set_option maxRecDepth 4000 in
set_option maxHeartbeats 8000000 in
private theorem block19 : Covered 1901 2001 :=
  rows_spec [
    2, 50, 46, 0, 12, 1, 6, 25, 28, 11, 30, 0, 20, 10, 22, 3, 4, 10, 12, 0, 12, 9, 54, 9,
    18, 11, 46, 0, 4, 1, 6, 9, 12, 14, 14, 0, 26, 2, 4, 57, 18, 3, 86, 0, 82, 6, 4, 15,
    18, 10, 22, 0, 2, 10, 132, 21, 4, 30, 12, 0, 2, 50, 4, 29, 2, 7, 20, 0, 4, 14, 6, 9,
    2, 30, 4, 0, 20, 1, 20, 5, 28, 11, 4, 0, 18, 45, 4, 5, 10, 7, 20, 0, 12, 2, 20, 1, 44,
    19, 84, 0] 1901 (by decide +kernel)

private theorem all_covered : Covered 1 2001 :=
  append block0 (append block1 (append block2 (append block3 (append block4 (append block5 (append block6 (append block7 (append block8 (append block9 (append block10 (append block11 (append block12 (append block13 (append block14 (append block15 (append block16 (append block17 (append block18 (block19)))))))))))))))))))

theorem exists_good (n : ℕ) (h1 : 1 ≤ n) (h2 : n ≤ 2000) (h8 : ¬ 8 ∣ n) : ∃ k, Good n k :=
  all_covered n h1 (by omega) h8

end OMA.A387331Cover


open OMA.S_oeis_a387331 in
theorem OMA.solution : type_of% @OMA.S_oeis_a387331.main := by
  classical
  intro n h1 h2 h8
  have hex := OMA.A387331Cover.exists_good n h1 h2 h8
  rw [a, dif_pos hex]
  exact Nat.pos_of_ne_zero fun hz => Nat.not_prime_one (by simpa using ((Nat.find_eq_zero hex).1 hz).1)
