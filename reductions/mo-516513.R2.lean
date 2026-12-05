import OMAStatements.S_mo_516513

/-!
An odd primitive abundant number with at most four distinct prime factors has
the required half-sum. For sorted prime factors, geometric bounds on the
abundancy ratio restrict the smaller primes. Certified exponent boxes then
bound the last prime. Each remaining box is either nonabundant or contains
an abundant divisor with an explicit half-sum. Primitivity forces equality
with that divisor.

The result also holds for every number with exactly five distinct prime
factors. Geometric bounds restrict the first four primes to 410 cases.
Exponent boxes either rule out abundance, exhibit an abundant proper
divisor, or prove the requested sum by a disjoint prime-power identity.
Finite bitsets establish the starting subset sums for a growing interval.

There are 584 distinct half-sum witnesses. The numbers agree with the two
rows in T. D. Noe's OEIS A188439 table. The Lean checker verifies the bounds
and each divisibility and sum identity directly from the certificate data.
-/

namespace AbundantLayers

open Finset

private def Represents (n k : ℕ) : Prop :=
  ∃ s ⊆ n.divisors, ∑ d ∈ s, d = k

private def MinusHalf (n deficit : ℕ) : Prop :=
  ∃ k : ℕ, Represents n k ∧ 2 * k + deficit = n

private theorem rep_of_dvd {m n k : ℕ} (divides : m ∣ n) (positive : n ≠ 0)
    (rep : Represents m k) : Represents n k := by
  obtain ⟨s, h, sum⟩ := rep
  refine ⟨s, ?_, sum⟩
  intro d hd
  exact Nat.mem_divisors.mpr ⟨(Nat.mem_divisors.mp (h hd)).1.trans divides, positive⟩

private theorem layer_sum {n p e a b : ℕ} (positive : 0 < n) (prime : p.Prime)
    (notDvd : ¬ p ∣ n) (ra : Represents n a) (rb : Represents (n * p ^ e) b) :
    Represents (n * p ^ (e+1)) (a + p * b) := by
  obtain ⟨s, hs, sumS⟩ := ra
  obtain ⟨t, ht, sumT⟩ := rb
  have targetPos : n * p ^ (e + 1) ≠ 0 := (Nat.mul_pos positive (pow_pos prime.pos _)).ne'
  have targetForm : n * p ^ (e+1) = p * (n * p ^ e) := by rw [pow_succ']; ring
  let scaled := t.image (fun x => p * x)
  have disjoint : Disjoint s scaled := by
    apply Finset.disjoint_left.mpr
    intro d ds dt
    obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp dt
    exact notDvd ((dvd_mul_right p x).trans (Nat.mem_divisors.mp (hs ds)).1)
  refine ⟨s ∪ scaled, ?_, ?_⟩
  · intro d hd
    rcases Finset.mem_union.mp hd with ds | dt
    · exact Nat.mem_divisors.mpr
        ⟨(Nat.mem_divisors.mp (hs ds)).1.trans (dvd_mul_right n _), targetPos⟩
    · obtain ⟨x, xt, rfl⟩ := Finset.mem_image.mp dt
      exact Nat.mem_divisors.mpr ⟨targetForm ▸ Nat.mul_dvd_mul_left p
        (Nat.mem_divisors.mp (ht xt)).1, targetPos⟩
  · rw [Finset.sum_union disjoint]
    unfold scaled
    rw [Finset.sum_image, ← Finset.mul_sum, sumS, sumT]
    intro x _ y _ eq
    exact Nat.eq_of_mul_eq_mul_left prime.pos eq

private theorem same_deficit_pow {n p d a : ℕ} (positive : 0 < n) (prime : p.Prime)
    (notDvd : ¬ p ∣ n) (base : MinusHalf n d) (digit : Represents n a)
    (digitEq : 2 * a + d = p * d) (e : ℕ) : MinusHalf (n * p ^ e) d := by
  induction e with
  | zero => simpa using base
  | succ e ih =>
    obtain ⟨k, hk, eq⟩ := ih
    refine ⟨a + p*k, layer_sum positive prime notDvd digit hk, ?_⟩
    calc
      2 * (a + p*k) + d = (2*a+d) + p*(2*k) := by ring
      _ = p*(2*k+d) := by rw [digitEq]; ring
      _ = n * p^(e+1) := by rw [eq, pow_succ']; ring

private def ListRep (allowed : List ℕ) (value : ℕ) : Prop :=
  ∃ s ⊆ allowed.toFinset, ∑ d ∈ s, d = value

private def ListBand (allowed : List ℕ) (lo hi : ℕ) : Prop :=
  ∀ k : ℕ, lo ≤ k → k ≤ hi → ListRep allowed k



private theorem extendBand {allowed : List ℕ} {lo hi d : ℕ} (reach : ListBand allowed lo hi)
    (fresh : d ∉ allowed) (step : d ≤ hi - lo + 1) (validInterval : lo ≤ hi) :
    ListBand (d :: allowed) lo (hi + d) := by
  intro k lower upper
  let A := allowed.toFinset
  have insertEq : (d :: allowed).toFinset = insert d A := by simp [A]
  by_cases old : k ≤ hi
  · obtain ⟨s, inside, eq⟩ := reach k lower old
    exact ⟨s, insertEq ▸ inside.trans (subset_insert d A), eq⟩
  · obtain ⟨s, inside, eq⟩ := reach (k-d) (by omega) (by omega)
    have distinct : d ∉ s := fun mem => fresh (List.mem_toFinset.mp (inside mem))
    refine ⟨insert d s, ?_, ?_⟩
    · rw [insertEq]
      exact Finset.insert_subset_insert d inside
    · rw [Finset.sum_insert distinct, eq]
      omega



private def checkBandGrowth (lo hi : ℕ) (allowed : List ℕ) : List ℕ → Bool
  | [] => true
  | d :: rest =>
      decide (d ∉ allowed) && (decide (d ≤ hi - lo + 1) && checkBandGrowth lo (hi+d) (d::allowed) rest)

private theorem checkBandGrowth_sound {growth : List ℕ} {allowed : List ℕ} {lo hi : ℕ}
    (interval : lo ≤ hi) (start : ListBand allowed lo hi)
    (verified : checkBandGrowth lo hi allowed growth = true) :
    ListBand (growth.reverse ++ allowed) lo (hi + growth.sum) := by
  induction growth generalizing allowed hi with
  | nil => simpa using start
  | cons d rest ih =>
    simp only [checkBandGrowth, Bool.and_eq_true, decide_eq_true_eq] at verified
    obtain ⟨fresh, small, next⟩ := verified
    have grow := extendBand start fresh small interval
    have reach := ih (hi := hi+d) (by omega) grow next
    simpa [List.reverse_cons, List.append_assoc, Nat.add_assoc] using reach



private theorem checkedRepresent {n k : ℕ} (positive : n ≠ 0) (terms : List ℕ)
    (nodup : terms.Nodup) (divides : terms.all (fun d => decide (d ∣ n)) = true)
    (sum : terms.sum = k) : Represents n k := by
  refine ⟨terms.toFinset, ?_, ?_⟩
  · intro d hd
    have h := List.all_eq_true.mp divides d (List.mem_toFinset.mp hd)
    exact Nat.mem_divisors.mpr ⟨of_decide_eq_true h, positive⟩
  · rw [List.sum_toFinset _ nodup]
    simpa using sum



private theorem same_deficit_from {n p d a lo hi : ℕ} (positive : 0 < n) (prime : p.Prime)
    (notDvd : ¬ p ∣ n) (base : MinusHalf (n * p^lo) d) (digit : Represents n a)
    (digitEq : 2 * a + d = p * d) (grow : lo ≤ hi) : MinusHalf (n * p^hi) d := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le grow
  clear grow
  induction k with
  | zero => simpa using base
  | succ k ih =>
    obtain ⟨b, represented, eq⟩ := ih
    refine ⟨a + p*b, layer_sum positive prime notDvd digit represented, ?_⟩
    calc
      2 * (a + p*b) + d = (2*a+d) + p*(2*b) := by ring
      _ = p*(2*b+d) := by rw [digitEq]; ring
      _ = n * p^(lo+k.succ) := by rw [eq, Nat.add_succ, pow_succ']; ring

private theorem lift_plus_offset {n p d a c e : ℕ} (positive : 0 < n) (prime : p.Prime)
    (notDvd : ¬ p ∣ n) (base : MinusHalf n d) (repeatDigit : Represents n a)
    (repeatEq : 2 * a + d = p * d) (firstDigit : Represents n c)
    (firstEq : 2 * c = p * d + 1) (power : 0 < e) :
    Represents (n * p^e) ((n * p^e + 1) / 2) := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero power.ne'
  obtain ⟨k, hk, eq⟩ := same_deficit_pow positive prime notDvd base repeatDigit repeatEq j
  have twice : 2 * (c + p*k) = n * p^(j+1) + 1 := by
    calc
      2 * (c + p*k) = 2*c + p*(2*k) := by ring
      _ = p*(2*k+d)+1 := by rw [firstEq]; ring
      _ = n * p^(j+1) + 1 := by rw [eq, pow_succ']; ring
  have value : c + p*k = (n * p^(j+1) + 1) / 2 := by omega
  rw [← value]
  exact layer_sum positive prime notDvd firstDigit hk

private theorem plusHalf_of_offsetBand {n p d e lo hi : ℕ} (positive : 0 < n)
    (prime : p.Prime) (p3 : 3 ≤ p) (dOdd : Odd d) (notDvd : ¬ p ∣ n) (ePos : 0 < e)
    (base : MinusHalf n d) (band : ∀ k : ℕ, lo ≤ k → k ≤ hi → Represents n k)
    (low : 2 * lo + d ≤ p * d) (high : p * d + 1 ≤ 2 * hi) :
    Represents (n * p^e) ((n * p^e + 1) / 2) := by
  have pOdd := prime.odd_of_ne_two (by omega)
  have prodOdd := Nat.odd_iff.mp (pOdd.mul dOdd)
  have dRem := Nat.odd_iff.mp dOdd
  exact lift_plus_offset positive prime notDvd base
    (band ((p*d-d)/2) (by omega) (by omega)) (by omega)
    (band ((p*d+1)/2) (by omega) (by omega)) (by omega) ePos

private def checkRep (n value : ℕ) (terms : List ℕ) : Bool :=
  decide (n ≠ 0) && decide terms.Nodup && (terms.all (fun d => decide (d ∣ n))) &&
    decide (terms.sum = value)

private theorem checkRep_sound {n value : ℕ} {terms : List ℕ}
    (ok : checkRep n value terms = true) : Represents n value := by
  simp only [checkRep, Bool.and_eq_true, decide_eq_true_eq] at ok
  exact checkedRepresent ok.1.1.1 terms ok.1.1.2 ok.1.2 ok.2

private def checkMinus (n deficit : ℕ) (terms : List ℕ) : Bool :=
  checkRep n terms.sum terms && decide (2 * terms.sum + deficit = n)

private theorem checkMinus_sound {n deficit : ℕ} {terms : List ℕ}
    (ok : checkMinus n deficit terms = true) : MinusHalf n deficit := by
  simp only [checkMinus, Bool.and_eq_true, decide_eq_true_eq] at ok
  exact ⟨_, checkRep_sound ok.1, ok.2⟩


private def checkOffsetDigit (n p d : ℕ) (terms : List ℕ) : Bool :=
  checkRep n terms.sum terms && decide (2 * terms.sum + d = p * d)

private theorem checkOffsetDigit_sound {n p d : ℕ} {terms : List ℕ}
    (ok : checkOffsetDigit n p d terms = true) : ∃ a, Represents n a ∧ 2*a+d = p*d := by
  simp only [checkOffsetDigit, Bool.and_eq_true, decide_eq_true_eq] at ok
  exact ⟨_, checkRep_sound ok.1, ok.2⟩

private def sumByMask : List ℕ → ℕ → ℕ
  | [], _ => 0
  | d :: ds, mask => (if mask % 2 = 1 then d else 0) + sumByMask ds (mask / 2)

private theorem sumByMask_rep {ds : List ℕ} (distinct : ds.Nodup) (mask : ℕ) :
    ListRep ds (sumByMask ds mask) := by
  induction ds generalizing mask with
  | nil => exact ⟨∅, by simp, by simp [sumByMask]⟩
  | cons d rest ih =>
    have split := List.nodup_cons.mp distinct
    obtain ⟨s, h, sum⟩ := ih split.2 (mask / 2)
    rw [sumByMask]
    by_cases picked : mask % 2 = 1
    · have fresh : d ∉ s := fun x => split.1 (List.mem_toFinset.mp (h x))
      refine ⟨insert d s, ?_, ?_⟩
      · rw [List.toFinset_cons]
        exact Finset.insert_subset_insert d h
      · rw [Finset.sum_insert fresh, if_pos picked, sum]
    · refine ⟨s, ?_, ?_⟩
      · rw [List.toFinset_cons]
        exact h.trans (subset_insert d rest.toFinset)
      · simpa [if_neg picked] using sum

private def verifyMasks (allowed : List ℕ) : ℕ → List ℕ → Bool
  | _, [] => true
  | k, mask :: rest => decide (sumByMask allowed mask = k) && verifyMasks allowed (k+1) rest

private theorem verifyMasks_sound {allowed masks : List ℕ} {start k : ℕ}
    (distinct : allowed.Nodup) (checked : verifyMasks allowed start masks = true)
    (low : start ≤ k) (high : k < start + masks.length) : ListRep allowed k := by
  induction masks generalizing start with
  | nil => simp at high; omega
  | cons mask rest ih =>
    simp only [verifyMasks, Bool.and_eq_true, decide_eq_true_eq] at checked
    by_cases first : k = start
    · rw [first, ← checked.1]
      exact sumByMask_rep distinct mask
    · simp only [List.length_cons] at high
      exact ih checked.2 (by omega) (by omega)

private theorem listBand_of_masks {allowed masks : List ℕ} {lo hi : ℕ}
    (distinct : allowed.Nodup) (checked : verifyMasks allowed lo masks = true)
    (length : hi < lo + masks.length) : ListBand allowed lo hi := by
  intro k low high
  exact verifyMasks_sound distinct checked low (high.trans_lt length)

private structure SeedCoverage where
  lo : ℕ
  hi : ℕ
  initial : List ℕ
  ordered : lo ≤ hi
  reaches : ListBand initial lo hi

private def SeedCoverage.checkGrowth (seed : SeedCoverage) (support : ℕ) (extra : List ℕ) : Bool :=
  decide (0 < support) && (seed.initial ++ extra).all (fun d => decide (d ∣ support)) &&
    checkBandGrowth seed.lo seed.hi seed.initial extra

private theorem SeedCoverage.checkGrowth_sound {seed : SeedCoverage} {support : ℕ} {extra : List ℕ}
    (ok : seed.checkGrowth support extra = true) {k : ℕ}
    (lower : seed.lo ≤ k) (upper : k ≤ seed.hi + extra.sum) : Represents support k := by
  simp only [SeedCoverage.checkGrowth, Bool.and_eq_true, decide_eq_true_eq] at ok
  obtain ⟨⟨positive, divides⟩, expands⟩ := ok
  obtain ⟨s, contained, total⟩ :=
    checkBandGrowth_sound seed.ordered seed.reaches expands k lower upper
  refine ⟨s, ?_, total⟩
  intro d hd
  have isListed := List.mem_toFinset.mp (contained hd)
  have occurs : d ∈ seed.initial ++ extra := by
    simpa only [List.mem_append, List.mem_reverse, or_comm] using isListed
  exact Nat.mem_divisors.mpr
    ⟨of_decide_eq_true (List.all_eq_true.mp divides d occurs), positive.ne'⟩

private def fiveSeed0 : SeedCoverage :=
  ⟨3,13,[1, 3, 5, 7],by decide,
    listBand_of_masks (masks := [2, 3, 4, 5, 8, 9, 7, 10, 11, 12, 13])
      (by decide) (by decide +kernel) (by decide)⟩

private def fiveSeed1 : SeedCoverage :=
  ⟨3,17,[1, 3, 5, 7, 13],by decide,
    listBand_of_masks (masks := [2, 3, 4, 5, 8, 9, 7, 10, 11, 12, 16, 17, 14, 18, 19])
      (by decide) (by decide +kernel) (by decide)⟩

private def fiveSeed2 : SeedCoverage :=
  ⟨15,49,[1, 3, 5, 7, 15, 17, 21],by decide,
    listBand_of_masks (masks := [16, 17, 32, 33, 19, 34, 64, 65, 37, 66, 67, 68, 69, 72, 73, 71, 74, 75, 76, 77, 50, 80, 81, 96, 97, 83, 98, 99, 100, 101, 104, 105, 103, 106, 107])
      (by decide) (by decide +kernel) (by decide)⟩

private def fiveSeed3 : SeedCoverage :=
  ⟨18,52,[1, 3, 5, 7, 15, 19, 21],by decide,
    listBand_of_masks (masks := [18, 32, 33, 64, 65, 35, 66, 67, 68, 69, 72, 73, 71, 74, 75, 76, 77, 49, 80, 81, 51, 82, 96, 97, 85, 98, 99, 100, 101, 104, 105, 103, 106, 107, 108])
      (by decide) (by decide +kernel) (by decide)⟩

private def fiveSeed4 : SeedCoverage :=
  ⟨18,42,[1, 3, 5, 7, 15, 19, 21],by decide,
    listBand_of_masks (masks := [18, 32, 33, 64, 65, 35, 66, 67, 68, 69, 72, 73, 71, 74, 75, 76, 77, 49, 80, 81, 51, 82, 96, 97, 85])
      (by decide) (by decide +kernel) (by decide)⟩

private def fiveSeed5 : SeedCoverage :=
  ⟨18,52,[1, 3, 5, 7, 15, 21, 23],by decide,
    listBand_of_masks (masks := [18, 19, 20, 32, 33, 64, 65, 35, 66, 67, 68, 69, 72, 73, 71, 74, 75, 76, 77, 49, 80, 81, 51, 82, 83, 84, 96, 97, 89, 98, 99, 100, 101, 104, 105])
      (by decide) (by decide +kernel) (by decide)⟩

private def fiveSeed6 : SeedCoverage :=
  ⟨18,42,[1, 3, 5, 7, 15, 21, 23],by decide,
    listBand_of_masks (masks := [18, 19, 20, 32, 33, 64, 65, 35, 66, 67, 68, 69, 72, 73, 71, 74, 75, 76, 77, 49, 80, 81, 51, 82, 83])
      (by decide) (by decide +kernel) (by decide)⟩

private def fiveSeed7 : SeedCoverage :=
  ⟨18,46,[1, 3, 5, 7, 15, 21, 25],by decide,
    listBand_of_masks (masks := [18, 19, 20, 32, 33, 25, 34, 64, 65, 37, 66, 67, 68, 69, 72, 73, 71, 74, 75, 76, 77, 50, 80, 81, 53, 82, 83, 84, 96])
      (by decide) (by decide +kernel) (by decide)⟩

private def fiveSeed8 : SeedCoverage :=
  ⟨18,48,[1, 3, 5, 7, 15, 21, 25],by decide,
    listBand_of_masks (masks := [18, 19, 20, 32, 33, 25, 34, 64, 65, 37, 66, 67, 68, 69, 72, 73, 71, 74, 75, 76, 77, 50, 80, 81, 53, 82, 83, 84, 96, 97, 89])
      (by decide) (by decide +kernel) (by decide)⟩

private def fiveSeed9 : SeedCoverage :=
  ⟨18,52,[1, 3, 5, 7, 15, 21, 25],by decide,
    listBand_of_masks (masks := [18, 19, 20, 32, 33, 25, 34, 64, 65, 37, 66, 67, 68, 69, 72, 73, 71, 74, 75, 76, 77, 50, 80, 81, 53, 82, 83, 84, 96, 97, 89, 98, 99, 100, 101])
      (by decide) (by decide +kernel) (by decide)⟩

set_option maxRecDepth 7000 in
set_option maxHeartbeats 3000000 in
private def fiveSeed10 : SeedCoverage :=
  ⟨18,146,[1, 3, 5, 7, 15, 21, 35, 43, 105],by decide,
    listBand_of_masks (masks := [18, 19, 20, 32, 33, 25, 34, 35, 36, 37, 40, 41, 39, 42, 43, 44, 45, 64, 65, 49, 66, 67, 68, 69, 72, 128, 129, 74, 130, 131, 132, 133, 136, 137, 135, 138, 139, 140, 141, 97, 144, 145, 99, 146, 147, 148, 160, 161, 153, 162, 163, 164, 165, 168, 169, 167, 170, 171, 172, 173, 192, 193, 177, 194, 195, 196, 197, 200, 201, 199, 202, 203, 204, 205, 189, 208, 209, 191, 210, 211, 212, 224, 225, 217, 226, 227, 228, 256, 257, 233, 258, 259, 260, 261, 264, 265, 263, 266, 267, 268, 269, 244, 272, 273, 249, 274, 275, 276, 288, 289, 281, 290, 291, 292, 293, 296, 297, 295, 298, 299, 300, 301, 320, 321, 305, 322, 323, 324, 325])
      (by decide) (by decide +kernel) (by decide)⟩

set_option maxRecDepth 7000 in
set_option maxHeartbeats 3000000 in
private def fiveSeed11 : SeedCoverage :=
  ⟨18,158,[1, 3, 5, 7, 15, 21, 35, 47, 105],by decide,
    listBand_of_masks (masks := [18, 19, 20, 32, 33, 25, 34, 35, 36, 37, 40, 41, 39, 42, 43, 44, 45, 64, 65, 49, 66, 67, 68, 69, 72, 73, 71, 74, 75, 128, 129, 61, 130, 131, 132, 133, 136, 137, 135, 138, 139, 140, 141, 100, 144, 145, 105, 146, 147, 148, 160, 161, 153, 162, 163, 164, 165, 168, 169, 167, 170, 171, 172, 173, 192, 193, 177, 194, 195, 196, 197, 200, 201, 199, 202, 203, 204, 205, 189, 208, 209, 191, 210, 211, 212, 224, 225, 256, 257, 227, 258, 259, 260, 261, 264, 265, 263, 266, 267, 268, 269, 241, 272, 273, 243, 274, 275, 276, 288, 289, 281, 290, 291, 292, 293, 296, 297, 295, 298, 299, 300, 301, 320, 321, 305, 322, 323, 324, 325, 328, 329, 327, 330, 331, 384, 385, 317, 386, 387, 388, 389])
      (by decide) (by decide +kernel) (by decide)⟩

set_option maxRecDepth 7000 in
set_option maxHeartbeats 3000000 in
private def fiveSeed12 : SeedCoverage :=
  ⟨71,276,[1, 3, 5, 7, 15, 21, 35, 53, 105, 159],by decide,
    listBand_of_masks (masks := [146, 147, 148, 160, 161, 153, 162, 163, 164, 165, 168, 169, 167, 170, 171, 172, 173, 192, 193, 177, 194, 195, 196, 197, 200, 201, 199, 202, 203, 204, 205, 189, 208, 209, 256, 257, 211, 258, 259, 260, 261, 264, 265, 263, 266, 267, 268, 269, 234, 272, 273, 237, 274, 275, 276, 288, 289, 281, 290, 291, 292, 293, 296, 297, 295, 298, 299, 300, 301, 320, 321, 305, 322, 323, 324, 325, 328, 329, 327, 330, 331, 332, 333, 317, 336, 337, 319, 384, 512, 513, 386, 514, 515, 516, 517, 520, 521, 519, 522, 523, 524, 525, 400, 528, 529, 402, 530, 531, 532, 544, 545, 537, 546, 547, 548, 549, 552, 553, 551, 554, 555, 556, 557, 576, 577, 561, 578, 579, 580, 581, 584, 585, 583, 586, 587, 588, 589, 573, 592, 593, 575, 640, 641, 596, 642, 643, 644, 645, 648, 649, 647, 650, 651, 652, 653, 619, 656, 657, 496, 658, 659, 660, 672, 673, 665, 674, 675, 676, 677, 680, 681, 679, 682, 683, 684, 685, 704, 705, 689, 706, 707, 708, 709, 712, 713, 711, 714, 715, 716, 717, 701, 720, 721, 768, 769, 723, 770, 771, 772, 773, 776, 777, 775, 778, 779, 780])
      (by decide) (by decide +kernel) (by decide)⟩

set_option maxRecDepth 7000 in
set_option maxHeartbeats 3000000 in
private def fiveSeed13 : SeedCoverage :=
  ⟨74,226,[1, 3, 5, 7, 15, 21, 35, 59, 105, 177],by decide,
    listBand_of_masks (masks := [144, 145, 116, 146, 147, 148, 160, 161, 153, 162, 163, 164, 165, 168, 169, 167, 170, 171, 172, 173, 192, 193, 177, 194, 195, 196, 197, 200, 201, 199, 202, 256, 257, 205, 258, 259, 260, 261, 264, 265, 263, 266, 267, 268, 269, 227, 272, 273, 232, 274, 275, 276, 288, 289, 281, 290, 291, 292, 293, 296, 297, 295, 298, 299, 300, 301, 320, 321, 305, 322, 323, 324, 325, 328, 329, 327, 330, 331, 332, 333, 317, 336, 337, 319, 338, 339, 340, 352, 353, 345, 384, 385, 356, 386, 387, 388, 389, 392, 393, 391, 394, 395, 396, 512, 513, 400, 514, 515, 516, 517, 520, 521, 519, 522, 523, 524, 525, 421, 528, 529, 423, 530, 531, 532, 544, 545, 537, 546, 547, 548, 549, 552, 553, 551, 554, 555, 556, 557, 576, 577, 561, 578, 579, 580, 581, 584, 585, 583, 586, 587, 588, 589, 573])
      (by decide) (by decide +kernel) (by decide)⟩

set_option maxHeartbeats 3000000 in
private def fiveSeed14 : SeedCoverage :=
  ⟨18,122,[1, 3, 5, 7, 15, 21, 35, 61],by decide,
    listBand_of_masks (masks := [18, 19, 20, 32, 33, 25, 34, 35, 36, 37, 40, 41, 39, 42, 43, 44, 45, 64, 65, 49, 66, 67, 68, 69, 72, 73, 71, 74, 75, 76, 77, 61, 80, 81, 63, 82, 83, 84, 96, 97, 89, 98, 99, 128, 129, 104, 130, 131, 132, 133, 136, 137, 135, 138, 139, 140, 141, 115, 144, 145, 120, 146, 147, 148, 160, 161, 153, 162, 163, 164, 165, 168, 169, 167, 170, 171, 172, 173, 192, 193, 177, 194, 195, 196, 197, 200, 201, 199, 202, 203, 204, 205, 189, 208, 209, 191, 210, 211, 212, 224, 225, 217, 226, 227, 228])
      (by decide) (by decide +kernel) (by decide)⟩

set_option maxHeartbeats 3000000 in
private def fiveSeed15 : SeedCoverage :=
  ⟨18,122,[1, 3, 5, 7, 15, 21, 35, 67],by decide,
    listBand_of_masks (masks := [18, 19, 20, 32, 33, 25, 34, 35, 36, 37, 40, 41, 39, 42, 43, 44, 45, 64, 65, 49, 66, 67, 68, 69, 72, 73, 71, 74, 75, 76, 77, 61, 80, 81, 63, 82, 83, 84, 96, 97, 89, 98, 99, 100, 101, 104, 105, 103, 106, 128, 129, 109, 130, 131, 132, 133, 136, 137, 135, 138, 139, 140, 141, 122, 144, 145, 125, 146, 147, 148, 160, 161, 153, 162, 163, 164, 165, 168, 169, 167, 170, 171, 172, 173, 192, 193, 177, 194, 195, 196, 197, 200, 201, 199, 202, 203, 204, 205, 189, 208, 209, 191, 210, 211, 212])
      (by decide) (by decide +kernel) (by decide)⟩

private def fiveSeed16 : SeedCoverage :=
  ⟨3,11,[1, 3, 5, 7],by decide,
    listBand_of_masks (masks := [2, 3, 4, 5, 8, 9, 7, 10, 11])
      (by decide) (by decide +kernel) (by decide)⟩

set_option maxHeartbeats 3000000 in
private def fiveSeed17 : SeedCoverage :=
  ⟨11,49,[1, 3, 5, 11, 13, 15, 33],by decide,
    listBand_of_masks (masks := [8, 9, 16, 17, 32, 33, 19, 34, 35, 36, 37, 23, 38, 39, 25, 40, 41, 48, 49, 43, 50, 51, 64, 65, 47, 66, 67, 68, 69, 57, 70, 71, 59, 72, 73, 80, 81, 96, 97])
      (by decide) (by decide +kernel) (by decide)⟩

set_option maxHeartbeats 3000000 in
private def fiveSeed18 : SeedCoverage :=
  ⟨14,64,[1, 3, 5, 11, 15, 17, 33],by decide,
    listBand_of_masks (masks := [10, 16, 17, 32, 33, 19, 34, 35, 36, 37, 23, 38, 39, 25, 40, 41, 27, 42, 48, 64, 65, 50, 66, 67, 68, 69, 54, 70, 71, 56, 72, 73, 58, 74, 80, 81, 96, 97, 83, 98, 99, 100, 101, 87, 102, 103, 89, 104, 105, 91, 106])
      (by decide) (by decide +kernel) (by decide)⟩

set_option maxHeartbeats 3000000 in
private def fiveSeed19 : SeedCoverage :=
  ⟨14,68,[1, 3, 5, 11, 15, 19, 33],by decide,
    listBand_of_masks (masks := [10, 16, 17, 13, 18, 32, 33, 21, 34, 35, 36, 37, 24, 38, 39, 26, 40, 41, 29, 64, 65, 49, 66, 67, 68, 69, 53, 70, 71, 55, 72, 73, 57, 74, 80, 81, 77, 82, 96, 97, 85, 98, 99, 100, 101, 88, 102, 103, 90, 104, 105, 93, 106, 112, 113])
      (by decide) (by decide +kernel) (by decide)⟩

private def fiveSeed20 : SeedCoverage :=
  ⟨8,40,[1, 3, 5, 9, 11, 15, 19],by decide,
    listBand_of_masks (masks := [6, 8, 9, 16, 17, 11, 18, 32, 33, 21, 34, 64, 65, 37, 66, 67, 68, 69, 48, 70, 72, 73, 80, 81, 75, 82, 96, 97, 85, 98, 99, 100, 101])
      (by decide) (by decide +kernel) (by decide)⟩

set_option maxHeartbeats 3000000 in
private def fiveSeed21 : SeedCoverage :=
  ⟨23,67,[1, 3, 5, 9, 11, 15, 23, 33],by decide,
    listBand_of_masks (masks := [64, 65, 41, 66, 67, 68, 69, 51, 70, 72, 128, 129, 81, 130, 131, 132, 133, 85, 134, 136, 137, 144, 145, 139, 146, 160, 161, 149, 162, 163, 164, 165, 117, 192, 193, 169, 194, 195, 196, 197, 179, 198, 200, 201, 208])
      (by decide) (by decide +kernel) (by decide)⟩

set_option maxHeartbeats 3000000 in
private def fiveSeed22 : SeedCoverage :=
  ⟨23,67,[1, 3, 5, 9, 11, 15, 29, 33],by decide,
    listBand_of_masks (masks := [38, 40, 41, 48, 49, 43, 64, 65, 52, 66, 128, 129, 69, 130, 131, 132, 133, 80, 134, 136, 137, 144, 145, 139, 146, 160, 161, 149, 162, 163, 164, 165, 112, 166, 168, 169, 176, 177, 171, 192, 193, 180, 194, 195, 196])
      (by decide) (by decide +kernel) (by decide)⟩

set_option maxHeartbeats 3000000 in
private def fiveSeed23 : SeedCoverage :=
  ⟨23,67,[1, 3, 5, 9, 11, 15, 31, 33],by decide,
    listBand_of_masks (masks := [38, 40, 41, 48, 49, 43, 50, 51, 64, 65, 128, 129, 67, 130, 131, 132, 133, 72, 134, 136, 137, 144, 145, 139, 146, 160, 161, 149, 162, 163, 164, 165, 104, 166, 168, 169, 176, 177, 171, 178, 179, 192, 193, 175, 194])
      (by decide) (by decide +kernel) (by decide)⟩

set_option maxHeartbeats 3000000 in
private def fiveSeed24 : SeedCoverage :=
  ⟨23,67,[1, 3, 5, 9, 11, 15, 33, 37],by decide,
    listBand_of_masks (masks := [38, 40, 41, 48, 49, 43, 50, 51, 52, 53, 64, 65, 56, 66, 128, 129, 69, 130, 131, 132, 133, 80, 134, 136, 137, 144, 145, 139, 146, 160, 161, 149, 162, 163, 164, 165, 112, 166, 168, 169, 176, 177, 171, 178, 179])
      (by decide) (by decide +kernel) (by decide)⟩

set_option maxHeartbeats 3000000 in
private def fiveSeed25 : SeedCoverage :=
  ⟨23,59,[1, 3, 5, 9, 11, 15, 27, 33],by decide,
    listBand_of_masks (masks := [38, 40, 41, 48, 64, 65, 50, 66, 67, 68, 128, 129, 70, 130, 131, 132, 133, 75, 134, 136, 137, 144, 145, 139, 146, 160, 161, 149, 162, 163, 164, 165, 107, 166, 168, 169, 176])
      (by decide) (by decide +kernel) (by decide)⟩

set_option maxHeartbeats 3000000 in
private def fiveSeed26 : SeedCoverage :=
  ⟨23,65,[1, 3, 5, 9, 11, 15, 33, 41],by decide,
    listBand_of_masks (masks := [38, 40, 41, 48, 49, 43, 50, 51, 52, 53, 64, 65, 56, 66, 67, 68, 69, 60, 128, 129, 73, 130, 131, 132, 133, 96, 134, 136, 137, 144, 145, 139, 146, 160, 161, 149, 162, 163, 164, 165, 115, 166, 168])
      (by decide) (by decide +kernel) (by decide)⟩

set_option maxHeartbeats 3000000 in
private def fiveSeed27 : SeedCoverage :=
  ⟨23,63,[1, 3, 5, 9, 11, 15, 27, 33],by decide,
    listBand_of_masks (masks := [38, 40, 41, 48, 64, 65, 50, 66, 67, 68, 128, 129, 70, 130, 131, 132, 133, 75, 134, 136, 137, 144, 145, 139, 146, 160, 161, 149, 162, 163, 164, 165, 107, 166, 168, 169, 176, 192, 193, 178, 194])
      (by decide) (by decide +kernel) (by decide)⟩

set_option maxHeartbeats 3000000 in
private def fiveSeed28 : SeedCoverage :=
  ⟨23,65,[1, 3, 5, 9, 11, 15, 25, 33],by decide,
    listBand_of_masks (masks := [38, 40, 64, 65, 49, 66, 67, 68, 69, 53, 128, 129, 73, 130, 131, 132, 133, 96, 134, 136, 137, 144, 145, 139, 146, 160, 161, 149, 162, 163, 164, 165, 115, 166, 168, 192, 193, 177, 194, 195, 196, 197, 181])
      (by decide) (by decide +kernel) (by decide)⟩

set_option maxHeartbeats 3000000 in
private def fiveSeed29 : SeedCoverage :=
  ⟨23,65,[1, 3, 5, 9, 11, 15, 27, 33],by decide,
    listBand_of_masks (masks := [38, 40, 41, 48, 64, 65, 50, 66, 67, 68, 128, 129, 70, 130, 131, 132, 133, 75, 134, 136, 137, 144, 145, 139, 146, 160, 161, 149, 162, 163, 164, 165, 107, 166, 168, 169, 176, 192, 193, 178, 194, 195, 196])
      (by decide) (by decide +kernel) (by decide)⟩

set_option maxHeartbeats 3000000 in
private def fiveSeed30 : SeedCoverage :=
  ⟨23,67,[1, 3, 5, 9, 11, 15, 25, 33],by decide,
    listBand_of_masks (masks := [38, 40, 64, 65, 49, 66, 67, 68, 69, 53, 128, 129, 73, 130, 131, 132, 133, 96, 134, 136, 137, 144, 145, 139, 146, 160, 161, 149, 162, 163, 164, 165, 115, 166, 168, 192, 193, 177, 194, 195, 196, 197, 181, 198, 200])
      (by decide) (by decide +kernel) (by decide)⟩

set_option maxHeartbeats 3000000 in
private def fiveSeed31 : SeedCoverage :=
  ⟨23,67,[1, 3, 5, 9, 11, 15, 27, 33],by decide,
    listBand_of_masks (masks := [38, 40, 41, 48, 64, 65, 50, 66, 67, 68, 128, 129, 70, 130, 131, 132, 133, 75, 134, 136, 137, 144, 145, 139, 146, 160, 161, 149, 162, 163, 164, 165, 107, 166, 168, 169, 176, 192, 193, 178, 194, 195, 196, 197, 182])
      (by decide) (by decide +kernel) (by decide)⟩

set_option maxHeartbeats 3000000 in
private def fiveSeed32 : SeedCoverage :=
  ⟨23,61,[1, 3, 5, 9, 11, 15, 25, 33],by decide,
    listBand_of_masks (masks := [38, 40, 64, 65, 49, 66, 67, 68, 69, 53, 128, 129, 73, 130, 131, 132, 133, 96, 134, 136, 137, 144, 145, 139, 146, 160, 161, 149, 162, 163, 164, 165, 115, 166, 168, 192, 193, 177, 194])
      (by decide) (by decide +kernel) (by decide)⟩

set_option maxHeartbeats 3000000 in
private def fiveSeed33 : SeedCoverage :=
  ⟨23,61,[1, 3, 5, 9, 11, 15, 27, 33],by decide,
    listBand_of_masks (masks := [38, 40, 41, 48, 64, 65, 50, 66, 67, 68, 128, 129, 70, 130, 131, 132, 133, 75, 134, 136, 137, 144, 145, 139, 146, 160, 161, 149, 162, 163, 164, 165, 107, 166, 168, 169, 176, 192, 193])
      (by decide) (by decide +kernel) (by decide)⟩

set_option maxHeartbeats 3000000 in
private def fiveSeed34 : SeedCoverage :=
  ⟨23,58,[1, 3, 5, 9, 11, 15, 27, 33],by decide,
    listBand_of_masks (masks := [38, 40, 41, 48, 64, 65, 50, 66, 67, 68, 128, 129, 70, 130, 131, 132, 133, 75, 134, 136, 137, 144, 145, 139, 146, 160, 161, 149, 162, 163, 164, 165, 107, 166, 168, 169])
      (by decide) (by decide +kernel) (by decide)⟩

private def fiveSeed35 : SeedCoverage :=
  ⟨23,52,[1, 3, 5, 9, 11, 15, 27, 33],by decide,
    listBand_of_masks (masks := [38, 40, 41, 48, 64, 65, 50, 66, 67, 68, 128, 129, 70, 130, 131, 132, 133, 75, 134, 136, 137, 144, 145, 139, 146, 160, 161, 149, 162, 163])
      (by decide) (by decide +kernel) (by decide)⟩

private def fiveSeed36 : SeedCoverage :=
  ⟨23,49,[1, 3, 5, 9, 11, 15, 27, 33],by decide,
    listBand_of_masks (masks := [38, 40, 41, 48, 64, 65, 50, 66, 67, 68, 128, 129, 70, 130, 131, 132, 133, 75, 134, 136, 137, 144, 145, 139, 146, 160, 161])
      (by decide) (by decide +kernel) (by decide)⟩

set_option maxHeartbeats 3000000 in
private def fiveSeed37 : SeedCoverage :=
  ⟨23,77,[1, 3, 5, 9, 11, 15, 33, 45],by decide,
    listBand_of_masks (masks := [38, 40, 41, 48, 49, 43, 50, 51, 52, 53, 64, 65, 56, 66, 67, 68, 69, 60, 70, 72, 73, 80, 128, 129, 82, 130, 131, 132, 133, 99, 134, 136, 137, 144, 145, 139, 146, 160, 161, 149, 162, 163, 164, 165, 118, 166, 168, 169, 176, 177, 171, 178, 179, 180, 181])
      (by decide) (by decide +kernel) (by decide)⟩

set_option maxHeartbeats 3000000 in
private def fiveSeed38 : SeedCoverage :=
  ⟨28,92,[1, 3, 5, 13, 15, 17, 39, 51],by decide,
    listBand_of_masks (masks := [24, 25, 40, 41, 48, 49, 43, 50, 51, 52, 53, 64, 65, 55, 66, 67, 68, 69, 57, 70, 71, 59, 60, 128, 129, 73, 130, 131, 132, 133, 83, 134, 135, 100, 101, 87, 136, 137, 144, 145, 160, 161, 147, 162, 163, 164, 165, 151, 166, 167, 111, 152, 153, 168, 169, 176, 177, 171, 178, 179, 180, 181, 192, 193, 183])
      (by decide) (by decide +kernel) (by decide)⟩

private def fiveSeed39 : SeedCoverage :=
  ⟨12,33,[1, 3, 5, 9, 13, 15],by decide,
    listBand_of_masks (masks := [10, 16, 17, 32, 33, 19, 34, 35, 36, 37, 24, 38, 40, 41, 27, 42, 48, 49, 45, 50, 51, 52])
      (by decide) (by decide +kernel) (by decide)⟩

private def fiveSeed40 : SeedCoverage :=
  ⟨50,74,[1, 3, 5, 13, 15, 19, 39, 57, 65],by decide,
    listBand_of_masks (masks := [58, 59, 72, 73, 80, 81, 75, 128, 129, 97, 130, 131, 132, 133, 101, 256, 257, 103, 258, 259, 260, 261, 144, 262, 263])
      (by decide) (by decide +kernel) (by decide)⟩

private def fiveSeed41 : SeedCoverage :=
  ⟨12,31,[1, 3, 5, 9, 13, 15],by decide,
    listBand_of_masks (masks := [10, 16, 17, 32, 33, 19, 34, 35, 36, 37, 24, 38, 40, 41, 27, 42, 48, 49, 45, 50])
      (by decide) (by decide +kernel) (by decide)⟩

private def fiveSeed42 : SeedCoverage :=
  ⟨12,34,[1, 3, 5, 9, 13, 15],by decide,
    listBand_of_masks (masks := [10, 16, 17, 32, 33, 19, 34, 35, 36, 37, 24, 38, 40, 41, 27, 42, 48, 49, 45, 50, 51, 52, 53])
      (by decide) (by decide +kernel) (by decide)⟩

private def fiveSeed43 : SeedCoverage :=
  ⟨12,19,[1, 3, 5, 9, 13],by decide,
    listBand_of_masks (masks := [10, 16, 17, 13, 18, 19, 20, 21])
      (by decide) (by decide +kernel) (by decide)⟩

private def fiveSeed44 : SeedCoverage :=
  ⟨12,40,[1, 3, 5, 9, 13, 15, 25],by decide,
    listBand_of_masks (masks := [10, 16, 17, 32, 33, 19, 34, 35, 36, 37, 24, 38, 40, 64, 65, 42, 66, 67, 68, 69, 51, 70, 72, 73, 54, 74, 80, 81, 96])
      (by decide) (by decide +kernel) (by decide)⟩

private def fiveSeed45 : SeedCoverage :=
  ⟨12,40,[1, 3, 5, 9, 13, 15, 27],by decide,
    listBand_of_masks (masks := [10, 16, 17, 32, 33, 19, 34, 35, 36, 37, 24, 38, 40, 41, 27, 64, 65, 49, 66, 67, 68, 69, 53, 70, 72, 73, 57, 74, 80])
      (by decide) (by decide +kernel) (by decide)⟩

private def fiveSeed46 : SeedCoverage :=
  ⟨12,17,[1, 3, 5, 9, 13],by decide,
    listBand_of_masks (masks := [10, 16, 17, 13, 18, 19])
      (by decide) (by decide +kernel) (by decide)⟩

private def fiveSeed47 : SeedCoverage :=
  ⟨12,42,[1, 3, 5, 9, 13, 15, 25],by decide,
    listBand_of_masks (masks := [10, 16, 17, 32, 33, 19, 34, 35, 36, 37, 24, 38, 40, 64, 65, 42, 66, 67, 68, 69, 51, 70, 72, 73, 54, 74, 80, 81, 96, 97, 83])
      (by decide) (by decide +kernel) (by decide)⟩

private def fiveSeed48 : SeedCoverage :=
  ⟨12,42,[1, 3, 5, 9, 13, 15, 27],by decide,
    listBand_of_masks (masks := [10, 16, 17, 32, 33, 19, 34, 35, 36, 37, 24, 38, 40, 41, 27, 64, 65, 49, 66, 67, 68, 69, 53, 70, 72, 73, 57, 74, 80, 81, 96])
      (by decide) (by decide +kernel) (by decide)⟩

set_option maxHeartbeats 3000000 in
private def fiveSeed49 : SeedCoverage :=
  ⟨12,48,[1, 3, 5, 9, 13, 15, 25],by decide,
    listBand_of_masks (masks := [10, 16, 17, 32, 33, 19, 34, 35, 36, 37, 24, 38, 40, 64, 65, 42, 66, 67, 68, 69, 51, 70, 72, 73, 54, 74, 80, 81, 96, 97, 83, 98, 99, 100, 101, 88, 102])
      (by decide) (by decide +kernel) (by decide)⟩

set_option maxHeartbeats 3000000 in
private def fiveSeed50 : SeedCoverage :=
  ⟨12,48,[1, 3, 5, 9, 13, 15, 27],by decide,
    listBand_of_masks (masks := [10, 16, 17, 32, 33, 19, 34, 35, 36, 37, 24, 38, 40, 41, 27, 64, 65, 49, 66, 67, 68, 69, 53, 70, 72, 73, 57, 74, 80, 81, 96, 97, 83, 98, 99, 100, 101])
      (by decide) (by decide +kernel) (by decide)⟩

set_option maxHeartbeats 3000000 in
private def fiveSeed51 : SeedCoverage :=
  ⟨12,50,[1, 3, 5, 9, 13, 15, 25],by decide,
    listBand_of_masks (masks := [10, 16, 17, 32, 33, 19, 34, 35, 36, 37, 24, 38, 40, 64, 65, 42, 66, 67, 68, 69, 51, 70, 72, 73, 54, 74, 80, 81, 96, 97, 83, 98, 99, 100, 101, 88, 102, 104, 105])
      (by decide) (by decide +kernel) (by decide)⟩

set_option maxHeartbeats 3000000 in
private def fiveSeed52 : SeedCoverage :=
  ⟨12,50,[1, 3, 5, 9, 13, 15, 27],by decide,
    listBand_of_masks (masks := [10, 16, 17, 32, 33, 19, 34, 35, 36, 37, 24, 38, 40, 41, 27, 64, 65, 49, 66, 67, 68, 69, 53, 70, 72, 73, 57, 74, 80, 81, 96, 97, 83, 98, 99, 100, 101, 88, 102])
      (by decide) (by decide +kernel) (by decide)⟩

set_option maxHeartbeats 3000000 in
private def fiveSeed53 : SeedCoverage :=
  ⟨36,82,[1, 3, 5, 9, 13, 15, 39, 45],by decide,
    listBand_of_masks (masks := [54, 56, 57, 64, 65, 59, 66, 67, 68, 128, 129, 70, 130, 131, 132, 133, 80, 134, 136, 137, 83, 138, 144, 145, 160, 161, 147, 162, 163, 164, 165, 152, 166, 168, 169, 155, 170, 176, 177, 173, 178, 179, 180, 181, 123, 182, 184])
      (by decide) (by decide +kernel) (by decide)⟩

set_option maxHeartbeats 3000000 in
private def fiveSeed54 : SeedCoverage :=
  ⟨36,88,[1, 3, 5, 9, 13, 15, 39, 45],by decide,
    listBand_of_masks (masks := [54, 56, 57, 64, 65, 59, 66, 67, 68, 128, 129, 70, 130, 131, 132, 133, 80, 134, 136, 137, 83, 138, 144, 145, 160, 161, 147, 162, 163, 164, 165, 152, 166, 168, 169, 155, 170, 176, 177, 173, 178, 179, 180, 181, 123, 182, 184, 185, 192, 193, 187, 194, 195])
      (by decide) (by decide +kernel) (by decide)⟩

set_option maxHeartbeats 3000000 in
private def fiveSeed55 : SeedCoverage :=
  ⟨36,94,[1, 3, 5, 9, 13, 15, 39, 45],by decide,
    listBand_of_masks (masks := [54, 56, 57, 64, 65, 59, 66, 67, 68, 128, 129, 70, 130, 131, 132, 133, 80, 134, 136, 137, 83, 138, 144, 145, 160, 161, 147, 162, 163, 164, 165, 152, 166, 168, 169, 155, 170, 176, 177, 173, 178, 179, 180, 181, 123, 182, 184, 185, 192, 193, 187, 194, 195, 196, 197, 191, 198, 200, 201])
      (by decide) (by decide +kernel) (by decide)⟩

set_option maxHeartbeats 3000000 in
private def fiveSeed56 : SeedCoverage :=
  ⟨36,100,[1, 3, 5, 9, 13, 15, 39, 45, 61],by decide,
    listBand_of_masks (masks := [54, 56, 57, 64, 65, 59, 66, 67, 68, 128, 129, 70, 130, 131, 132, 133, 80, 134, 136, 137, 83, 138, 144, 145, 160, 256, 257, 162, 258, 259, 260, 261, 166, 262, 264, 265, 170, 266, 272, 273, 288, 289, 275, 290, 291, 292, 293, 280, 294, 296, 297, 283, 298, 304, 305, 301, 306, 307, 308, 309, 202, 310, 312, 313, 320])
      (by decide) (by decide +kernel) (by decide)⟩

set_option maxHeartbeats 3000000 in
private def fiveSeed57 : SeedCoverage :=
  ⟨36,102,[1, 3, 5, 9, 13, 15, 39, 45, 65],by decide,
    listBand_of_masks (masks := [54, 56, 57, 64, 65, 59, 66, 67, 68, 128, 129, 70, 130, 131, 132, 133, 80, 134, 136, 137, 83, 138, 144, 145, 160, 161, 147, 162, 163, 256, 257, 152, 258, 259, 260, 261, 170, 262, 264, 265, 178, 266, 272, 273, 288, 289, 275, 290, 291, 292, 293, 280, 294, 296, 297, 283, 298, 304, 305, 301, 306, 307, 308, 309, 225, 310, 312])
      (by decide) (by decide +kernel) (by decide)⟩

set_option maxHeartbeats 3000000 in
private def fiveSeed58 : SeedCoverage :=
  ⟨12,49,[1, 3, 5, 9, 13, 15, 27],by decide,
    listBand_of_masks (masks := [10, 16, 17, 32, 33, 19, 34, 35, 36, 37, 24, 38, 40, 41, 27, 64, 65, 49, 66, 67, 68, 69, 53, 70, 72, 73, 57, 74, 80, 81, 96, 97, 83, 98, 99, 100, 101, 88])
      (by decide) (by decide +kernel) (by decide)⟩

set_option maxHeartbeats 3000000 in
private def fiveSeed59 : SeedCoverage :=
  ⟨36,106,[1, 3, 5, 9, 13, 15, 39, 45, 65],by decide,
    listBand_of_masks (masks := [54, 56, 57, 64, 65, 59, 66, 67, 68, 128, 129, 70, 130, 131, 132, 133, 80, 134, 136, 137, 83, 138, 144, 145, 160, 161, 147, 162, 163, 256, 257, 152, 258, 259, 260, 261, 170, 262, 264, 265, 178, 266, 272, 273, 288, 289, 275, 290, 291, 292, 293, 280, 294, 296, 297, 283, 298, 304, 305, 301, 306, 307, 308, 309, 225, 310, 312, 313, 320, 321, 315])
      (by decide) (by decide +kernel) (by decide)⟩

private def fiveSeed60 : SeedCoverage :=
  ⟨12,46,[1, 3, 5, 9, 13, 15, 27],by decide,
    listBand_of_masks (masks := [10, 16, 17, 32, 33, 19, 34, 35, 36, 37, 24, 38, 40, 41, 27, 64, 65, 49, 66, 67, 68, 69, 53, 70, 72, 73, 57, 74, 80, 81, 96, 97, 83, 98, 99])
      (by decide) (by decide +kernel) (by decide)⟩

set_option maxHeartbeats 3000000 in
private def fiveSeed61 : SeedCoverage :=
  ⟨36,108,[1, 3, 5, 9, 13, 15, 39, 45, 65],by decide,
    listBand_of_masks (masks := [54, 56, 57, 64, 65, 59, 66, 67, 68, 128, 129, 70, 130, 131, 132, 133, 80, 134, 136, 137, 83, 138, 144, 145, 160, 161, 147, 162, 163, 256, 257, 152, 258, 259, 260, 261, 170, 262, 264, 265, 178, 266, 272, 273, 288, 289, 275, 290, 291, 292, 293, 280, 294, 296, 297, 283, 298, 304, 305, 301, 306, 307, 308, 309, 225, 310, 312, 313, 320, 321, 315, 322, 323])
      (by decide) (by decide +kernel) (by decide)⟩

private def fiveSeed62 : SeedCoverage :=
  ⟨12,44,[1, 3, 5, 9, 13, 15, 27],by decide,
    listBand_of_masks (masks := [10, 16, 17, 32, 33, 19, 34, 35, 36, 37, 24, 38, 40, 41, 27, 64, 65, 49, 66, 67, 68, 69, 53, 70, 72, 73, 57, 74, 80, 81, 96, 97, 83])
      (by decide) (by decide +kernel) (by decide)⟩

set_option maxHeartbeats 3000000 in
private def fiveSeed63 : SeedCoverage :=
  ⟨36,114,[1, 3, 5, 9, 13, 15, 39, 45, 65],by decide,
    listBand_of_masks (masks := [54, 56, 57, 64, 65, 59, 66, 67, 68, 128, 129, 70, 130, 131, 132, 133, 80, 134, 136, 137, 83, 138, 144, 145, 160, 161, 147, 162, 163, 256, 257, 152, 258, 259, 260, 261, 170, 262, 264, 265, 178, 266, 272, 273, 288, 289, 275, 290, 291, 292, 293, 280, 294, 296, 297, 283, 298, 304, 305, 301, 306, 307, 308, 309, 225, 310, 312, 313, 320, 321, 315, 322, 323, 324, 384, 385, 326, 386, 387])
      (by decide) (by decide +kernel) (by decide)⟩

set_option maxHeartbeats 3000000 in
private def fiveSeed64 : SeedCoverage :=
  ⟨36,118,[1, 3, 5, 9, 13, 15, 39, 45, 65],by decide,
    listBand_of_masks (masks := [54, 56, 57, 64, 65, 59, 66, 67, 68, 128, 129, 70, 130, 131, 132, 133, 80, 134, 136, 137, 83, 138, 144, 145, 160, 161, 147, 162, 163, 256, 257, 152, 258, 259, 260, 261, 170, 262, 264, 265, 178, 266, 272, 273, 288, 289, 275, 290, 291, 292, 293, 280, 294, 296, 297, 283, 298, 304, 305, 301, 306, 307, 308, 309, 225, 310, 312, 313, 320, 321, 315, 322, 323, 324, 384, 385, 326, 386, 387, 388, 389, 336, 390])
      (by decide) (by decide +kernel) (by decide)⟩

set_option maxHeartbeats 3000000 in
private def fiveSeed65 : SeedCoverage :=
  ⟨36,124,[1, 3, 5, 9, 13, 15, 39, 45, 65],by decide,
    listBand_of_masks (masks := [54, 56, 57, 64, 65, 59, 66, 67, 68, 128, 129, 70, 130, 131, 132, 133, 80, 134, 136, 137, 83, 138, 144, 145, 160, 161, 147, 162, 163, 256, 257, 152, 258, 259, 260, 261, 170, 262, 264, 265, 178, 266, 272, 273, 288, 289, 275, 290, 291, 292, 293, 280, 294, 296, 297, 283, 298, 304, 305, 301, 306, 307, 308, 309, 225, 310, 312, 313, 320, 321, 315, 322, 323, 324, 384, 385, 326, 386, 387, 388, 389, 336, 390, 392, 393, 339, 394, 400, 401])
      (by decide) (by decide +kernel) (by decide)⟩

private def fiveSeed66 : SeedCoverage :=
  ⟨12,38,[1, 3, 5, 9, 13, 15, 25],by decide,
    listBand_of_masks (masks := [10, 16, 17, 32, 33, 19, 34, 35, 36, 37, 24, 38, 40, 64, 65, 42, 66, 67, 68, 69, 51, 70, 72, 73, 54, 74, 80])
      (by decide) (by decide +kernel) (by decide)⟩

private def fiveSeed67 : SeedCoverage :=
  ⟨12,34,[1, 3, 5, 9, 15, 17],by decide,
    listBand_of_masks (masks := [10, 11, 12, 16, 17, 32, 33, 19, 34, 35, 36, 37, 24, 38, 40, 41, 27, 42, 43, 44, 48, 49, 46])
      (by decide) (by decide +kernel) (by decide)⟩

private def fiveSeed68 : SeedCoverage :=
  ⟨12,30,[1, 3, 5, 9, 15, 17],by decide,
    listBand_of_masks (masks := [10, 11, 12, 16, 17, 32, 33, 19, 34, 35, 36, 37, 24, 38, 40, 41, 27, 42, 43])
      (by decide) (by decide +kernel) (by decide)⟩

set_option maxHeartbeats 3000000 in
private def fiveSeed69 : SeedCoverage :=
  ⟨12,56,[1, 3, 5, 9, 15, 17, 29],by decide,
    listBand_of_masks (masks := [10, 11, 12, 16, 17, 32, 33, 19, 34, 35, 36, 37, 24, 38, 40, 41, 27, 64, 65, 44, 66, 67, 68, 69, 51, 70, 72, 73, 54, 74, 75, 76, 80, 81, 96, 97, 83, 98, 99, 100, 101, 88, 102, 104, 105])
      (by decide) (by decide +kernel) (by decide)⟩

private def fiveSeed70 : SeedCoverage :=
  ⟨12,38,[1, 3, 5, 9, 15, 17],by decide,
    listBand_of_masks (masks := [10, 11, 12, 16, 17, 32, 33, 19, 34, 35, 36, 37, 24, 38, 40, 41, 27, 42, 43, 44, 48, 49, 46, 50, 51, 52, 53])
      (by decide) (by decide +kernel) (by decide)⟩

set_option maxHeartbeats 3000000 in
private def fiveSeed71 : SeedCoverage :=
  ⟨12,56,[1, 3, 5, 9, 15, 17, 31],by decide,
    listBand_of_masks (masks := [10, 11, 12, 16, 17, 32, 33, 19, 34, 35, 36, 37, 24, 38, 40, 41, 27, 42, 43, 64, 65, 49, 66, 67, 68, 69, 53, 70, 72, 73, 57, 74, 75, 76, 80, 81, 96, 97, 83, 98, 99, 100, 101, 88, 102])
      (by decide) (by decide +kernel) (by decide)⟩

set_option maxHeartbeats 3000000 in
private def fiveSeed72 : SeedCoverage :=
  ⟨40,90,[1, 3, 5, 9, 15, 17, 37, 45],by decide,
    listBand_of_masks (masks := [66, 67, 68, 69, 58, 128, 129, 73, 130, 131, 132, 133, 80, 134, 136, 137, 83, 138, 139, 140, 144, 145, 160, 161, 147, 162, 163, 164, 165, 152, 166, 168, 169, 155, 170, 171, 172, 176, 177, 174, 178, 179, 192, 193, 125, 194, 195, 196, 197, 186, 198])
      (by decide) (by decide +kernel) (by decide)⟩

private def fiveSeed73 : SeedCoverage :=
  ⟨12,36,[1, 3, 5, 9, 15, 17],by decide,
    listBand_of_masks (masks := [10, 11, 12, 16, 17, 32, 33, 19, 34, 35, 36, 37, 24, 38, 40, 41, 27, 42, 43, 44, 48, 49, 46, 50, 51])
      (by decide) (by decide +kernel) (by decide)⟩

set_option maxHeartbeats 3000000 in
private def fiveSeed74 : SeedCoverage :=
  ⟨44,128,[1, 3, 5, 9, 15, 17, 41, 45, 51],by decide,
    listBand_of_masks (masks := [66, 128, 129, 69, 130, 131, 132, 256, 257, 134, 258, 259, 260, 261, 139, 262, 264, 265, 160, 266, 267, 268, 272, 273, 288, 289, 275, 290, 291, 292, 293, 280, 294, 296, 297, 283, 298, 299, 300, 304, 305, 302, 306, 307, 308, 309, 195, 310, 320, 321, 198, 322, 384, 385, 325, 386, 387, 388, 389, 224, 390, 392, 393, 336, 394, 395, 396, 400, 401, 416, 417, 403, 418, 419, 420, 421, 408, 422, 424, 425, 411, 426, 427, 428, 432])
      (by decide) (by decide +kernel) (by decide)⟩

private def fiveSeed75 : SeedCoverage :=
  ⟨12,26,[1, 3, 5, 9, 15, 17],by decide,
    listBand_of_masks (masks := [10, 11, 12, 16, 17, 32, 33, 19, 34, 35, 36, 37, 24, 38, 40])
      (by decide) (by decide +kernel) (by decide)⟩

set_option maxHeartbeats 3000000 in
private def fiveSeed76 : SeedCoverage :=
  ⟨40,90,[1, 3, 5, 9, 15, 17, 43, 45],by decide,
    listBand_of_masks (masks := [54, 56, 57, 64, 65, 128, 129, 67, 130, 131, 132, 133, 72, 134, 136, 137, 75, 138, 139, 140, 144, 145, 160, 161, 147, 162, 163, 164, 165, 152, 166, 168, 169, 155, 170, 171, 172, 176, 177, 174, 178, 179, 180, 181, 120, 182, 184, 185, 192, 193, 187])
      (by decide) (by decide +kernel) (by decide)⟩

private def fiveSeed77 : SeedCoverage :=
  ⟨12,24,[1, 3, 5, 9, 15, 17],by decide,
    listBand_of_masks (masks := [10, 11, 12, 16, 17, 32, 33, 19, 34, 35, 36, 37, 24])
      (by decide) (by decide +kernel) (by decide)⟩

set_option maxHeartbeats 3000000 in
private def fiveSeed78 : SeedCoverage :=
  ⟨44,94,[1, 3, 5, 9, 15, 17, 45, 47],by decide,
    listBand_of_masks (masks := [58, 64, 65, 128, 129, 67, 130, 131, 132, 133, 72, 134, 136, 137, 75, 138, 139, 140, 144, 145, 160, 161, 147, 162, 163, 164, 165, 152, 166, 168, 169, 155, 170, 171, 172, 176, 177, 174, 178, 179, 180, 181, 120, 182, 184, 185, 123, 186, 192, 193, 189])
      (by decide) (by decide +kernel) (by decide)⟩

set_option maxHeartbeats 3000000 in
private def fiveSeed79 : SeedCoverage :=
  ⟨12,56,[1, 3, 5, 9, 15, 19, 23],by decide,
    listBand_of_masks (masks := [10, 11, 12, 16, 17, 14, 18, 32, 33, 21, 34, 64, 65, 37, 66, 67, 68, 69, 29, 70, 72, 73, 48, 74, 75, 76, 80, 81, 78, 82, 96, 97, 85, 98, 99, 100, 101, 61, 102, 104, 105, 93, 106, 107, 108])
      (by decide) (by decide +kernel) (by decide)⟩

private def fiveSeed80 : SeedCoverage :=
  ⟨12,38,[1, 3, 5, 9, 15, 19, 23],by decide,
    listBand_of_masks (masks := [10, 11, 12, 16, 17, 14, 18, 32, 33, 21, 34, 64, 65, 37, 66, 67, 68, 69, 29, 70, 72, 73, 48, 74, 75, 76, 80])
      (by decide) (by decide +kernel) (by decide)⟩

set_option maxHeartbeats 3000000 in
private def fiveSeed81 : SeedCoverage :=
  ⟨27,83,[1, 3, 5, 9, 15, 19, 29, 45],by decide,
    listBand_of_masks (masks := [38, 40, 64, 65, 42, 66, 67, 68, 69, 46, 70, 72, 73, 53, 74, 75, 76, 80, 128, 129, 82, 130, 131, 132, 133, 99, 134, 136, 137, 102, 138, 139, 140, 144, 145, 142, 146, 160, 161, 149, 162, 163, 164, 165, 118, 166, 168, 192, 193, 170, 194, 195, 196, 197, 174, 198, 200])
      (by decide) (by decide +kernel) (by decide)⟩

set_option maxHeartbeats 3000000 in
private def fiveSeed82 : SeedCoverage :=
  ⟨27,71,[1, 3, 5, 9, 15, 19, 27, 29],by decide,
    listBand_of_masks (masks := [64, 65, 128, 129, 67, 130, 131, 132, 133, 72, 134, 136, 137, 75, 138, 139, 140, 144, 145, 142, 146, 160, 161, 149, 162, 163, 164, 165, 104, 192, 193, 169, 194, 195, 196, 197, 176, 198, 200, 201, 179, 202, 203, 204, 208])
      (by decide) (by decide +kernel) (by decide)⟩

set_option maxHeartbeats 3000000 in
private def fiveSeed83 : SeedCoverage :=
  ⟨27,83,[1, 3, 5, 9, 15, 19, 31, 45],by decide,
    listBand_of_masks (masks := [38, 40, 41, 29, 64, 65, 44, 66, 67, 68, 69, 51, 70, 72, 73, 54, 74, 75, 128, 129, 81, 130, 131, 132, 133, 85, 134, 136, 137, 101, 138, 139, 140, 144, 145, 142, 146, 160, 161, 149, 162, 163, 164, 165, 117, 166, 168, 169, 157, 192, 193, 172, 194, 195, 196, 197, 179])
      (by decide) (by decide +kernel) (by decide)⟩

set_option maxHeartbeats 3000000 in
private def fiveSeed84 : SeedCoverage :=
  ⟨27,71,[1, 3, 5, 9, 15, 19, 27, 31],by decide,
    listBand_of_masks (masks := [64, 65, 41, 66, 128, 129, 69, 130, 131, 132, 133, 51, 134, 136, 137, 80, 138, 139, 140, 144, 145, 142, 146, 160, 161, 149, 162, 163, 164, 165, 93, 192, 193, 169, 194, 195, 196, 197, 176, 198, 200, 201, 179, 202, 203])
      (by decide) (by decide +kernel) (by decide)⟩

private def fiveSeed85 : SeedCoverage :=
  ⟨12,38,[1, 3, 5, 9, 15, 19, 25],by decide,
    listBand_of_masks (masks := [10, 11, 12, 16, 17, 14, 18, 32, 33, 21, 34, 35, 36, 64, 65, 38, 66, 67, 68, 69, 43, 70, 72, 73, 46, 74, 75])
      (by decide) (by decide +kernel) (by decide)⟩

set_option maxHeartbeats 3000000 in
private def fiveSeed86 : SeedCoverage :=
  ⟨27,83,[1, 3, 5, 9, 15, 19, 37, 45],by decide,
    listBand_of_masks (masks := [38, 40, 41, 29, 42, 43, 44, 48, 49, 46, 64, 65, 52, 66, 67, 68, 69, 57, 128, 129, 73, 130, 131, 132, 133, 80, 134, 136, 137, 96, 138, 139, 140, 144, 145, 142, 146, 160, 161, 149, 162, 163, 164, 165, 112, 166, 168, 169, 157, 170, 171, 172, 176, 177, 174, 192, 193])
      (by decide) (by decide +kernel) (by decide)⟩

set_option maxHeartbeats 3000000 in
private def fiveSeed87 : SeedCoverage :=
  ⟨27,71,[1, 3, 5, 9, 15, 19, 27, 37],by decide,
    listBand_of_masks (masks := [64, 65, 41, 66, 67, 68, 69, 48, 70, 72, 128, 129, 74, 130, 131, 132, 133, 78, 134, 136, 137, 85, 138, 139, 140, 144, 145, 142, 146, 160, 161, 149, 162, 163, 164, 165, 110, 192, 193, 169, 194, 195, 196, 197, 176])
      (by decide) (by decide +kernel) (by decide)⟩

set_option maxHeartbeats 3000000 in
private def fiveSeed88 : SeedCoverage :=
  ⟨27,83,[1, 3, 5, 9, 15, 19, 41, 45],by decide,
    listBand_of_masks (masks := [38, 40, 41, 29, 42, 43, 44, 48, 49, 46, 50, 51, 52, 53, 64, 65, 56, 66, 128, 129, 69, 130, 131, 132, 133, 63, 134, 136, 137, 80, 138, 139, 140, 144, 145, 142, 146, 160, 161, 149, 162, 163, 164, 165, 93, 166, 168, 169, 157, 170, 171, 172, 176, 177, 174, 178, 179])
      (by decide) (by decide +kernel) (by decide)⟩

set_option maxHeartbeats 3000000 in
private def fiveSeed89 : SeedCoverage :=
  ⟨57,153,[1, 3, 5, 9, 15, 19, 45, 57, 95],by decide,
    listBand_of_masks (masks := [128, 129, 76, 130, 131, 132, 133, 96, 134, 136, 137, 99, 138, 139, 140, 144, 145, 142, 146, 160, 161, 149, 162, 163, 164, 165, 115, 166, 168, 169, 157, 170, 171, 172, 176, 177, 174, 178, 256, 257, 181, 258, 259, 260, 261, 192, 262, 264, 265, 195, 266, 267, 268, 272, 273, 270, 274, 288, 289, 277, 290, 291, 292, 293, 224, 294, 296, 297, 285, 298, 299, 300, 304, 305, 302, 306, 307, 308, 309, 240, 310, 312, 313, 320, 321, 315, 322, 323, 324, 325, 319, 326, 328, 329, 253, 384, 385])
      (by decide) (by decide +kernel) (by decide)⟩

set_option maxHeartbeats 3000000 in
private def fiveSeed90 : SeedCoverage :=
  ⟨57,157,[1, 3, 5, 9, 15, 19, 45, 57, 95],by decide,
    listBand_of_masks (masks := [128, 129, 76, 130, 131, 132, 133, 96, 134, 136, 137, 99, 138, 139, 140, 144, 145, 142, 146, 160, 161, 149, 162, 163, 164, 165, 115, 166, 168, 169, 157, 170, 171, 172, 176, 177, 174, 178, 256, 257, 181, 258, 259, 260, 261, 192, 262, 264, 265, 195, 266, 267, 268, 272, 273, 270, 274, 288, 289, 277, 290, 291, 292, 293, 224, 294, 296, 297, 285, 298, 299, 300, 304, 305, 302, 306, 307, 308, 309, 240, 310, 312, 313, 320, 321, 315, 322, 323, 324, 325, 319, 326, 328, 329, 253, 384, 385, 332, 386, 387, 388])
      (by decide) (by decide +kernel) (by decide)⟩

set_option maxHeartbeats 3000000 in
private def fiveSeed91 : SeedCoverage :=
  ⟨57,159,[1, 3, 5, 9, 15, 19, 45, 57, 95],by decide,
    listBand_of_masks (masks := [128, 129, 76, 130, 131, 132, 133, 96, 134, 136, 137, 99, 138, 139, 140, 144, 145, 142, 146, 160, 161, 149, 162, 163, 164, 165, 115, 166, 168, 169, 157, 170, 171, 172, 176, 177, 174, 178, 256, 257, 181, 258, 259, 260, 261, 192, 262, 264, 265, 195, 266, 267, 268, 272, 273, 270, 274, 288, 289, 277, 290, 291, 292, 293, 224, 294, 296, 297, 285, 298, 299, 300, 304, 305, 302, 306, 307, 308, 309, 240, 310, 312, 313, 320, 321, 315, 322, 323, 324, 325, 319, 326, 328, 329, 253, 384, 385, 332, 386, 387, 388, 389, 352])
      (by decide) (by decide +kernel) (by decide)⟩

set_option maxHeartbeats 3000000 in
private def fiveSeed92 : SeedCoverage :=
  ⟨57,163,[1, 3, 5, 9, 15, 19, 45, 57, 95],by decide,
    listBand_of_masks (masks := [128, 129, 76, 130, 131, 132, 133, 96, 134, 136, 137, 99, 138, 139, 140, 144, 145, 142, 146, 160, 161, 149, 162, 163, 164, 165, 115, 166, 168, 169, 157, 170, 171, 172, 176, 177, 174, 178, 256, 257, 181, 258, 259, 260, 261, 192, 262, 264, 265, 195, 266, 267, 268, 272, 273, 270, 274, 288, 289, 277, 290, 291, 292, 293, 224, 294, 296, 297, 285, 298, 299, 300, 304, 305, 302, 306, 307, 308, 309, 240, 310, 312, 313, 320, 321, 315, 322, 323, 324, 325, 319, 326, 328, 329, 253, 384, 385, 332, 386, 387, 388, 389, 352, 390, 392, 393, 355])
      (by decide) (by decide +kernel) (by decide)⟩

set_option maxHeartbeats 3000000 in
private def fiveSeed93 : SeedCoverage :=
  ⟨57,165,[1, 3, 5, 9, 15, 19, 45, 57, 95],by decide,
    listBand_of_masks (masks := [128, 129, 76, 130, 131, 132, 133, 96, 134, 136, 137, 99, 138, 139, 140, 144, 145, 142, 146, 160, 161, 149, 162, 163, 164, 165, 115, 166, 168, 169, 157, 170, 171, 172, 176, 177, 174, 178, 256, 257, 181, 258, 259, 260, 261, 192, 262, 264, 265, 195, 266, 267, 268, 272, 273, 270, 274, 288, 289, 277, 290, 291, 292, 293, 224, 294, 296, 297, 285, 298, 299, 300, 304, 305, 302, 306, 307, 308, 309, 240, 310, 312, 313, 320, 321, 315, 322, 323, 324, 325, 319, 326, 328, 329, 253, 384, 385, 332, 386, 387, 388, 389, 352, 390, 392, 393, 355, 394, 395])
      (by decide) (by decide +kernel) (by decide)⟩

set_option maxHeartbeats 3000000 in
private def fiveSeed94 : SeedCoverage :=
  ⟨57,169,[1, 3, 5, 9, 15, 19, 45, 57, 95],by decide,
    listBand_of_masks (masks := [128, 129, 76, 130, 131, 132, 133, 96, 134, 136, 137, 99, 138, 139, 140, 144, 145, 142, 146, 160, 161, 149, 162, 163, 164, 165, 115, 166, 168, 169, 157, 170, 171, 172, 176, 177, 174, 178, 256, 257, 181, 258, 259, 260, 261, 192, 262, 264, 265, 195, 266, 267, 268, 272, 273, 270, 274, 288, 289, 277, 290, 291, 292, 293, 224, 294, 296, 297, 285, 298, 299, 300, 304, 305, 302, 306, 307, 308, 309, 240, 310, 312, 313, 320, 321, 315, 322, 323, 324, 325, 319, 326, 328, 329, 253, 384, 385, 332, 386, 387, 388, 389, 352, 390, 392, 393, 355, 394, 395, 396, 400, 401, 398])
      (by decide) (by decide +kernel) (by decide)⟩

set_option maxRecDepth 7000 in
set_option maxHeartbeats 3000000 in
private def fiveSeed95 : SeedCoverage :=
  ⟨57,183,[1, 3, 5, 9, 15, 19, 45, 57, 95],by decide,
    listBand_of_masks (masks := [128, 129, 76, 130, 131, 132, 133, 96, 134, 136, 137, 99, 138, 139, 140, 144, 145, 142, 146, 160, 161, 149, 162, 163, 164, 165, 115, 166, 168, 169, 157, 170, 171, 172, 176, 177, 174, 178, 256, 257, 181, 258, 259, 260, 261, 192, 262, 264, 265, 195, 266, 267, 268, 272, 273, 270, 274, 288, 289, 277, 290, 291, 292, 293, 224, 294, 296, 297, 285, 298, 299, 300, 304, 305, 302, 306, 307, 308, 309, 240, 310, 312, 313, 320, 321, 315, 322, 323, 324, 325, 319, 326, 328, 329, 253, 384, 385, 332, 386, 387, 388, 389, 352, 390, 392, 393, 355, 394, 395, 396, 400, 401, 398, 402, 416, 417, 405, 418, 419, 420, 421, 371, 422, 424, 425, 413, 426])
      (by decide) (by decide +kernel) (by decide)⟩

set_option maxRecDepth 7000 in
set_option maxHeartbeats 3000000 in
private def fiveSeed96 : SeedCoverage :=
  ⟨57,187,[1, 3, 5, 9, 15, 19, 45, 57, 95],by decide,
    listBand_of_masks (masks := [128, 129, 76, 130, 131, 132, 133, 96, 134, 136, 137, 99, 138, 139, 140, 144, 145, 142, 146, 160, 161, 149, 162, 163, 164, 165, 115, 166, 168, 169, 157, 170, 171, 172, 176, 177, 174, 178, 256, 257, 181, 258, 259, 260, 261, 192, 262, 264, 265, 195, 266, 267, 268, 272, 273, 270, 274, 288, 289, 277, 290, 291, 292, 293, 224, 294, 296, 297, 285, 298, 299, 300, 304, 305, 302, 306, 307, 308, 309, 240, 310, 312, 313, 320, 321, 315, 322, 323, 324, 325, 319, 326, 328, 329, 253, 384, 385, 332, 386, 387, 388, 389, 352, 390, 392, 393, 355, 394, 395, 396, 400, 401, 398, 402, 416, 417, 405, 418, 419, 420, 421, 371, 422, 424, 425, 413, 426, 427, 428, 432, 433])
      (by decide) (by decide +kernel) (by decide)⟩

set_option maxRecDepth 7000 in
set_option maxHeartbeats 3000000 in
private def fiveSeed97 : SeedCoverage :=
  ⟨57,341,[1, 3, 5, 9, 15, 19, 45, 57, 95, 137, 171],by decide,
    listBand_of_masks (masks := [128, 129, 76, 130, 131, 132, 133, 96, 134, 136, 137, 99, 138, 139, 140, 144, 145, 142, 146, 160, 161, 149, 162, 163, 164, 165, 115, 166, 168, 169, 157, 170, 171, 172, 176, 177, 174, 178, 256, 257, 181, 258, 259, 260, 261, 192, 262, 264, 265, 195, 266, 267, 268, 272, 273, 270, 274, 288, 289, 277, 290, 291, 292, 293, 224, 294, 296, 297, 285, 298, 299, 300, 304, 305, 302, 306, 307, 308, 309, 240, 512, 513, 313, 514, 515, 516, 517, 323, 518, 520, 521, 326, 522, 523, 524, 528, 529, 526, 530, 544, 545, 533, 546, 547, 548, 549, 355, 550, 552, 553, 541, 554, 555, 556, 1024, 1025, 558, 1026, 1027, 1028, 1029, 371, 1030, 1032, 1033, 576, 1034, 1035, 1036, 1040, 1041, 1038, 1042, 1056, 1057, 1045, 1058, 1059, 1060, 1061, 642, 1062, 1064, 1065, 1053, 1066, 1067, 1068, 1072, 1073, 1070, 1074, 1075, 1076, 1077, 658, 1078, 1080, 1081, 1088, 1089, 1083, 1090, 1091, 1092, 1093, 1087, 1094, 1096, 1097, 684, 1152, 1153, 1100, 1154, 1155, 1156, 1157, 1120, 1158, 1160, 1161, 1123, 1162, 1163, 1164, 1168, 1169, 1166, 1170, 1184, 1185, 1173, 1186, 1187, 1188, 1189, 1139, 1190, 1192, 1193, 1181, 1194, 1195, 1196, 1200, 1201, 1198, 1202, 1280, 1281, 1205, 1282, 1283, 1284, 1285, 1216, 1286, 1288, 1289, 1219, 1290, 1291, 1292, 1296, 1297, 1294, 1298, 1312, 1313, 1301, 1314, 1315, 1316, 1317, 1248, 1318, 1320, 1321, 1309, 1322, 1323, 1324, 1328, 1329, 1326, 1330, 1331, 1332, 1333, 1264, 1536, 1537, 1337, 1538, 1539, 1540, 1541, 1347, 1542, 1544, 1545, 1350, 1546, 1547, 1548, 1552, 1553, 1550, 1554, 1568, 1569, 1557, 1570, 1571, 1572, 1573, 1379, 1574, 1576, 1577, 1565, 1578, 1579, 1580])
      (by decide) (by decide +kernel) (by decide)⟩

set_option maxRecDepth 7000 in
set_option maxHeartbeats 3000000 in
private def fiveSeed98 : SeedCoverage :=
  ⟨57,227,[1, 3, 5, 9, 15, 19, 45, 57, 95, 139],by decide,
    listBand_of_masks (masks := [128, 129, 76, 130, 131, 132, 133, 96, 134, 136, 137, 99, 138, 139, 140, 144, 145, 142, 146, 160, 161, 149, 162, 163, 164, 165, 115, 166, 168, 169, 157, 170, 171, 172, 176, 177, 174, 178, 256, 257, 181, 258, 259, 260, 261, 192, 262, 264, 265, 195, 266, 267, 268, 272, 273, 270, 274, 288, 289, 277, 290, 291, 292, 293, 224, 294, 296, 297, 285, 298, 299, 300, 304, 305, 302, 306, 307, 308, 309, 240, 310, 312, 512, 513, 321, 514, 515, 516, 517, 325, 518, 520, 521, 329, 522, 523, 524, 528, 529, 526, 530, 544, 545, 533, 546, 547, 548, 549, 395, 550, 552, 553, 541, 554, 555, 556, 560, 561, 558, 562, 563, 564, 565, 424, 566, 568, 569, 576, 577, 571, 578, 579, 580, 581, 575, 582, 584, 585, 440, 640, 641, 588, 642, 643, 644, 645, 608, 646, 648, 649, 611, 650, 651, 652, 656, 657, 654, 658, 672, 673, 661, 674, 675, 676, 677, 627, 678, 680, 681, 669, 682])
      (by decide) (by decide +kernel) (by decide)⟩

set_option maxRecDepth 7000 in
set_option maxHeartbeats 3000000 in
private def fiveSeed99 : SeedCoverage :=
  ⟨57,227,[1, 3, 5, 9, 15, 19, 45, 57, 95, 149],by decide,
    listBand_of_masks (masks := [128, 129, 76, 130, 131, 132, 133, 96, 134, 136, 137, 99, 138, 139, 140, 144, 145, 142, 146, 160, 161, 149, 162, 163, 164, 165, 115, 166, 168, 169, 157, 170, 171, 172, 176, 177, 174, 178, 256, 257, 181, 258, 259, 260, 261, 192, 262, 264, 265, 195, 266, 267, 268, 272, 273, 270, 274, 288, 289, 277, 290, 291, 292, 293, 224, 294, 296, 297, 285, 298, 299, 300, 304, 305, 302, 306, 307, 308, 309, 240, 310, 312, 313, 320, 321, 315, 322, 323, 324, 325, 319, 326, 512, 513, 253, 514, 515, 516, 517, 387, 518, 520, 521, 390, 522, 523, 524, 528, 529, 526, 530, 544, 545, 533, 546, 547, 548, 549, 419, 550, 552, 553, 541, 554, 555, 556, 560, 561, 558, 562, 563, 564, 565, 435, 566, 568, 569, 576, 577, 571, 578, 579, 580, 581, 575, 582, 584, 585, 454, 640, 641, 588, 642, 643, 644, 645, 608, 646, 648, 649, 611, 650, 651, 652, 656, 657, 654, 658, 672, 673, 661])
      (by decide) (by decide +kernel) (by decide)⟩

set_option maxRecDepth 7000 in
set_option maxHeartbeats 3000000 in
private def fiveSeed100 : SeedCoverage :=
  ⟨57,227,[1, 3, 5, 9, 15, 19, 45, 57, 95, 151],by decide,
    listBand_of_masks (masks := [128, 129, 76, 130, 131, 132, 133, 96, 134, 136, 137, 99, 138, 139, 140, 144, 145, 142, 146, 160, 161, 149, 162, 163, 164, 165, 115, 166, 168, 169, 157, 170, 171, 172, 176, 177, 174, 178, 256, 257, 181, 258, 259, 260, 261, 192, 262, 264, 265, 195, 266, 267, 268, 272, 273, 270, 274, 288, 289, 277, 290, 291, 292, 293, 224, 294, 296, 297, 285, 298, 299, 300, 304, 305, 302, 306, 307, 308, 309, 240, 310, 312, 313, 320, 321, 315, 322, 323, 324, 325, 319, 326, 328, 329, 512, 513, 385, 514, 515, 516, 517, 389, 518, 520, 521, 393, 522, 523, 524, 528, 529, 526, 530, 544, 545, 533, 546, 547, 548, 549, 421, 550, 552, 553, 541, 554, 555, 556, 560, 561, 558, 562, 563, 564, 565, 437, 566, 568, 569, 576, 577, 571, 578, 579, 580, 581, 575, 582, 584, 585, 457, 640, 641, 588, 642, 643, 644, 645, 608, 646, 648, 649, 611, 650, 651, 652, 656, 657, 654, 658, 672])
      (by decide) (by decide +kernel) (by decide)⟩

set_option maxRecDepth 7000 in
set_option maxHeartbeats 3000000 in
private def fiveSeed101 : SeedCoverage :=
  ⟨57,227,[1, 3, 5, 9, 15, 19, 45, 57, 95, 157],by decide,
    listBand_of_masks (masks := [128, 129, 76, 130, 131, 132, 133, 96, 134, 136, 137, 99, 138, 139, 140, 144, 145, 142, 146, 160, 161, 149, 162, 163, 164, 165, 115, 166, 168, 169, 157, 170, 171, 172, 176, 177, 174, 178, 256, 257, 181, 258, 259, 260, 261, 192, 262, 264, 265, 195, 266, 267, 268, 272, 273, 270, 274, 288, 289, 277, 290, 291, 292, 293, 224, 294, 296, 297, 285, 298, 299, 300, 304, 305, 302, 306, 307, 308, 309, 240, 310, 312, 313, 320, 321, 315, 322, 323, 324, 325, 319, 326, 328, 329, 253, 384, 385, 332, 386, 387, 512, 513, 352, 514, 515, 516, 517, 394, 518, 520, 521, 401, 522, 523, 524, 528, 529, 526, 530, 544, 545, 533, 546, 547, 548, 549, 426, 550, 552, 553, 541, 554, 555, 556, 560, 561, 558, 562, 563, 564, 565, 449, 566, 568, 569, 576, 577, 571, 578, 579, 580, 581, 575, 582, 584, 585, 465, 640, 641, 588, 642, 643, 644, 645, 608, 646, 648, 649, 611, 650, 651])
      (by decide) (by decide +kernel) (by decide)⟩

set_option maxRecDepth 7000 in
set_option maxHeartbeats 3000000 in
private def fiveSeed102 : SeedCoverage :=
  ⟨57,227,[1, 3, 5, 9, 15, 19, 45, 57, 95, 163],by decide,
    listBand_of_masks (masks := [128, 129, 76, 130, 131, 132, 133, 96, 134, 136, 137, 99, 138, 139, 140, 144, 145, 142, 146, 160, 161, 149, 162, 163, 164, 165, 115, 166, 168, 169, 157, 170, 171, 172, 176, 177, 174, 178, 256, 257, 181, 258, 259, 260, 261, 192, 262, 264, 265, 195, 266, 267, 268, 272, 273, 270, 274, 288, 289, 277, 290, 291, 292, 293, 224, 294, 296, 297, 285, 298, 299, 300, 304, 305, 302, 306, 307, 308, 309, 240, 310, 312, 313, 320, 321, 315, 322, 323, 324, 325, 319, 326, 328, 329, 253, 384, 385, 332, 386, 387, 388, 389, 352, 390, 392, 393, 512, 513, 395, 514, 515, 516, 517, 402, 518, 520, 521, 418, 522, 523, 524, 528, 529, 526, 530, 544, 545, 533, 546, 547, 548, 549, 434, 550, 552, 553, 541, 554, 555, 556, 560, 561, 558, 562, 563, 564, 565, 447, 566, 568, 569, 576, 577, 571, 578, 579, 580, 581, 575, 582, 584, 585, 482, 640, 641, 588, 642, 643, 644, 645, 608])
      (by decide) (by decide +kernel) (by decide)⟩

set_option maxRecDepth 7000 in
set_option maxHeartbeats 3000000 in
private def fiveSeed103 : SeedCoverage :=
  ⟨57,341,[1, 3, 5, 9, 15, 19, 45, 57, 95, 167, 171],by decide,
    listBand_of_masks (masks := [128, 129, 76, 130, 131, 132, 133, 96, 134, 136, 137, 99, 138, 139, 140, 144, 145, 142, 146, 160, 161, 149, 162, 163, 164, 165, 115, 166, 168, 169, 157, 170, 171, 172, 176, 177, 174, 178, 256, 257, 181, 258, 259, 260, 261, 192, 262, 264, 265, 195, 266, 267, 268, 272, 273, 270, 274, 288, 289, 277, 290, 291, 292, 293, 224, 294, 296, 297, 285, 298, 299, 300, 304, 305, 302, 306, 307, 308, 309, 240, 310, 312, 313, 320, 321, 315, 322, 323, 324, 325, 319, 326, 328, 329, 253, 384, 385, 332, 386, 387, 388, 389, 352, 390, 392, 393, 355, 394, 395, 396, 512, 513, 398, 514, 1024, 1025, 517, 1026, 1027, 1028, 1029, 371, 1030, 1032, 1033, 528, 1034, 1035, 1036, 1040, 1041, 1038, 1042, 1056, 1057, 1045, 1058, 1059, 1060, 1061, 541, 1062, 1064, 1065, 1053, 1066, 1067, 1068, 1072, 1073, 1070, 1074, 1075, 1076, 1077, 576, 1078, 1080, 1081, 1088, 1089, 1083, 1090, 1091, 1092, 1093, 1087, 1094, 1096, 1097, 642, 1152, 1153, 1100, 1154, 1155, 1156, 1157, 1120, 1158, 1160, 1161, 1123, 1162, 1163, 1164, 1168, 1169, 1166, 1170, 1184, 1185, 1173, 1186, 1187, 1188, 1189, 1139, 1190, 1192, 1193, 1181, 1194, 1195, 1196, 1200, 1201, 1198, 1202, 1280, 1281, 1205, 1282, 1283, 1284, 1285, 1216, 1286, 1288, 1289, 1219, 1290, 1291, 1292, 1296, 1297, 1294, 1298, 1312, 1313, 1301, 1314, 1315, 1316, 1317, 1248, 1318, 1320, 1321, 1309, 1322, 1323, 1324, 1328, 1329, 1326, 1330, 1331, 1332, 1333, 1264, 1334, 1336, 1337, 1344, 1345, 1339, 1346, 1347, 1348, 1349, 1343, 1350, 1352, 1353, 1277, 1408, 1409, 1356, 1410, 1411, 1412, 1413, 1376, 1414, 1416, 1417, 1379, 1418, 1419, 1420, 1536, 1537, 1422, 1538])
      (by decide) (by decide +kernel) (by decide)⟩

set_option maxRecDepth 7000 in
set_option maxHeartbeats 3000000 in
private def fiveSeed104 : SeedCoverage :=
  ⟨57,229,[1, 3, 5, 9, 15, 19, 45, 57, 95, 171],by decide,
    listBand_of_masks (masks := [128, 129, 76, 130, 131, 132, 133, 96, 134, 136, 137, 99, 138, 139, 140, 144, 145, 142, 146, 160, 161, 149, 162, 163, 164, 165, 115, 166, 168, 169, 157, 170, 171, 172, 176, 177, 174, 178, 256, 257, 181, 258, 259, 260, 261, 192, 262, 264, 265, 195, 266, 267, 268, 272, 273, 270, 274, 288, 289, 277, 290, 291, 292, 293, 224, 294, 296, 297, 285, 298, 299, 300, 304, 305, 302, 306, 307, 308, 309, 240, 310, 312, 313, 320, 321, 315, 322, 323, 324, 325, 319, 326, 328, 329, 253, 384, 385, 332, 386, 387, 388, 389, 352, 390, 392, 393, 355, 394, 395, 396, 400, 401, 398, 402, 512, 513, 405, 514, 515, 516, 517, 371, 518, 520, 521, 413, 522, 523, 524, 528, 529, 526, 530, 544, 545, 533, 546, 547, 548, 549, 448, 550, 552, 553, 541, 554, 555, 556, 560, 561, 558, 562, 563, 564, 565, 464, 566, 568, 569, 576, 577, 571, 578, 579, 580, 581, 575, 582, 584, 585, 477, 640, 641])
      (by decide) (by decide +kernel) (by decide)⟩

set_option maxRecDepth 7000 in
set_option maxHeartbeats 3000000 in
private def fiveSeed105 : SeedCoverage :=
  ⟨57,235,[1, 3, 5, 9, 15, 19, 45, 57, 95, 171],by decide,
    listBand_of_masks (masks := [128, 129, 76, 130, 131, 132, 133, 96, 134, 136, 137, 99, 138, 139, 140, 144, 145, 142, 146, 160, 161, 149, 162, 163, 164, 165, 115, 166, 168, 169, 157, 170, 171, 172, 176, 177, 174, 178, 256, 257, 181, 258, 259, 260, 261, 192, 262, 264, 265, 195, 266, 267, 268, 272, 273, 270, 274, 288, 289, 277, 290, 291, 292, 293, 224, 294, 296, 297, 285, 298, 299, 300, 304, 305, 302, 306, 307, 308, 309, 240, 310, 312, 313, 320, 321, 315, 322, 323, 324, 325, 319, 326, 328, 329, 253, 384, 385, 332, 386, 387, 388, 389, 352, 390, 392, 393, 355, 394, 395, 396, 400, 401, 398, 402, 512, 513, 405, 514, 515, 516, 517, 371, 518, 520, 521, 413, 522, 523, 524, 528, 529, 526, 530, 544, 545, 533, 546, 547, 548, 549, 448, 550, 552, 553, 541, 554, 555, 556, 560, 561, 558, 562, 563, 564, 565, 464, 566, 568, 569, 576, 577, 571, 578, 579, 580, 581, 575, 582, 584, 585, 477, 640, 641, 588, 642, 643, 644, 645, 608])
      (by decide) (by decide +kernel) (by decide)⟩

set_option maxRecDepth 7000 in
set_option maxHeartbeats 3000000 in
private def fiveSeed106 : SeedCoverage :=
  ⟨57,237,[1, 3, 5, 9, 15, 19, 45, 57, 95, 171],by decide,
    listBand_of_masks (masks := [128, 129, 76, 130, 131, 132, 133, 96, 134, 136, 137, 99, 138, 139, 140, 144, 145, 142, 146, 160, 161, 149, 162, 163, 164, 165, 115, 166, 168, 169, 157, 170, 171, 172, 176, 177, 174, 178, 256, 257, 181, 258, 259, 260, 261, 192, 262, 264, 265, 195, 266, 267, 268, 272, 273, 270, 274, 288, 289, 277, 290, 291, 292, 293, 224, 294, 296, 297, 285, 298, 299, 300, 304, 305, 302, 306, 307, 308, 309, 240, 310, 312, 313, 320, 321, 315, 322, 323, 324, 325, 319, 326, 328, 329, 253, 384, 385, 332, 386, 387, 388, 389, 352, 390, 392, 393, 355, 394, 395, 396, 400, 401, 398, 402, 512, 513, 405, 514, 515, 516, 517, 371, 518, 520, 521, 413, 522, 523, 524, 528, 529, 526, 530, 544, 545, 533, 546, 547, 548, 549, 448, 550, 552, 553, 541, 554, 555, 556, 560, 561, 558, 562, 563, 564, 565, 464, 566, 568, 569, 576, 577, 571, 578, 579, 580, 581, 575, 582, 584, 585, 477, 640, 641, 588, 642, 643, 644, 645, 608, 646, 648])
      (by decide) (by decide +kernel) (by decide)⟩

set_option maxHeartbeats 3000000 in
private def fiveSeed107 : SeedCoverage :=
  ⟨23,91,[1, 3, 5, 9, 15, 23, 29, 45],by decide,
    listBand_of_masks (masks := [32, 33, 25, 34, 35, 36, 64, 65, 38, 66, 67, 68, 69, 43, 70, 72, 73, 46, 74, 75, 76, 80, 128, 129, 82, 130, 131, 132, 133, 96, 134, 136, 137, 99, 138, 139, 140, 144, 145, 142, 146, 147, 148, 149, 112, 160, 161, 153, 162, 163, 164, 192, 193, 166, 194, 195, 196, 197, 171, 198, 200, 201, 174, 202, 203, 204, 208, 209, 206])
      (by decide) (by decide +kernel) (by decide)⟩

set_option maxHeartbeats 3000000 in
private def fiveSeed108 : SeedCoverage :=
  ⟨23,67,[1, 3, 5, 9, 15, 23, 27, 29],by decide,
    listBand_of_masks (masks := [32, 33, 25, 34, 64, 65, 128, 129, 67, 130, 131, 132, 133, 72, 134, 136, 137, 75, 138, 139, 140, 144, 145, 142, 146, 147, 148, 149, 97, 160, 161, 153, 162, 192, 193, 165, 194, 195, 196, 197, 107, 198, 200, 201, 176])
      (by decide) (by decide +kernel) (by decide)⟩

private def fiveSeed109 : SeedCoverage :=
  ⟨23,49,[1, 3, 5, 9, 15, 23, 25],by decide,
    listBand_of_masks (masks := [32, 33, 64, 65, 35, 66, 67, 68, 69, 40, 70, 72, 73, 43, 74, 75, 76, 80, 81, 78, 82, 83, 84, 85, 56, 96, 97])
      (by decide) (by decide +kernel) (by decide)⟩

set_option maxHeartbeats 3000000 in
private def fiveSeed110 : SeedCoverage :=
  ⟨23,91,[1, 3, 5, 9, 15, 23, 31, 45],by decide,
    listBand_of_masks (masks := [32, 33, 25, 34, 35, 36, 37, 29, 64, 65, 41, 66, 67, 68, 69, 48, 70, 72, 73, 51, 74, 75, 128, 129, 81, 130, 131, 132, 133, 85, 134, 136, 137, 89, 138, 139, 140, 144, 145, 142, 146, 147, 148, 149, 107, 160, 161, 153, 162, 163, 164, 165, 157, 192, 193, 169, 194, 195, 196, 197, 176, 198, 200, 201, 179, 202, 203, 204, 208])
      (by decide) (by decide +kernel) (by decide)⟩

set_option maxHeartbeats 3000000 in
private def fiveSeed111 : SeedCoverage :=
  ⟨23,67,[1, 3, 5, 9, 15, 23, 27, 31],by decide,
    listBand_of_masks (masks := [32, 33, 25, 34, 64, 65, 37, 66, 128, 129, 69, 130, 131, 132, 133, 48, 134, 136, 137, 80, 138, 139, 140, 144, 145, 142, 146, 147, 148, 149, 98, 160, 161, 153, 162, 192, 193, 165, 194, 195, 196, 197, 112, 198, 200])
      (by decide) (by decide +kernel) (by decide)⟩

set_option maxHeartbeats 3000000 in
private def fiveSeed112 : SeedCoverage :=
  ⟨35,103,[1, 3, 5, 9, 15, 23, 45, 53],by decide,
    listBand_of_masks (masks := [42, 43, 44, 48, 49, 46, 50, 51, 52, 53, 64, 65, 56, 66, 67, 68, 69, 60, 128, 129, 73, 130, 131, 132, 133, 80, 134, 136, 137, 83, 138, 139, 140, 144, 145, 142, 146, 147, 148, 149, 93, 160, 161, 153, 162, 163, 164, 165, 157, 166, 168, 169, 115, 170, 171, 172, 176, 177, 174, 178, 179, 180, 181, 192, 193, 184, 194, 195, 196])
      (by decide) (by decide +kernel) (by decide)⟩

set_option maxHeartbeats 3000000 in
private def fiveSeed113 : SeedCoverage :=
  ⟨35,103,[1, 3, 5, 9, 15, 23, 45, 59],by decide,
    listBand_of_masks (masks := [42, 43, 44, 48, 49, 46, 50, 51, 52, 53, 64, 65, 56, 66, 67, 68, 69, 60, 70, 72, 73, 63, 74, 75, 128, 129, 81, 130, 131, 132, 133, 85, 134, 136, 137, 89, 138, 139, 140, 144, 145, 142, 146, 147, 148, 149, 107, 160, 161, 153, 162, 163, 164, 165, 157, 166, 168, 169, 121, 170, 171, 172, 176, 177, 174, 178, 179, 180, 181])
      (by decide) (by decide +kernel) (by decide)⟩

set_option maxHeartbeats 3000000 in
private def fiveSeed114 : SeedCoverage :=
  ⟨35,103,[1, 3, 5, 9, 15, 23, 45, 61],by decide,
    listBand_of_masks (masks := [42, 43, 44, 48, 49, 46, 50, 51, 52, 53, 64, 65, 56, 66, 67, 68, 69, 60, 70, 72, 73, 63, 74, 75, 76, 80, 128, 129, 82, 130, 131, 132, 133, 96, 134, 136, 137, 99, 138, 139, 140, 144, 145, 142, 146, 147, 148, 149, 112, 160, 161, 153, 162, 163, 164, 165, 157, 166, 168, 169, 122, 170, 171, 172, 176, 177, 174, 178, 179])
      (by decide) (by decide +kernel) (by decide)⟩

set_option maxHeartbeats 3000000 in
private def fiveSeed115 : SeedCoverage :=
  ⟨35,103,[1, 3, 5, 9, 15, 23, 45, 67],by decide,
    listBand_of_masks (masks := [42, 43, 44, 48, 49, 46, 50, 51, 52, 53, 64, 65, 56, 66, 67, 68, 69, 60, 70, 72, 73, 63, 74, 75, 76, 80, 81, 78, 82, 83, 84, 85, 128, 129, 97, 130, 131, 132, 133, 101, 134, 136, 137, 105, 138, 139, 140, 144, 145, 142, 146, 147, 148, 149, 117, 160, 161, 153, 162, 163, 164, 165, 157, 166, 168, 169, 127, 170, 171])
      (by decide) (by decide +kernel) (by decide)⟩

set_option maxRecDepth 7000 in
set_option maxHeartbeats 3000000 in
private def fiveSeed116 : SeedCoverage :=
  ⟨68,274,[1, 3, 5, 9, 15, 23, 45, 69, 71, 115],by decide,
    listBand_of_masks (masks := [96, 128, 129, 256, 257, 131, 258, 259, 260, 261, 136, 262, 264, 265, 139, 266, 267, 268, 272, 273, 270, 274, 275, 276, 277, 161, 288, 289, 281, 290, 291, 292, 293, 285, 294, 296, 297, 171, 298, 299, 300, 304, 305, 302, 306, 307, 308, 512, 513, 321, 514, 515, 516, 517, 325, 518, 520, 521, 329, 522, 523, 524, 528, 529, 526, 530, 531, 532, 533, 341, 544, 545, 537, 546, 547, 548, 549, 541, 550, 552, 553, 392, 554, 555, 556, 560, 561, 558, 562, 563, 564, 565, 576, 577, 568, 578, 579, 580, 581, 572, 582, 584, 585, 575, 586, 587, 588, 592, 593, 590, 594, 595, 596, 597, 435, 608, 640, 641, 768, 769, 643, 770, 771, 772, 773, 648, 774, 776, 777, 651, 778, 779, 780, 784, 785, 782, 786, 787, 788, 789, 673, 800, 801, 793, 802, 803, 804, 805, 797, 806, 808, 809, 683, 810, 811, 812, 816, 817, 814, 818, 819, 820, 821, 832, 833, 824, 834, 835, 836, 837, 828, 838, 840, 841, 831, 842, 843, 844, 848, 849, 846, 850, 851, 852, 853, 737, 864, 896, 897, 866, 898, 899, 900, 901, 870, 902, 904, 905, 874, 906, 907, 908, 912, 913, 910, 914, 915])
      (by decide) (by decide +kernel) (by decide)⟩

set_option maxRecDepth 7000 in
set_option maxHeartbeats 3000000 in
private def fiveSeed117 : SeedCoverage :=
  ⟨68,274,[1, 3, 5, 9, 15, 23, 45, 69, 73, 115],by decide,
    listBand_of_masks (masks := [96, 128, 129, 98, 130, 256, 257, 133, 258, 259, 260, 261, 106, 262, 264, 265, 144, 266, 267, 268, 272, 273, 270, 274, 275, 276, 277, 162, 288, 289, 281, 290, 291, 292, 293, 285, 294, 296, 297, 176, 298, 299, 300, 304, 305, 302, 306, 512, 513, 309, 514, 515, 516, 517, 323, 518, 520, 521, 326, 522, 523, 524, 528, 529, 526, 530, 531, 532, 533, 339, 544, 545, 537, 546, 547, 548, 549, 541, 550, 552, 553, 358, 554, 555, 556, 560, 561, 558, 562, 563, 564, 565, 576, 577, 568, 578, 579, 580, 581, 572, 582, 584, 585, 575, 586, 587, 588, 592, 593, 590, 594, 595, 596, 597, 430, 608, 640, 641, 610, 642, 768, 769, 645, 770, 771, 772, 773, 618, 774, 776, 777, 656, 778, 779, 780, 784, 785, 782, 786, 787, 788, 789, 674, 800, 801, 793, 802, 803, 804, 805, 797, 806, 808, 809, 688, 810, 811, 812, 816, 817, 814, 818, 819, 820, 821, 832, 833, 824, 834, 835, 836, 837, 828, 838, 840, 841, 831, 842, 843, 844, 848, 849, 846, 850, 851, 852, 853, 738, 864, 896, 897, 866, 898, 899, 900, 901, 870, 902, 904, 905, 874, 906, 907, 908, 912, 913, 910])
      (by decide) (by decide +kernel) (by decide)⟩

set_option maxRecDepth 7000 in
set_option maxHeartbeats 3000000 in
private def fiveSeed118 : SeedCoverage :=
  ⟨183,341,[1, 3, 5, 9, 15, 23, 45, 69, 79, 115, 207],by decide,
    listBand_of_masks (masks := [608, 640, 641, 610, 642, 643, 644, 645, 614, 646, 648, 768, 769, 650, 770, 771, 772, 773, 654, 774, 776, 777, 661, 778, 1024, 1025, 784, 1026, 1027, 1028, 1029, 788, 1030, 1032, 1033, 801, 1034, 1035, 1036, 1040, 1041, 1038, 1042, 1043, 1044, 1045, 810, 1056, 1057, 1049, 1058, 1059, 1060, 1061, 1053, 1062, 1064, 1065, 824, 1066, 1067, 1068, 1072, 1073, 1070, 1074, 1075, 1076, 1077, 1088, 1089, 1080, 1090, 1091, 1092, 1093, 1084, 1094, 1096, 1097, 1087, 1098, 1099, 1100, 1104, 1105, 1102, 1106, 1107, 1108, 1109, 874, 1120, 1152, 1153, 1122, 1154, 1155, 1156, 1157, 1126, 1158, 1160, 1280, 1281, 1162, 1282, 1283, 1284, 1285, 1166, 1286, 1288, 1289, 1173, 1290, 1291, 1292, 1296, 1297, 1294, 1298, 1299, 1300, 1301, 1192, 1312, 1313, 1305, 1314, 1315, 1316, 1317, 1309, 1318, 1320, 1321, 1205, 1322, 1536, 1537, 1328, 1538, 1539, 1540, 1541, 1332, 1542, 1544, 1545, 1336, 1546, 1547, 1548, 1552, 1553, 1550, 1554, 1555])
      (by decide) (by decide +kernel) (by decide)⟩

set_option maxHeartbeats 3000000 in
private def fiveSeed119 : SeedCoverage :=
  ⟨68,182,[1, 3, 5, 9, 15, 23, 45, 69, 83],by decide,
    listBand_of_masks (masks := [96, 128, 129, 98, 130, 131, 132, 133, 102, 134, 136, 137, 106, 138, 139, 256, 257, 145, 258, 259, 260, 261, 149, 262, 264, 265, 153, 266, 267, 268, 272, 273, 270, 274, 275, 276, 277, 171, 288, 289, 281, 290, 291, 292, 293, 285, 294, 296, 297, 194, 298, 299, 300, 304, 305, 302, 306, 307, 308, 309, 320, 321, 312, 322, 323, 324, 325, 316, 326, 328, 329, 319, 330, 331, 332, 336, 337, 334, 338, 339, 340, 341, 235, 352, 384, 385, 354, 386, 387, 388, 389, 358, 390, 392, 393, 362, 394, 395, 396, 400, 401, 398, 402, 403, 404, 405, 374, 416, 417, 409, 418, 419, 420, 421, 413])
      (by decide) (by decide +kernel) (by decide)⟩

set_option maxHeartbeats 3000000 in
private def fiveSeed120 : SeedCoverage :=
  ⟨68,182,[1, 3, 5, 9, 15, 23, 45, 69, 89],by decide,
    listBand_of_masks (masks := [96, 128, 129, 98, 130, 131, 132, 133, 102, 134, 136, 137, 106, 138, 139, 140, 144, 145, 142, 146, 147, 256, 257, 118, 258, 259, 260, 261, 163, 262, 264, 265, 166, 266, 267, 268, 272, 273, 270, 274, 275, 276, 277, 179, 288, 289, 281, 290, 291, 292, 293, 285, 294, 296, 297, 200, 298, 299, 300, 304, 305, 302, 306, 307, 308, 309, 320, 321, 312, 322, 323, 324, 325, 316, 326, 328, 329, 319, 330, 331, 332, 336, 337, 334, 338, 339, 340, 341, 243, 352, 384, 385, 354, 386, 387, 388, 389, 358, 390, 392, 393, 362, 394, 395, 396, 400, 401, 398, 402, 403, 404, 405, 374, 416, 417])
      (by decide) (by decide +kernel) (by decide)⟩

set_option maxHeartbeats 3000000 in
private def fiveSeed121 : SeedCoverage :=
  ⟨68,182,[1, 3, 5, 9, 15, 23, 45, 69, 97],by decide,
    listBand_of_masks (masks := [96, 128, 129, 98, 130, 131, 132, 133, 102, 134, 136, 137, 106, 138, 139, 140, 144, 145, 142, 146, 147, 148, 149, 118, 160, 161, 153, 162, 163, 256, 257, 157, 258, 259, 260, 261, 170, 262, 264, 265, 177, 266, 267, 268, 272, 273, 270, 274, 275, 276, 277, 196, 288, 289, 281, 290, 291, 292, 293, 285, 294, 296, 297, 206, 298, 299, 300, 304, 305, 302, 306, 307, 308, 309, 320, 321, 312, 322, 323, 324, 325, 316, 326, 328, 329, 319, 330, 331, 332, 336, 337, 334, 338, 339, 340, 341, 250, 352, 384, 385, 354, 386, 387, 388, 389, 358, 390, 392, 393, 362, 394, 395, 396, 400, 401])
      (by decide) (by decide +kernel) (by decide)⟩

private def fiveSeed122 : SeedCoverage :=
  ⟨23,51,[1, 3, 5, 9, 15, 25, 27],by decide,
    listBand_of_masks (masks := [22, 24, 32, 33, 64, 65, 35, 66, 67, 68, 69, 40, 70, 72, 73, 43, 74, 75, 76, 80, 81, 78, 82, 83, 84, 85, 56, 86, 88])
      (by decide) (by decide +kernel) (by decide)⟩

set_option maxRecDepth 7000 in
set_option maxHeartbeats 3000000 in
private def fiveSeed123 : SeedCoverage :=
  ⟨119,303,[1, 3, 5, 9, 15, 29, 37, 45, 87, 111, 145],by decide,
    listBand_of_masks (masks := [518, 520, 521, 293, 522, 523, 524, 528, 529, 526, 530, 531, 532, 533, 385, 534, 536, 537, 388, 538, 539, 544, 545, 393, 546, 547, 1024, 1025, 400, 1026, 1027, 1028, 1029, 579, 1030, 1032, 1033, 640, 1034, 1035, 1036, 1040, 1041, 1038, 1042, 1043, 1044, 1045, 595, 1046, 1048, 1049, 656, 1050, 1051, 1056, 1057, 660, 1058, 1059, 1060, 1061, 665, 1088, 1089, 1065, 1090, 1091, 1092, 1093, 1072, 1152, 1153, 1097, 1154, 1155, 1156, 1157, 1104, 1158, 1160, 1161, 1107, 1162, 1163, 1164, 1168, 1169, 1166, 1170, 1171, 1172, 1173, 1121, 1174, 1176, 1177, 1124, 1178, 1179, 1184, 1185, 1129, 1186, 1187, 1188, 1189, 1136, 1216, 1217, 1193, 1218, 1219, 1280, 1281, 1200, 1282, 1283, 1284, 1285, 1226, 1286, 1288, 1289, 1233, 1290, 1291, 1292, 1296, 1297, 1294, 1298, 1299, 1300, 1301, 1242, 1302, 1536, 1537, 912, 1538, 1539, 1540, 1541, 916, 1542, 1544, 1545, 1317, 1546, 1547, 1548, 1552, 1553, 1550, 1554, 1555, 1556, 1557, 1409, 1558, 1560, 1561, 1412, 1562, 1563, 1568, 1569, 1417, 1570, 1571, 1572, 1573, 1424, 1600, 1601, 1577, 1602, 1603, 1604, 1605, 1584, 1664, 1665, 1609])
      (by decide) (by decide +kernel) (by decide)⟩

set_option maxRecDepth 7000 in
set_option maxHeartbeats 3000000 in
private def fiveSeed124 : SeedCoverage :=
  ⟨82,286,[1, 3, 5, 9, 15, 29, 41, 45, 87, 123, 145],by decide,
    listBand_of_masks (masks := [166, 168, 169, 112, 192, 256, 257, 194, 258, 259, 260, 261, 198, 262, 264, 265, 202, 266, 267, 268, 272, 273, 270, 274, 275, 276, 277, 214, 278, 280, 281, 218, 282, 283, 288, 289, 226, 290, 291, 292, 293, 512, 513, 296, 514, 515, 516, 517, 300, 518, 520, 521, 325, 522, 523, 524, 528, 529, 526, 530, 531, 532, 533, 1024, 1025, 536, 1026, 1027, 1028, 1029, 544, 1030, 1032, 1033, 547, 1034, 1035, 1036, 1040, 1041, 1038, 1042, 1043, 1044, 1045, 578, 1046, 1048, 1049, 642, 1050, 1051, 1056, 1057, 646, 1058, 1059, 1060, 1061, 651, 1062, 1064, 1065, 654, 1088, 1089, 1068, 1090, 1152, 1153, 1093, 1154, 1155, 1156, 1157, 1078, 1158, 1160, 1161, 1104, 1162, 1163, 1164, 1168, 1169, 1166, 1170, 1171, 1172, 1173, 706, 1174, 1176, 1177, 1121, 1178, 1179, 1184, 1185, 1125, 1186, 1187, 1188, 1189, 785, 1190, 1192, 1193, 1136, 1216, 1280, 1281, 1218, 1282, 1283, 1284, 1285, 1222, 1286, 1288, 1289, 1226, 1290, 1291, 1292, 1296, 1297, 1294, 1298, 1299, 1300, 1301, 1238, 1302, 1304, 1305, 1242, 1306, 1307, 1312, 1313, 1250, 1314, 1315, 1316, 1317, 1536, 1537, 1320, 1538, 1539, 1540, 1541, 1324, 1542, 1544, 1545, 1349, 1546, 1547, 1548, 1552, 1553, 1550, 1554])
      (by decide) (by decide +kernel) (by decide)⟩

set_option maxRecDepth 7000 in
set_option maxHeartbeats 3000000 in
private def fiveSeed125 : SeedCoverage :=
  ⟨41,169,[1, 3, 5, 9, 15, 29, 43, 45, 87],by decide,
    listBand_of_masks (masks := [42, 43, 64, 65, 128, 129, 67, 130, 131, 132, 133, 72, 134, 136, 137, 75, 138, 139, 140, 144, 145, 142, 146, 147, 148, 149, 88, 150, 152, 153, 91, 154, 155, 160, 161, 99, 162, 163, 164, 165, 104, 166, 168, 169, 107, 170, 256, 257, 193, 258, 259, 260, 261, 197, 262, 264, 265, 201, 266, 267, 268, 272, 273, 270, 274, 275, 276, 277, 213, 278, 280, 281, 217, 282, 283, 288, 289, 225, 290, 291, 292, 293, 229, 294, 296, 297, 233, 298, 299, 320, 321, 384, 385, 323, 386, 387, 388, 389, 328, 390, 392, 393, 331, 394, 395, 396, 400, 401, 398, 402, 403, 404, 405, 344, 406, 408, 409, 347, 410, 411, 416, 417, 355, 418, 419, 420, 421, 360, 422])
      (by decide) (by decide +kernel) (by decide)⟩

set_option maxHeartbeats 3000000 in
private def fiveSeed126 : SeedCoverage :=
  ⟨27,113,[1, 3, 5, 9, 15, 27, 29, 45, 47],by decide,
    listBand_of_masks (masks := [32, 33, 64, 65, 35, 66, 67, 68, 69, 40, 70, 72, 73, 43, 74, 75, 76, 80, 128, 129, 256, 257, 131, 258, 259, 260, 261, 136, 262, 264, 265, 139, 266, 267, 268, 272, 273, 270, 274, 275, 276, 277, 152, 278, 280, 281, 161, 288, 289, 320, 321, 291, 322, 323, 324, 325, 296, 326, 328, 329, 299, 330, 331, 332, 336, 384, 385, 338, 386, 387, 388, 389, 342, 390, 392, 393, 352, 394, 395, 396, 400, 401, 398, 402, 403, 404, 405])
      (by decide) (by decide +kernel) (by decide)⟩

set_option maxRecDepth 7000 in
set_option maxHeartbeats 3000000 in
private def fiveSeed127 : SeedCoverage :=
  ⟨41,185,[1, 3, 5, 9, 15, 29, 45, 53, 87],by decide,
    listBand_of_masks (masks := [42, 43, 44, 48, 64, 65, 50, 66, 67, 68, 69, 54, 128, 129, 73, 130, 131, 132, 133, 80, 134, 136, 137, 83, 138, 139, 140, 144, 145, 142, 146, 147, 148, 149, 97, 150, 152, 153, 100, 154, 155, 160, 161, 105, 162, 163, 256, 257, 112, 258, 259, 260, 261, 170, 262, 264, 265, 192, 266, 267, 268, 272, 273, 270, 274, 275, 276, 277, 186, 278, 280, 281, 208, 282, 283, 288, 289, 212, 290, 291, 292, 293, 217, 294, 296, 297, 224, 298, 299, 300, 304, 320, 321, 306, 322, 323, 324, 325, 310, 384, 385, 329, 386, 387, 388, 389, 336, 390, 392, 393, 339, 394, 395, 396, 400, 401, 398, 402, 403, 404, 405, 353, 406, 408, 409, 356, 410, 411, 416, 417, 361, 418, 419, 420, 421, 368, 422, 424, 425, 371, 426, 427, 428, 432, 448])
      (by decide) (by decide +kernel) (by decide)⟩

set_option maxHeartbeats 3000000 in
private def fiveSeed128 : SeedCoverage :=
  ⟨86,203,[1, 3, 5, 9, 15, 29, 45, 59, 87, 145],by decide,
    listBand_of_masks (masks := [154, 256, 257, 161, 258, 259, 260, 261, 165, 262, 264, 265, 169, 266, 267, 268, 272, 273, 270, 274, 275, 276, 277, 196, 278, 280, 281, 200, 282, 283, 288, 289, 204, 290, 291, 292, 293, 211, 294, 296, 297, 214, 298, 299, 300, 304, 320, 321, 306, 322, 323, 324, 325, 310, 326, 328, 329, 314, 330, 512, 513, 385, 514, 515, 516, 517, 389, 518, 520, 521, 393, 522, 523, 524, 528, 529, 526, 530, 531, 532, 533, 405, 534, 536, 537, 409, 538, 539, 544, 545, 417, 546, 547, 548, 549, 421, 550, 552, 553, 425, 554, 555, 556, 560, 576, 577, 562, 578, 579, 580, 581, 566, 582, 584, 585, 570, 586, 587])
      (by decide) (by decide +kernel) (by decide)⟩

set_option maxHeartbeats 3000000 in
private def fiveSeed129 : SeedCoverage :=
  ⟨41,127,[1, 3, 5, 9, 15, 29, 45, 61],by decide,
    listBand_of_masks (masks := [42, 43, 44, 48, 64, 65, 50, 66, 67, 68, 69, 54, 70, 72, 73, 58, 74, 75, 76, 80, 128, 129, 82, 130, 131, 132, 133, 86, 134, 136, 137, 90, 138, 139, 140, 144, 145, 142, 146, 147, 148, 149, 104, 150, 152, 153, 107, 154, 155, 160, 161, 114, 162, 163, 164, 165, 118, 166, 168, 169, 122, 170, 171, 172, 176, 192, 193, 178, 194, 195, 196, 197, 182, 198, 200, 201, 186, 202, 203, 204, 208, 209, 206, 210, 211, 212, 213])
      (by decide) (by decide +kernel) (by decide)⟩

set_option maxHeartbeats 3000000 in
private def fiveSeed130 : SeedCoverage :=
  ⟨41,127,[1, 3, 5, 9, 15, 29, 45, 67],by decide,
    listBand_of_masks (masks := [42, 43, 44, 48, 64, 65, 50, 66, 67, 68, 69, 54, 70, 72, 73, 58, 74, 75, 76, 80, 81, 78, 82, 83, 84, 85, 128, 129, 88, 130, 131, 132, 133, 96, 134, 136, 137, 99, 138, 139, 140, 144, 145, 142, 146, 147, 148, 149, 112, 150, 152, 153, 115, 154, 155, 160, 161, 120, 162, 163, 164, 165, 124, 166, 168, 169, 127, 170, 171, 172, 176, 192, 193, 178, 194, 195, 196, 197, 182, 198, 200, 201, 186, 202, 203, 204, 208])
      (by decide) (by decide +kernel) (by decide)⟩

set_option maxHeartbeats 3000000 in
private def fiveSeed131 : SeedCoverage :=
  ⟨27,74,[1, 3, 5, 9, 15, 31, 37],by decide,
    listBand_of_masks (masks := [26, 27, 28, 29, 32, 33, 31, 34, 35, 36, 64, 65, 38, 66, 67, 68, 69, 43, 70, 72, 73, 46, 74, 75, 76, 80, 81, 78, 82, 83, 84, 85, 59, 86, 88, 89, 62, 90, 91, 92, 93, 96, 97, 95, 98, 99, 100, 101])
      (by decide) (by decide +kernel) (by decide)⟩

set_option maxRecDepth 7000 in
set_option maxHeartbeats 3000000 in
private def fiveSeed132 : SeedCoverage :=
  ⟨84,238,[1, 3, 5, 9, 15, 31, 41, 45, 93, 123],by decide,
    listBand_of_masks (masks := [166, 168, 192, 193, 170, 194, 195, 196, 197, 256, 257, 200, 258, 259, 260, 261, 204, 262, 264, 265, 210, 266, 267, 268, 272, 273, 270, 274, 275, 276, 277, 220, 278, 280, 281, 223, 282, 283, 284, 512, 513, 289, 514, 515, 516, 517, 293, 518, 520, 521, 320, 522, 523, 524, 528, 529, 526, 530, 531, 532, 533, 309, 534, 536, 537, 336, 538, 539, 540, 541, 544, 545, 543, 546, 547, 548, 549, 406, 550, 552, 576, 577, 554, 578, 640, 641, 581, 642, 643, 644, 645, 565, 646, 648, 649, 592, 650, 651, 652, 656, 657, 654, 658, 659, 660, 661, 437, 662, 664, 665, 605, 666, 667, 668, 669, 672, 673, 671, 674, 675, 676, 677, 474, 678, 680, 704, 705, 682, 706, 707, 708, 709, 768, 769, 712, 770, 771, 772, 773, 716, 774, 776, 777, 722, 778, 779, 780, 784, 785, 782, 786, 787, 788, 789, 732])
      (by decide) (by decide +kernel) (by decide)⟩

set_option maxRecDepth 7000 in
set_option maxHeartbeats 3000000 in
private def fiveSeed133 : SeedCoverage :=
  ⟨43,171,[1, 3, 5, 9, 15, 31, 43, 45, 93],by decide,
    listBand_of_masks (masks := [64, 65, 128, 129, 67, 130, 131, 132, 133, 72, 134, 136, 137, 75, 138, 139, 140, 144, 145, 142, 146, 147, 148, 149, 88, 150, 152, 153, 91, 154, 155, 156, 157, 160, 161, 159, 162, 163, 164, 165, 104, 166, 168, 169, 107, 192, 193, 172, 194, 195, 256, 257, 179, 258, 259, 260, 261, 202, 262, 264, 265, 209, 266, 267, 268, 272, 273, 270, 274, 275, 276, 277, 218, 278, 280, 281, 224, 282, 283, 284, 285, 288, 289, 287, 290, 291, 292, 293, 234, 294, 296, 297, 241, 320, 321, 384, 385, 323, 386, 387, 388, 389, 328, 390, 392, 393, 331, 394, 395, 396, 400, 401, 398, 402, 403, 404, 405, 344, 406, 408, 409, 347, 410, 411, 412, 413, 416, 417, 415])
      (by decide) (by decide +kernel) (by decide)⟩

set_option maxRecDepth 7000 in
set_option maxHeartbeats 3000000 in
private def fiveSeed134 : SeedCoverage :=
  ⟨43,183,[1, 3, 5, 9, 15, 31, 45, 47, 93],by decide,
    listBand_of_masks (masks := [42, 43, 64, 65, 128, 129, 67, 130, 131, 132, 133, 72, 134, 136, 137, 75, 138, 139, 140, 144, 145, 142, 146, 147, 148, 149, 88, 150, 152, 153, 91, 154, 155, 156, 157, 160, 161, 159, 162, 163, 164, 165, 104, 166, 168, 169, 107, 170, 171, 192, 256, 257, 194, 258, 259, 260, 261, 198, 262, 264, 265, 202, 266, 267, 268, 272, 273, 270, 274, 275, 276, 277, 214, 278, 280, 281, 218, 282, 283, 284, 285, 288, 289, 287, 290, 291, 292, 293, 230, 294, 296, 297, 234, 298, 299, 320, 321, 384, 385, 323, 386, 387, 388, 389, 328, 390, 392, 393, 331, 394, 395, 396, 400, 401, 398, 402, 403, 404, 405, 344, 406, 408, 409, 347, 410, 411, 412, 413, 416, 417, 415, 418, 419, 420, 421, 360, 422, 424, 425, 363, 426])
      (by decide) (by decide +kernel) (by decide)⟩

set_option maxRecDepth 7000 in
set_option maxHeartbeats 3000000 in
private def fiveSeed135 : SeedCoverage :=
  ⟨43,197,[1, 3, 5, 9, 15, 31, 45, 53, 93],by decide,
    listBand_of_masks (masks := [42, 43, 64, 65, 49, 66, 67, 68, 69, 53, 128, 129, 73, 130, 131, 132, 133, 80, 134, 136, 137, 83, 138, 139, 140, 144, 145, 142, 146, 147, 148, 149, 93, 150, 152, 153, 98, 154, 155, 156, 157, 160, 161, 159, 162, 163, 164, 165, 112, 166, 256, 257, 115, 258, 259, 260, 261, 177, 262, 264, 265, 197, 266, 267, 268, 272, 273, 270, 274, 275, 276, 277, 206, 278, 280, 281, 213, 282, 283, 284, 285, 288, 289, 287, 290, 291, 292, 293, 223, 294, 296, 297, 229, 298, 299, 320, 321, 305, 322, 323, 324, 325, 309, 384, 385, 329, 386, 387, 388, 389, 336, 390, 392, 393, 339, 394, 395, 396, 400, 401, 398, 402, 403, 404, 405, 349, 406, 408, 409, 354, 410, 411, 412, 413, 416, 417, 415, 418, 419, 420, 421, 368, 422, 424, 425, 371, 426, 427, 448, 449, 433, 450, 451, 452, 453])
      (by decide) (by decide +kernel) (by decide)⟩

set_option maxRecDepth 7000 in
set_option maxHeartbeats 3000000 in
private def fiveSeed136 : SeedCoverage :=
  ⟨43,171,[1, 3, 5, 9, 15, 31, 45, 59, 93],by decide,
    listBand_of_masks (masks := [42, 43, 64, 65, 49, 66, 67, 68, 69, 53, 70, 72, 73, 57, 74, 75, 128, 129, 81, 130, 131, 132, 133, 85, 134, 136, 137, 89, 138, 139, 140, 144, 145, 142, 146, 147, 148, 149, 100, 150, 152, 153, 104, 154, 155, 156, 157, 160, 161, 159, 256, 257, 164, 258, 259, 260, 261, 169, 262, 264, 265, 192, 266, 267, 268, 272, 273, 270, 274, 275, 276, 277, 185, 278, 280, 281, 208, 282, 283, 284, 285, 288, 289, 287, 290, 291, 292, 293, 218, 294, 296, 297, 224, 298, 299, 320, 321, 305, 322, 323, 324, 325, 309, 326, 328, 329, 313, 330, 331, 384, 385, 337, 386, 387, 388, 389, 341, 390, 392, 393, 345, 394, 395, 396, 400, 401, 398, 402, 403])
      (by decide) (by decide +kernel) (by decide)⟩

set_option maxHeartbeats 3000000 in
private def fiveSeed137 : SeedCoverage :=
  ⟨88,166,[1, 3, 5, 9, 15, 31, 45, 61, 93],by decide,
    listBand_of_masks (masks := [154, 155, 156, 157, 160, 256, 257, 162, 258, 259, 260, 261, 166, 262, 264, 265, 170, 266, 267, 268, 272, 273, 270, 274, 275, 276, 277, 200, 278, 280, 281, 203, 282, 283, 284, 285, 288, 289, 287, 290, 291, 292, 293, 217, 294, 296, 297, 220, 298, 299, 320, 321, 305, 322, 323, 324, 325, 309, 326, 328, 329, 313, 330, 331, 332, 336, 384, 385, 338, 386, 387, 388, 389, 342, 390, 392, 393, 346, 394])
      (by decide) (by decide +kernel) (by decide)⟩

set_option maxHeartbeats 3000000 in
private def fiveSeed138 : SeedCoverage :=
  ⟨35,145,[1, 3, 5, 9, 15, 27, 37, 41, 45],by decide,
    listBand_of_masks (masks := [38, 40, 64, 65, 42, 66, 128, 129, 69, 130, 256, 257, 133, 258, 259, 260, 261, 80, 262, 264, 265, 144, 266, 267, 268, 272, 273, 270, 274, 275, 276, 277, 98, 278, 280, 281, 162, 288, 289, 284, 290, 291, 292, 293, 193, 294, 296, 320, 321, 298, 322, 384, 385, 325, 386, 387, 388, 389, 309, 390, 392, 393, 336, 394, 395, 396, 400, 401, 398, 402, 403, 404, 405, 226, 406, 408, 409, 354, 416, 417, 412, 418, 419, 420, 421, 240, 422, 424, 448, 449, 426, 450, 451, 452, 453, 430, 454, 456, 457, 437, 458, 459, 460, 464, 465, 462, 466, 467, 468, 469, 446])
      (by decide) (by decide +kernel) (by decide)⟩

set_option maxHeartbeats 3000000 in
private def fiveSeed139 : SeedCoverage :=
  ⟨35,100,[1, 3, 5, 9, 15, 27, 37, 43],by decide,
    listBand_of_masks (masks := [38, 40, 64, 65, 42, 66, 67, 68, 128, 129, 70, 130, 131, 132, 133, 75, 134, 136, 137, 78, 138, 139, 140, 144, 145, 142, 146, 147, 148, 149, 97, 150, 152, 153, 100, 160, 161, 156, 162, 163, 164, 165, 107, 166, 168, 192, 193, 170, 194, 195, 196, 197, 174, 198, 200, 201, 181, 202, 203, 204, 208, 209, 206, 210, 211, 212])
      (by decide) (by decide +kernel) (by decide)⟩

set_option maxRecDepth 7000 in
set_option maxHeartbeats 3000000 in
private def fiveSeed140 : SeedCoverage :=
  ⟨119,353,[1, 3, 5, 9, 15, 37, 45, 47, 111, 141, 185],by decide,
    listBand_of_masks (masks := [262, 264, 265, 221, 266, 267, 268, 272, 273, 270, 274, 275, 276, 277, 227, 278, 280, 281, 230, 282, 283, 284, 512, 513, 286, 514, 515, 516, 517, 288, 518, 520, 521, 291, 522, 523, 524, 528, 529, 526, 530, 531, 532, 533, 388, 534, 536, 537, 392, 538, 539, 540, 541, 396, 542, 543, 398, 402, 403, 544, 545, 344, 546, 547, 548, 549, 1024, 1025, 577, 1026, 1027, 1028, 1029, 643, 1030, 1032, 1033, 646, 1034, 1035, 1036, 1040, 1041, 1038, 1042, 1043, 1044, 1045, 659, 1046, 1048, 1049, 662, 1050, 1051, 1052, 1053, 667, 1054, 1055, 607, 670, 671, 1056, 1057, 609, 1058, 1059, 1060, 1061, 675, 1088, 1089, 1152, 1153, 1091, 1154, 1155, 1156, 1157, 1096, 1158, 1160, 1161, 1099, 1162, 1163, 1164, 1168, 1169, 1166, 1170, 1171, 1172, 1173, 1112, 1174, 1176, 1177, 1115, 1178, 1179, 1180, 1181, 1119, 1182, 1183, 780, 1120, 1121, 1184, 1185, 1123, 1186, 1187, 1188, 1189, 1128, 1216, 1217, 1193, 1218, 1219, 1220, 1221, 1200, 1222, 1224, 1225, 1203, 1226, 1227, 1228, 1232, 1233, 1230, 1234, 1280, 1281, 1237, 1282, 1283, 1284, 1285, 899, 1286, 1288, 1289, 1245, 1290, 1291, 1292, 1296, 1297, 1294, 1298, 1299, 1300, 1301, 1251, 1302, 1304, 1305, 1254, 1306, 1307, 1308, 1536, 1537, 1310, 1538, 1539, 1540, 1541, 1312, 1542, 1544, 1545, 1315, 1546, 1547, 1548, 1552, 1553, 1550, 1554, 1555, 1556, 1557, 1412, 1558, 1560, 1561, 1416, 1562])
      (by decide) (by decide +kernel) (by decide)⟩

set_option maxHeartbeats 3000000 in
private def fiveSeed141 : SeedCoverage :=
  ⟨35,138,[1, 3, 5, 9, 15, 27, 37, 45, 53],by decide,
    listBand_of_masks (masks := [38, 40, 64, 65, 42, 66, 67, 68, 69, 46, 128, 129, 73, 130, 131, 132, 133, 80, 256, 257, 137, 258, 259, 260, 261, 144, 262, 264, 265, 147, 266, 267, 268, 272, 273, 270, 274, 275, 276, 277, 162, 278, 280, 281, 112, 288, 289, 284, 290, 291, 292, 293, 196, 294, 296, 320, 321, 298, 322, 323, 324, 325, 302, 384, 385, 329, 386, 387, 388, 389, 336, 390, 392, 393, 339, 394, 395, 396, 400, 401, 398, 402, 403, 404, 405, 354, 406, 408, 409, 240, 416, 417, 412, 418, 419, 420, 421, 368, 422, 424, 448, 449, 426, 450])
      (by decide) (by decide +kernel) (by decide)⟩

set_option maxHeartbeats 3000000 in
private def fiveSeed142 : SeedCoverage :=
  ⟨39,153,[1, 3, 5, 9, 15, 27, 41, 43, 45, 123],by decide,
    listBand_of_masks (masks := [42, 43, 64, 65, 128, 129, 256, 257, 131, 258, 259, 260, 261, 136, 262, 264, 265, 139, 266, 267, 268, 272, 273, 270, 274, 275, 276, 277, 152, 278, 280, 281, 161, 288, 289, 284, 290, 291, 292, 293, 168, 294, 296, 297, 171, 298, 299, 320, 321, 384, 385, 323, 386, 387, 388, 389, 328, 390, 392, 393, 331, 394, 395, 396, 400, 401, 398, 402, 403, 404, 405, 344, 406, 408, 409, 353, 416, 417, 412, 418, 419, 420, 421, 360, 512, 513, 425, 514, 515, 516, 517, 449, 518, 520, 521, 452, 522, 523, 524, 528, 529, 526, 530, 531, 532, 533, 465, 534, 536, 537, 468, 544, 545, 540, 546])
      (by decide) (by decide +kernel) (by decide)⟩

set_option maxHeartbeats 3000000 in
private def fiveSeed143 : SeedCoverage :=
  ⟨39,138,[1, 3, 5, 9, 15, 27, 41, 45, 47],by decide,
    listBand_of_masks (masks := [42, 43, 64, 65, 49, 66, 128, 129, 256, 257, 131, 258, 259, 260, 261, 136, 262, 264, 265, 139, 266, 267, 268, 272, 273, 270, 274, 275, 276, 277, 152, 278, 280, 281, 161, 288, 289, 284, 290, 291, 292, 293, 168, 294, 296, 297, 171, 298, 299, 320, 321, 305, 322, 384, 385, 325, 386, 387, 388, 389, 313, 390, 392, 393, 336, 394, 395, 396, 400, 401, 398, 402, 403, 404, 405, 225, 406, 408, 409, 354, 416, 417, 412, 418, 419, 420, 421, 235, 422, 424, 425, 368, 426, 427, 448, 449, 433, 450, 451, 452])
      (by decide) (by decide +kernel) (by decide)⟩

set_option maxRecDepth 7000 in
set_option maxHeartbeats 3000000 in
private def fiveSeed144 : SeedCoverage :=
  ⟨132,366,[1, 3, 5, 9, 15, 43, 45, 47, 129, 141, 215],by decide,
    listBand_of_masks (masks := [258, 259, 260, 261, 225, 262, 264, 265, 228, 512, 513, 268, 514, 515, 516, 517, 275, 518, 520, 521, 278, 522, 523, 524, 528, 529, 526, 530, 531, 532, 533, 251, 534, 536, 537, 254, 538, 539, 540, 541, 288, 542, 543, 321, 384, 385, 323, 386, 387, 388, 389, 328, 544, 545, 576, 577, 640, 641, 579, 642, 643, 644, 645, 584, 646, 648, 649, 587, 650, 651, 652, 656, 657, 654, 658, 659, 660, 661, 600, 662, 664, 665, 603, 1024, 1025, 668, 1026, 1027, 1028, 1029, 449, 1030, 1032, 1033, 452, 1034, 1035, 1036, 1040, 1041, 1038, 1042, 1043, 1044, 1045, 707, 1046, 1048, 1049, 710, 1050, 1051, 1052, 1053, 715, 1054, 1055, 721, 718, 722, 723, 724, 725, 696, 726, 728, 1056, 1057, 1088, 1089, 1152, 1153, 1091, 1154, 1155, 1156, 1157, 1096, 1158, 1160, 1161, 1099, 1162, 1163, 1164, 1168, 1169, 1166, 1170, 1171, 1172, 1173, 1112, 1174, 1176, 1177, 1115, 1178, 1179, 1180, 1181, 1119, 1182, 1183, 756, 794, 795, 796, 797, 761, 798, 1120, 1121, 1184, 1185, 1216, 1217, 1187, 1218, 1219, 1220, 1221, 1192, 1222, 1224, 1225, 1195, 1226, 1227, 1228, 1232, 1233, 1230, 1234, 1235, 1236, 1237, 1208, 1238, 1240, 1241, 1211, 1242, 1243, 1244, 1245, 1215, 1246, 1247, 920, 921, 859, 1280, 1281, 924, 1282, 1283, 1284, 1285, 1249, 1286, 1288, 1289, 1252, 1536, 1537, 1292, 1538, 1539, 1540, 1541, 1299, 1542, 1544, 1545])
      (by decide) (by decide +kernel) (by decide)⟩

private def fiveSeed145 : SeedCoverage :=
  ⟨7,19,[1, 3, 7, 9, 11],by decide,
    listBand_of_masks (masks := [4, 5, 8, 9, 16, 17, 11, 18, 19, 12, 13, 20, 21])
      (by decide) (by decide +kernel) (by decide)⟩

private def fiveSeed146 : SeedCoverage :=
  ⟨7,23,[1, 3, 7, 9, 11],by decide,
    listBand_of_masks (masks := [4, 5, 8, 9, 16, 17, 11, 18, 19, 12, 13, 20, 21, 24, 25, 23, 26])
      (by decide) (by decide +kernel) (by decide)⟩

private def fiveSeed147 : SeedCoverage :=
  ⟨7,39,[1, 3, 7, 9, 11, 19, 21],by decide,
    listBand_of_masks (masks := [4, 5, 8, 9, 16, 17, 11, 18, 19, 12, 13, 20, 32, 33, 64, 65, 35, 66, 67, 36, 37, 68, 69, 72, 73, 80, 81, 75, 82, 83, 76, 77, 84])
      (by decide) (by decide +kernel) (by decide)⟩

private def fiveSeed148 : SeedCoverage :=
  ⟨7,33,[1, 3, 7, 9, 11, 19, 21],by decide,
    listBand_of_masks (masks := [4, 5, 8, 9, 16, 17, 11, 18, 19, 12, 13, 20, 32, 33, 64, 65, 35, 66, 67, 36, 37, 68, 69, 72, 73, 80, 81])
      (by decide) (by decide +kernel) (by decide)⟩

private def fiveSeed149 : SeedCoverage :=
  ⟨7,39,[1, 3, 7, 9, 11, 21, 23],by decide,
    listBand_of_masks (masks := [4, 5, 8, 9, 16, 17, 11, 18, 19, 12, 13, 20, 21, 24, 32, 33, 64, 65, 35, 66, 67, 36, 37, 68, 69, 72, 73, 80, 81, 75, 82, 83, 76])
      (by decide) (by decide +kernel) (by decide)⟩

private def fiveSeed150 : SeedCoverage :=
  ⟨7,33,[1, 3, 7, 9, 11, 21, 23],by decide,
    listBand_of_masks (masks := [4, 5, 8, 9, 16, 17, 11, 18, 19, 12, 13, 20, 21, 24, 32, 33, 64, 65, 35, 66, 67, 36, 37, 68, 69, 72, 73])
      (by decide) (by decide +kernel) (by decide)⟩

set_option maxHeartbeats 3000000 in
private def fiveSeed151 : SeedCoverage :=
  ⟨27,103,[1, 3, 7, 9, 11, 21, 29, 33, 63],by decide,
    listBand_of_masks (masks := [28, 36, 64, 65, 41, 66, 128, 129, 50, 130, 131, 72, 73, 132, 133, 136, 137, 144, 145, 139, 146, 147, 140, 141, 148, 149, 152, 160, 161, 154, 162, 163, 104, 156, 164, 192, 256, 257, 194, 258, 259, 178, 196, 260, 261, 264, 265, 272, 273, 267, 274, 275, 268, 269, 276, 277, 280, 288, 289, 282, 290, 291, 220, 284, 292, 320, 321, 297, 322, 384, 385, 306, 386, 387, 328, 329, 388])
      (by decide) (by decide +kernel) (by decide)⟩

set_option maxHeartbeats 3000000 in
private def fiveSeed152 : SeedCoverage :=
  ⟨27,89,[1, 3, 7, 9, 11, 21, 31, 33],by decide,
    listBand_of_masks (masks := [28, 36, 37, 40, 64, 65, 128, 129, 67, 130, 131, 68, 69, 132, 133, 136, 137, 144, 145, 139, 146, 147, 140, 141, 148, 149, 152, 160, 161, 154, 162, 163, 100, 156, 164, 165, 168, 192, 193, 177, 194, 195, 179, 172, 196, 197, 200, 201, 208, 209, 203, 210, 211, 204, 205, 212, 213, 216, 224, 225, 218, 226, 227])
      (by decide) (by decide +kernel) (by decide)⟩

set_option maxHeartbeats 3000000 in
private def fiveSeed153 : SeedCoverage :=
  ⟨27,89,[1, 3, 7, 9, 11, 21, 33, 37],by decide,
    listBand_of_masks (masks := [28, 36, 37, 40, 41, 48, 64, 65, 50, 66, 128, 129, 52, 130, 131, 72, 73, 132, 133, 136, 137, 144, 145, 139, 146, 147, 140, 141, 148, 149, 152, 160, 161, 154, 162, 163, 104, 156, 164, 165, 168, 169, 176, 192, 193, 178, 194, 195, 173, 180, 196, 197, 200, 201, 208, 209, 203, 210, 211, 204, 205, 212, 213])
      (by decide) (by decide +kernel) (by decide)⟩

set_option maxHeartbeats 3000000 in
private def fiveSeed154 : SeedCoverage :=
  ⟨27,89,[1, 3, 7, 9, 11, 21, 33, 41],by decide,
    listBand_of_masks (masks := [28, 36, 37, 40, 41, 48, 64, 65, 50, 66, 67, 45, 52, 68, 128, 129, 73, 130, 131, 75, 82, 132, 133, 136, 137, 144, 145, 139, 146, 147, 140, 141, 148, 149, 152, 160, 161, 154, 162, 163, 107, 156, 164, 165, 168, 169, 176, 192, 193, 178, 194, 195, 173, 180, 196, 197, 200, 201, 208, 209, 203, 210, 211])
      (by decide) (by decide +kernel) (by decide)⟩

set_option maxHeartbeats 3000000 in
private def fiveSeed155 : SeedCoverage :=
  ⟨27,89,[1, 3, 7, 9, 11, 21, 33, 43],by decide,
    listBand_of_masks (masks := [28, 36, 37, 40, 41, 48, 64, 65, 50, 66, 67, 45, 52, 68, 69, 72, 128, 129, 81, 130, 131, 83, 76, 132, 133, 136, 137, 144, 145, 139, 146, 147, 140, 141, 148, 149, 152, 160, 161, 154, 162, 163, 115, 156, 164, 165, 168, 169, 176, 192, 193, 178, 194, 195, 173, 180, 196, 197, 200, 201, 208, 209, 203])
      (by decide) (by decide +kernel) (by decide)⟩

set_option maxHeartbeats 3000000 in
private def fiveSeed156 : SeedCoverage :=
  ⟨27,89,[1, 3, 7, 9, 11, 21, 33, 47],by decide,
    listBand_of_masks (masks := [28, 36, 37, 40, 41, 48, 64, 65, 50, 66, 67, 45, 52, 68, 69, 72, 73, 80, 81, 75, 128, 129, 76, 130, 131, 85, 88, 132, 133, 136, 137, 144, 145, 139, 146, 147, 140, 141, 148, 149, 152, 160, 161, 154, 162, 163, 117, 156, 164, 165, 168, 169, 176, 192, 193, 178, 194, 195, 173, 180, 196, 197, 200])
      (by decide) (by decide +kernel) (by decide)⟩

private def fiveSeed157 : SeedCoverage :=
  ⟨16,50,[1, 3, 7, 9, 13, 17, 21],by decide,
    listBand_of_masks (masks := [18, 32, 33, 14, 34, 64, 65, 25, 66, 67, 40, 41, 68, 69, 72, 73, 71, 74, 80, 81, 46, 82, 96, 97, 78, 98, 99, 88, 89, 100, 101, 104, 105, 103, 106])
      (by decide) (by decide +kernel) (by decide)⟩

private def fiveSeed158 : SeedCoverage :=
  ⟨16,42,[1, 3, 7, 9, 13, 17, 21],by decide,
    listBand_of_masks (masks := [18, 32, 33, 14, 34, 64, 65, 25, 66, 67, 40, 41, 68, 69, 72, 73, 71, 74, 80, 81, 46, 82, 96, 97, 78, 98, 99])
      (by decide) (by decide +kernel) (by decide)⟩

set_option maxHeartbeats 3000000 in
private def fiveSeed159 : SeedCoverage :=
  ⟨19,75,[1, 3, 7, 9, 13, 19, 21, 39],by decide,
    listBand_of_masks (masks := [32, 33, 64, 65, 35, 66, 67, 36, 37, 68, 69, 72, 73, 71, 74, 80, 81, 51, 82, 83, 128, 129, 97, 130, 131, 99, 87, 132, 133, 136, 137, 135, 138, 144, 145, 113, 146, 147, 115, 160, 161, 192, 193, 163, 194, 195, 164, 165, 196, 197, 200, 201, 199, 202, 208, 209, 179])
      (by decide) (by decide +kernel) (by decide)⟩

private def fiveSeed160 : SeedCoverage :=
  ⟨19,45,[1, 3, 7, 9, 13, 19, 21],by decide,
    listBand_of_masks (masks := [32, 33, 64, 65, 35, 66, 67, 36, 37, 68, 69, 72, 73, 71, 74, 80, 81, 51, 82, 83, 52, 96, 97, 85, 98, 99, 87])
      (by decide) (by decide +kernel) (by decide)⟩

set_option maxRecDepth 7000 in
set_option maxHeartbeats 3000000 in
private def fiveSeed161 : SeedCoverage :=
  ⟨250,732,[1, 3, 7, 13, 21, 23, 39, 69, 91, 161, 273, 299],by decide,
    listBand_of_masks (masks := [652, 656, 768, 769, 673, 770, 771, 675, 660, 772, 773, 677, 774, 775, 679, 776, 777, 681, 778, 779, 705, 668, 780, 1024, 1025, 800, 1026, 1027, 802, 803, 1028, 1029, 804, 1030, 1031, 806, 1032, 1033, 808, 1034, 1035, 832, 833, 1036, 1040, 1041, 1056, 1057, 1043, 2048, 2049, 1044, 2050, 2051, 1061, 1047, 2052, 2053, 1049, 2054, 2055, 1051, 2056, 2057, 1052, 2058, 2059, 1072, 1073, 2060, 2064, 2065, 2080, 2081, 2067, 2082, 2083, 2068, 2069, 2084, 2085, 2071, 2086, 2087, 2073, 2088, 2089, 2075, 2112, 2113, 2076, 2114, 2115, 2096, 2097, 2116, 2117, 2099, 2118, 2119, 2100, 2120, 2121, 2102, 2122, 2123, 2104, 2105, 2124, 2128, 2129, 2144, 2145, 2131, 2146, 2147, 2132, 2133, 2176, 2177, 2135, 2178, 2179, 2137, 2152, 2180, 2181, 2154, 2182, 2183, 2141, 2184, 2185, 2161, 2186, 2187, 2163, 1312, 2188, 2192, 2304, 2305, 2209, 2306, 2307, 2211, 2196, 2308, 2309, 2213, 2310, 2311, 2215, 2312, 2313, 2217, 2314, 2315, 2241, 2204, 2316, 2320, 2321, 2336, 2337, 2323, 2338, 2339, 2324, 2325, 2340, 2341, 2327, 2342, 2343, 2329, 2344, 2345, 2331, 2368, 2369, 2332, 2370, 2371, 2352, 2353, 2372, 2373, 2355, 2374, 2375, 2356, 2376, 2377, 2358, 2378, 2379, 2360, 2361, 2380, 2384, 2385, 2400, 2401, 2387, 2402, 2403, 2388, 2389, 2432, 2560, 2561, 2434, 2562, 2563, 2408, 2436, 2564, 2565, 2438, 2566, 2567, 2440, 2568, 2569, 2442, 2570, 2571, 1584, 2444, 2572, 2576, 2577, 2592, 2593, 2579, 2594, 2595, 2580, 2581, 2596, 2597, 2583, 2598, 2599, 2585, 2600, 2601, 2587, 2624, 2625, 2588, 2626, 2627, 2608, 2609, 2628, 2629, 2611, 2630, 2631, 2612, 2632, 2633, 2614, 2634, 2635, 2616, 2617, 2636, 2640, 2641, 2656, 2657, 2643, 2658, 2659, 2644, 2645, 2688, 2689, 2647, 2690, 2691, 2649, 2664, 2692, 2693, 2666, 2694, 2695, 2653, 2696, 2697, 2673, 2698, 2699, 2675, 1824, 2700, 2704, 2816, 2817, 2721, 2818, 2819, 2723, 2708, 2820, 2821, 2725, 2822, 2823, 2727, 2824, 2825, 2729, 2826, 2827, 2753, 2716, 2828, 3072, 3073, 2848, 3074, 3075, 2850, 2851, 3076, 3077, 2852, 3078, 3079, 2854, 3080, 3081, 2856, 3082, 3083, 2880, 2881, 3084, 3088, 3089, 3104, 3105, 3091, 3106, 3107, 3092, 3093, 3108, 3109, 3095, 3110, 3111, 3097, 3112, 3113, 3099, 3136, 3137, 3100, 3138, 3139, 3120, 3121, 3140, 3141, 3123, 3142, 3143, 3124, 3144, 3145, 3126, 3146, 3147, 3128, 3129, 3148, 3152, 3153, 3168, 3169, 3155, 3170, 3171, 3156, 3157, 3200, 3201, 3159, 3202, 3203, 3161, 3176, 3204, 3205, 3178, 3206, 3207, 3165, 3208, 3209, 3185, 3210, 3211, 3187, 3009, 3212, 3216, 3328, 3329, 3233, 3330, 3331, 3235, 3220, 3332, 3333, 3237, 3334, 3335, 3239, 3336, 3337, 3241, 3338, 3339, 3265, 3228, 3340, 3344, 3345, 3360, 3361, 3347, 3362, 3363, 3348, 3349, 3364, 3365, 3351, 3366, 3367, 3353, 3368, 3369, 3355, 3392, 3393, 3356, 3394, 3395, 3376, 3377, 3396, 3397, 3379, 3398, 3399, 3380, 3400, 3401, 3382, 3402, 3403, 3384, 3385, 3404, 3408, 3409, 3424, 3425, 3411, 3426, 3427, 3412, 3413, 3456])
      (by decide) (by decide +kernel) (by decide)⟩

set_option maxHeartbeats 3000000 in
private def fiveSeed162 : SeedCoverage :=
  ⟨28,90,[1, 3, 7, 9, 13, 21, 29, 39],by decide,
    listBand_of_masks (masks := [36, 64, 65, 41, 66, 67, 48, 49, 68, 69, 72, 128, 129, 74, 130, 131, 57, 82, 132, 133, 136, 137, 135, 138, 144, 145, 99, 146, 147, 100, 142, 148, 160, 161, 153, 162, 163, 155, 114, 164, 192, 193, 169, 194, 195, 176, 177, 196, 197, 200, 201, 199, 202, 208, 209, 185, 210, 211, 187, 206, 212, 224, 225])
      (by decide) (by decide +kernel) (by decide)⟩

set_option maxHeartbeats 3000000 in
private def fiveSeed163 : SeedCoverage :=
  ⟨37,127,[1, 3, 7, 9, 13, 21, 31, 39, 63],by decide,
    listBand_of_masks (masks := [50, 68, 128, 129, 73, 130, 131, 80, 81, 132, 133, 136, 137, 135, 138, 144, 145, 89, 146, 147, 91, 142, 148, 160, 161, 153, 256, 257, 155, 258, 259, 165, 168, 260, 261, 264, 265, 263, 266, 272, 273, 197, 274, 275, 199, 270, 276, 288, 289, 281, 290, 291, 283, 212, 292, 293, 296, 320, 321, 298, 322, 323, 229, 306, 324, 384, 385, 329, 386, 387, 336, 337, 388, 389, 392, 393, 391, 394, 400, 401, 345, 402, 403, 347, 398, 404, 416, 417, 409, 418, 419])
      (by decide) (by decide +kernel) (by decide)⟩

set_option maxHeartbeats 3000000 in
private def fiveSeed164 : SeedCoverage :=
  ⟨16,72,[1, 3, 7, 9, 17, 19, 21, 51],by decide,
    listBand_of_masks (masks := [12, 16, 17, 32, 33, 64, 65, 35, 66, 67, 36, 37, 68, 69, 72, 73, 71, 74, 75, 44, 48, 76, 80, 81, 96, 97, 83, 98, 99, 84, 85, 100, 101, 104, 105, 128, 129, 107, 130, 131, 108, 112, 132, 133, 136, 137, 135, 138, 139, 117, 120, 140, 144, 145, 160, 161, 192])
      (by decide) (by decide +kernel) (by decide)⟩

set_option maxHeartbeats 3000000 in
private def fiveSeed165 : SeedCoverage :=
  ⟨16,84,[1, 3, 7, 9, 17, 21, 23, 51, 63],by decide,
    listBand_of_masks (masks := [12, 16, 17, 14, 18, 32, 33, 64, 65, 35, 66, 67, 36, 37, 68, 69, 72, 73, 71, 74, 75, 44, 48, 76, 80, 81, 78, 82, 96, 97, 53, 98, 99, 88, 89, 128, 129, 104, 130, 131, 106, 107, 132, 133, 136, 137, 135, 256, 257, 115, 258, 259, 144, 145, 260, 261, 264, 265, 263, 266, 267, 194, 195, 268, 272, 273, 270, 274, 288])
      (by decide) (by decide +kernel) (by decide)⟩

set_option maxHeartbeats 3000000 in
private def fiveSeed166 : SeedCoverage :=
  ⟨19,81,[1, 3, 7, 9, 19, 21, 23, 57],by decide,
    listBand_of_masks (masks := [16, 17, 32, 33, 64, 65, 35, 66, 67, 36, 37, 68, 69, 72, 73, 71, 74, 75, 44, 45, 76, 77, 49, 80, 81, 96, 97, 83, 98, 99, 84, 85, 100, 101, 104, 105, 103, 106, 128, 129, 93, 130, 131, 95, 112, 132, 133, 136, 137, 135, 138, 139, 117, 120, 140, 141, 122, 144, 145, 160, 161, 192, 193])
      (by decide) (by decide +kernel) (by decide)⟩

set_option maxHeartbeats 3000000 in
private def fiveSeed167 : SeedCoverage :=
  ⟨36,86,[1, 3, 9, 11, 13, 17, 33, 39],by decide,
    listBand_of_masks (masks := [66, 67, 45, 128, 129, 56, 130, 131, 72, 73, 80, 81, 132, 133, 136, 137, 144, 145, 139, 146, 160, 161, 89, 162, 163, 148, 149, 152, 153, 164, 165, 168, 169, 176, 177, 171, 192, 193, 120, 194, 195, 173, 180, 181, 184, 196, 197, 200, 201, 208, 209])
      (by decide) (by decide +kernel) (by decide)⟩

end AbundantLayers

namespace PrimitiveAbundant

open Finset ArithmeticFunction

private def primeRatio (p e : ℕ) : ℚ :=
  ((p : ℚ) - ((p : ℚ) ^ e)⁻¹) / ((p : ℚ) - 1)

private def primeLimit (p : ℕ) : ℚ := (p : ℚ) / ((p : ℚ) - 1)

private theorem primeRatio_nonneg {p e : ℕ} (hp : 2 ≤ p) : 0 ≤ primeRatio p e := by
  have hp' : (2 : ℚ) ≤ p := by exact_mod_cast hp
  have hpow : (1 : ℚ) ≤ (p : ℚ) ^ e := one_le_pow₀ (by linarith)
  have hinv : ((p : ℚ) ^ e)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hpow
  exact div_nonneg (by linarith) (by linarith)

private theorem primeRatio_mono {p a b : ℕ} (hp : 2 ≤ p) (h : a ≤ b) :
    primeRatio p a ≤ primeRatio p b := by
  have hp' : (2 : ℚ) ≤ p := by exact_mod_cast hp
  have lePow : (p : ℚ) ^ a ≤ (p : ℚ) ^ b := pow_le_pow_right₀ (by linarith) h
  have hinv : ((p : ℚ) ^ b)⁻¹ ≤ ((p : ℚ) ^ a)⁻¹ :=
    (inv_le_inv₀ (by positivity) (by positivity)).mpr lePow
  exact div_le_div_of_nonneg_right (sub_le_sub_left hinv _) (by linarith)

private theorem primeRatio_lt_limit {p e : ℕ} (hp : 2 ≤ p) : primeRatio p e < primeLimit p := by
  have hp' : (2 : ℚ) ≤ p := by exact_mod_cast hp
  unfold primeRatio primeLimit
  exact div_lt_div_of_pos_right (sub_lt_self _ (by positivity)) (by linarith)

private theorem primeLimit_nonneg {p : ℕ} (hp : 2 ≤ p) : 0 ≤ primeLimit p := by
  have hp' : (2 : ℚ) ≤ p := by exact_mod_cast hp
  exact div_nonneg (by positivity) (by linarith)

private theorem primeLimit_antitone {p q : ℕ} (hp : 2 ≤ p) (hpq : p ≤ q) :
    primeLimit q ≤ primeLimit p := by
  have hp' : (2 : ℚ) ≤ p := by exact_mod_cast hp
  have hpq' : (p : ℚ) ≤ q := by exact_mod_cast hpq
  unfold primeLimit
  apply (div_le_div_iff₀ (by linarith) (by linarith)).mpr
  nlinarith

private theorem sigma_primeRatio {p e : ℕ} (hp : p.Prime) :
    (sigma 1 (p ^ e) : ℚ) / (p : ℚ) ^ e = primeRatio p e := by
  have hp' : (2 : ℚ) ≤ p := by exact_mod_cast hp.two_le
  have hp0 : (p : ℚ) ≠ 0 := by linarith
  have hp1 : (p : ℚ) - 1 ≠ 0 := by linarith
  have geo := geom_sum_mul (p : ℚ) (e + 1)
  rw [pow_succ] at geo
  rw [sigma_one_apply_prime_pow hp]
  push_cast
  unfold primeRatio
  field_simp
  linear_combination geo

private def primeValue (primes exponents : List ℕ) : ℕ :=
  (List.zipWith (· ^ ·) primes exponents).prod

private def valueRatio (primes exponents : List ℕ) : ℚ :=
  (List.zipWith primeRatio primes exponents).prod

private theorem primeValue_pos {primes : List ℕ} (valid : ∀ p ∈ primes, p.Prime)
    (exponents : List ℕ) : 0 < primeValue primes exponents := by
  induction primes generalizing exponents with
  | nil => simp [primeValue]
  | cons p rest ih =>
    cases exponents with
    | nil => simp [primeValue]
    | cons e other =>
      have hp := valid p (by simp)
      have restValid : ∀ q ∈ rest, Nat.Prime q := fun q h => valid q (by simp [h])
      exact Nat.mul_pos (pow_pos hp.pos _) (ih restValid _)

private theorem not_dvd_primeValue {p : ℕ} (hp : p.Prime) {primes : List ℕ}
    (valid : ∀ q ∈ primes, q.Prime) (notIn : p ∉ primes) (exponents : List ℕ) :
    ¬ p ∣ primeValue primes exponents := by
  induction primes generalizing exponents with
  | nil => simpa [primeValue] using hp.not_dvd_one
  | cons q rest ih =>
    cases exponents with
    | nil => simpa [primeValue] using hp.not_dvd_one
    | cons e other =>
      intro hd
      have restValid : ∀ r ∈ rest, Nat.Prime r := fun r h => valid r (by simp [h])
      rcases hp.dvd_mul.mp hd with first | remaining
      · have pq := (Nat.prime_dvd_prime_iff_eq hp (valid q (by simp))).mp (hp.dvd_of_dvd_pow first)
        exact notIn (by simp [pq])
      · exact ih restValid (fun h => notIn (by simp [h])) _ remaining

private theorem sigma_valueRatio {primes : List ℕ} (nodup : primes.Nodup)
    (valid : ∀ p ∈ primes, p.Prime) (exponents : List ℕ) :
    (sigma 1 (primeValue primes exponents) : ℚ) / (primeValue primes exponents : ℚ) =
      valueRatio primes exponents := by
  induction primes generalizing exponents with
  | nil => simp [primeValue, valueRatio]
  | cons p rest ih =>
    cases exponents with
    | nil => simp [primeValue, valueRatio]
    | cons e other =>
      have hp := valid p (by simp)
      obtain ⟨notIn, restNodup⟩ := List.nodup_cons.mp nodup
      have restValid : ∀ q ∈ rest, Nat.Prime q := fun q h => valid q (by simp [h])
      have co : (p ^ e).Coprime (primeValue rest other) :=
        (hp.coprime_iff_not_dvd.mpr (not_dvd_primeValue hp restValid notIn other)).pow_left _
      change (sigma 1 (p ^ e * primeValue rest other) : ℚ) /
          ((p ^ e * primeValue rest other : ℕ) : ℚ) =
        primeRatio p e * valueRatio rest other
      rw [isMultiplicative_sigma.map_mul_of_coprime co, Nat.cast_mul, Nat.cast_mul, Nat.cast_pow,
        ← div_mul_div_comm, sigma_primeRatio hp, ih restNodup restValid]

private def Abundant (n : ℕ) : Prop := n < ∑ d ∈ n.properDivisors, d

private def HasHalfSum (n : ℕ) : Prop :=
  ∃ s ⊆ n.divisors, ∑ d ∈ s, d = (n + 1) / 2

private theorem abundance_ratio_iff {primes : List ℕ} (nodup : primes.Nodup)
    (valid : ∀ p ∈ primes, p.Prime) (es : List ℕ) :
    Abundant (primeValue primes es) ↔ 2 < valueRatio primes es := by
  have valuePositive := primeValue_pos valid es
  have ratio := sigma_valueRatio nodup valid es
  rw [← ratio, lt_div_iff₀ (by exact_mod_cast valuePositive)]
  norm_cast
  rw [sigma_one_apply, Nat.sum_divisors_eq_sum_properDivisors_add_self]
  unfold Abundant
  omega

private theorem fitDvd {primes small large : List ℕ}
    (fits : List.Forall₂ (· ≤ ·) small large) :
    primeValue primes small ∣ primeValue primes large := by
  induction fits generalizing primes with
  | nil => simp [primeValue]
  | cons compare _ ih =>
    cases primes with
    | nil => simp [primeValue]
    | cons p ps =>
      exact Nat.mul_dvd_mul (pow_dvd_pow p compare) ih

private theorem eq_of_abundant_dvd {n m : ℕ} (positive : 0 < n)
    (primitive : ∀ d ∈ n.properDivisors, ¬ Abundant d) (divides : m ∣ n)
    (abundant : Abundant m) : n = m := by
  have le := Nat.le_of_dvd positive divides
  by_contra different
  exact primitive m (Nat.mem_properDivisors.mpr ⟨divides, by omega⟩) abundant

private theorem halfSum_of_list {n : ℕ} (positive : n ≠ 0) (ds : List ℕ)
    (distinct : ds.Nodup) (divides : ∀ d ∈ ds, d ∣ n)
    (total : ds.sum = (n + 1) / 2) : HasHalfSum n := by
  refine ⟨ds.toFinset, ?_, ?_⟩
  · intro d member
    exact Nat.mem_divisors.mpr ⟨divides d (List.mem_toFinset.mp member), positive⟩
  · rw [List.sum_toFinset _ distinct]
    simpa using total

private abbrev ExpRange := ℕ × Option ℕ

private def Within (e : ℕ) (bounds : ExpRange) : Prop :=
  bounds.1 ≤ e ∧ ∀ top ∈ bounds.2, e ≤ top

private abbrev Fits (es : List ℕ) (bounds : List ExpRange) : Prop :=
  List.Forall₂ Within es bounds

private def capRatio (p : ℕ) (bounds : ExpRange) : ℚ :=
  bounds.2.elim (primeLimit p) (primeRatio p)

private def upperRatio (primes : List ℕ) (bounds : List ExpRange) : ℚ :=
  (List.zipWith capRatio primes bounds).prod

private theorem valueRatio_nonneg {primes es : List ℕ} (good : ∀ p ∈ primes, 2 ≤ p) :
    0 ≤ valueRatio primes es := by
  induction primes generalizing es with
  | nil => simp [valueRatio]
  | cons p ps ih =>
    cases es with
    | nil => simp [valueRatio]
    | cons e es =>
      exact mul_nonneg (primeRatio_nonneg (good p (by simp)))
        (ih (fun q h => good q (by simp [h])))

private theorem valueRatio_le {primes es : List ℕ} {bounds : List ExpRange}
    (good : ∀ p ∈ primes, 2 ≤ p) (fits : Fits es bounds) :
    valueRatio primes es ≤ upperRatio primes bounds := by
  induction fits generalizing primes with
  | nil => simp [valueRatio, upperRatio]
  | @cons e bound es bounds inRange associated ih =>
    cases primes with
    | nil => simp [valueRatio, upperRatio]
    | cons p ps =>
      have hp := good p (by simp)
      have restGood : ∀ q ∈ ps, 2 ≤ q := fun q h => good q (by simp [h])
      have upper : primeRatio p e ≤ capRatio p bound := by
        cases equation : bound.2 with
        | none => exact (primeRatio_lt_limit hp).le.trans_eq (by simp [capRatio, equation])
        | some top =>
          have ht := inRange.2 top (by simp [equation])
          simpa [capRatio, equation] using primeRatio_mono hp ht
      exact mul_le_mul upper (ih restGood) (valueRatio_nonneg restGood)
        ((primeRatio_nonneg hp).trans upper)

private theorem within_up {e cut : ℕ} {bounds : ExpRange} (member : Within e bounds)
    (leCut : e ≤ cut) :
    Within e (bounds.1, some (min cut (bounds.2.getD cut))) := by
  refine ⟨member.1, ?_⟩
  intro top h
  simp only [Option.mem_some_iff] at h
  subst top
  apply le_min leCut
  cases k : bounds.2 with
  | none => simpa [k] using leCut
  | some high => simpa [k] using member.2 high (by simp [k])

private theorem within_down {e cut : ℕ} {bounds : ExpRange} (member : Within e bounds)
    (above : cut < e) : Within e (max (cut + 1) bounds.1, bounds.2) :=
  ⟨max_le above member.1, member.2⟩

private theorem fits_modify {es : List ℕ} {bounds : List ExpRange} (fits : Fits es bounds)
    (i : ℕ) (change : ExpRange → ExpRange)
    (preserve : ∀ bound, Within (es[i]?.getD 0) bound → Within (es[i]?.getD 0) (change bound)) :
    Fits es (bounds.modify i change) := by
  induction fits generalizing i with
  | nil => simp
  | @cons e bound es bounds member remaining ih =>
    cases i with
    | zero => exact .cons (preserve bound member) remaining
    | succ i => exact .cons member (ih i (by simpa using preserve))

private theorem fits_lower {es : List ℕ} {bounds : List ExpRange} (fits : Fits es bounds) :
    List.Forall₂ (· ≤ ·) (bounds.map Prod.fst) es := by
  induction fits with
  | nil => exact .nil
  | cons member _ ih => exact .cons member.1 ih

private def initialRanges (ps : List ℕ) : List ExpRange := ps.map (fun _ => (1, none))

private theorem fits_initial {ps es : List ℕ} (length : es.length = ps.length)
    (positive : ∀ e ∈ es, 0 < e) : Fits es (initialRanges ps) := by
  induction ps generalizing es with
  | nil =>
    have empty : es = [] := List.length_eq_zero_iff.mp length
    subst es
    exact .nil
  | cons p ps ih =>
    cases es with
    | nil => simp at length
    | cons e es =>
      apply List.Forall₂.cons
      · exact ⟨positive e (by simp), by simp⟩
      · exact ih (by simpa using length) (fun j hj => positive j (by simp [hj]))

private inductive RangeTree where
  | leaf (index : ℕ)
  | split (index cut : ℕ) (left right : RangeTree)

private def boundsBelow (bounds : List ExpRange) (i cut : ℕ) : List ExpRange :=
  bounds.modify i (fun bound => (bound.1, some (min cut (bound.2.getD cut))))

private def boundsAbove (bounds : List ExpRange) (i cut : ℕ) : List ExpRange :=
  bounds.modify i (fun bound => (max (cut + 1) bound.1, bound.2))

private def checkRanges (check : ℕ → List ExpRange → Bool) (bounds : List ExpRange) :
    RangeTree → Bool
  | .leaf i => check i bounds
  | .split i cut left right =>
      checkRanges check (boundsBelow bounds i cut) left &&
      checkRanges check (boundsAbove bounds i cut) right

private theorem checkRanges_sound {es : List ℕ} {check : ℕ → List ExpRange → Bool} {P : Prop}
    (leaf : ∀ i bounds, Fits es bounds → check i bounds = true → P)
    {tree : RangeTree} {bounds : List ExpRange} (fits : Fits es bounds)
    (verifies : checkRanges check bounds tree = true) : P := by
  induction tree generalizing bounds with
  | leaf i => exact leaf i bounds fits verifies
  | split i cut left right il ir =>
    rw [checkRanges, Bool.and_eq_true] at verifies
    by_cases h : es[i]?.getD 0 ≤ cut
    · exact il (fits_modify fits i _ fun _ member => within_up member h) verifies.1
    · exact ir (fits_modify fits i _ fun _ member => within_down member (Nat.lt_of_not_ge h)) verifies.2

private def coordinatesLE : List ℕ → List ℕ → Bool
  | [], [] => true
  | a :: as, b :: bs => decide (a ≤ b) && coordinatesLE as bs
  | _, _ => false

private theorem coordinatesLE_sound {as bs : List ℕ} (h : coordinatesLE as bs = true) :
    List.Forall₂ (· ≤ ·) as bs := by
  induction as generalizing bs with
  | nil =>
    cases bs with
    | nil => exact .nil
    | cons => contradiction
  | cons a as ih =>
    cases bs with
    | nil => contradiction
    | cons b bs =>
      simp only [coordinatesLE, Bool.and_eq_true, decide_eq_true_eq] at h
      exact .cons h.1 (ih h.2)

private theorem coordinates_trans {xs ys zs : List ℕ} (xy : List.Forall₂ (· ≤ ·) xs ys)
    (yz : List.Forall₂ (· ≤ ·) ys zs) : List.Forall₂ (· ≤ ·) xs zs := by
  apply List.forall₂_of_length_eq_of_get (xy.length_eq.trans yz.length_eq)
  intro i hx hz
  have hy : i < ys.length := xy.length_eq ▸ hx
  exact (xy.get hx hy).trans (yz.get hy hz)

private structure HalfWitness where
  exponents : List ℕ
  summands : List ℕ

private def checkWitness (ps : List ℕ) (row : HalfWitness) : Bool :=
  let n := primeValue ps row.exponents
  decide (2 < valueRatio ps row.exponents) &&
    decide row.summands.Nodup &&
    row.summands.all (fun d => decide (d ∣ n)) &&
    decide (row.summands.sum = (n + 1) / 2)

private def checkHalfLeaf (ps : List ℕ) (rows : List HalfWitness)
    (i : ℕ) (bounds : List ExpRange) : Bool :=
  match i with
  | 0 => decide (upperRatio ps bounds ≤ 2)
  | j+1 =>
    match rows[j]? with
    | none => false
    | some row => coordinatesLE row.exponents (bounds.map Prod.fst) && checkWitness ps row

private theorem checkHalfLeaf_sound {ps es : List ℕ} (nodup : ps.Nodup)
    (prime : ∀ p ∈ ps, p.Prime) (abund : Abundant (primeValue ps es))
    (prim : ∀ d ∈ (primeValue ps es).properDivisors, ¬ Abundant d)
    {rows : List HalfWitness} {i : ℕ} {bounds : List ExpRange} (fits : Fits es bounds)
    (checked : checkHalfLeaf ps rows i bounds = true) : HasHalfSum (primeValue ps es) := by
  cases i with
  | zero =>
    have upper := valueRatio_le (fun p hp => (prime p hp).two_le) fits
    have h := (abundance_ratio_iff nodup prime es).mp abund
    exact ((h.trans_le upper).not_ge (of_decide_eq_true checked)).elim
  | succ j =>
    cases found : rows[j]? with
    | none => simp [checkHalfLeaf, found] at checked
    | some row =>
      simp only [checkHalfLeaf, found, Bool.and_eq_true, checkWitness,
        decide_eq_true_eq, List.all_eq_true] at checked
      obtain ⟨sizes, ⟨⟨⟨abundance, distinct⟩, divides⟩, total⟩⟩ := checked
      have component := coordinates_trans (coordinatesLE_sound sizes) (fits_lower fits)
      have d := fitDvd (primes := ps) component
      have eq := eq_of_abundant_dvd (primeValue_pos prime es) prim d
        ((abundance_ratio_iff nodup prime row.exponents).mpr abundance)
      rw [eq]
      exact halfSum_of_list (primeValue_pos prime row.exponents).ne' row.summands distinct divides total

private theorem ratio_le_floors {ps es floors : List ℕ}
    (length : es.length = ps.length) (lower : List.Forall₂ (· ≤ ·) floors ps)
    (good : ∀ p ∈ floors, 2 ≤ p) :
    valueRatio ps es ≤ (floors.map primeLimit).prod := by
  induction lower generalizing es with
  | nil => simp [valueRatio]
  | @cons floor p floors ps leFloor restLower ih =>
    cases es with
    | nil => simp at length
    | cons e es =>
      have floorGood := good floor (by simp)
      have restGood : ∀ q ∈ floors, 2 ≤ q := fun q h => good q (by simp [h])
      have pGood (q) (hq : q ∈ ps) : 2 ≤ q := by
        obtain ⟨i, rfl⟩ := List.mem_iff_get.mp hq
        have h : i.val < floors.length := restLower.length_eq.symm ▸ i.isLt
        exact (restGood _ (List.get_mem _ _)).trans (restLower.get h i.isLt)
      have first : primeRatio p e ≤ primeLimit floor :=
        (primeRatio_lt_limit (floorGood.trans leFloor)).le.trans
          (primeLimit_antitone floorGood leFloor)
      exact mul_le_mul first (ih (by simpa using length) restGood) (valueRatio_nonneg pGood)
        (primeLimit_nonneg floorGood)

private theorem excludes_floors {ps es floors : List ℕ}
    (length : es.length = ps.length) (lower : List.Forall₂ (· ≤ ·) floors ps)
    (good : ∀ p ∈ floors, 2 ≤ p) (cap : (floors.map primeLimit).prod ≤ 2)
    (abundant : 2 < valueRatio ps es) : False :=
  abundant.not_ge ((ratio_le_floors length lower good).trans cap)

private theorem three_prime_bounds {p q r a b c : ℕ}
    (p3 : 3 ≤ p) (pOdd : p % 2 = 1) (qOdd : q % 2 = 1) (rOdd : r % 2 = 1)
    (pq : p < q) (qr : q < r) (ab : 2 < valueRatio [p,q,r] [a,b,c]) :
    p = 3 ∧ q = 5 ∧ r ≤ 16 := by
  have pEq : p = 3 := by
    by_contra ne
    exact excludes_floors (ps := [p,q,r]) (es := [a,b,c]) rfl (.cons (show 5 ≤ p by omega)
      (.cons (show 7 ≤ q by omega) (.cons (show 9 ≤ r by omega) .nil)))
      (by decide +kernel) (by decide +kernel) ab
  have qEq : q = 5 := by
    by_contra ne
    exact excludes_floors (ps := [p,q,r]) (es := [a,b,c]) rfl (.cons (show 3 ≤ p by omega)
      (.cons (show 7 ≤ q by omega) (.cons (show 9 ≤ r by omega) .nil)))
      (by decide +kernel) (by decide +kernel) ab
  refine ⟨pEq, qEq, ?_⟩
  by_contra! high
  exact excludes_floors (ps := [p,q,r]) (es := [a,b,c]) rfl (.cons (show 3 ≤ p by omega)
    (.cons (show 5 ≤ q by omega) (.cons (show 17 ≤ r by omega) .nil)))
    (by decide +kernel) (by decide +kernel) ab

private theorem four_prime_bounds {p q r s a b c d : ℕ}
    (p3 : 3 ≤ p) (pOdd : p % 2 = 1) (qOdd : q % 2 = 1)
    (rOdd : r % 2 = 1) (sOdd : s % 2 = 1)
    (pq : p < q) (qr : q < r) (rs : r < s) (qPrime : q.Prime)
    (ab : 2 < valueRatio [p,q,r,s] [a,b,c,d]) :
    p = 3 ∧ ((q = 5 ∧ r ≤ 30) ∨ (q = 7 ∧ r ≤ 16)) := by
  have pEq : p = 3 := by
    by_contra ne
    exact excludes_floors (ps := [p,q,r,s]) (es := [a,b,c,d]) rfl
      (.cons (show 5 ≤ p by omega) (.cons (show 7 ≤ q by omega)
      (.cons (show 9 ≤ r by omega) (.cons (show 11 ≤ s by omega) .nil))))
      (by decide +kernel) (by decide +kernel) ab
  have qBound : q ≤ 10 := by
    by_contra! high
    exact excludes_floors (ps := [p,q,r,s]) (es := [a,b,c,d]) rfl
      (.cons (show 3 ≤ p by omega) (.cons (show 11 ≤ q by omega)
      (.cons (show 13 ≤ r by omega) (.cons (show 15 ≤ s by omega) .nil))))
      (by decide +kernel) (by decide +kernel) ab
  have qNot9 : q ≠ 9 := by intro eq; subst q; exact (by decide : ¬ Nat.Prime 9) qPrime
  refine ⟨pEq, ?_⟩
  rcases (show q = 5 ∨ q = 7 by omega) with q5 | q7
  · refine Or.inl ⟨q5, ?_⟩
    by_contra! high
    exact excludes_floors (ps := [p,q,r,s]) (es := [a,b,c,d]) rfl
      (.cons (show 3 ≤ p by omega) (.cons (show 5 ≤ q by omega)
      (.cons (show 31 ≤ r by omega) (.cons (show 33 ≤ s by omega) .nil))))
      (by decide +kernel) (by decide +kernel) ab
  · refine Or.inr ⟨q7, ?_⟩
    by_contra! high
    exact excludes_floors (ps := [p,q,r,s]) (es := [a,b,c,d]) rfl
      (.cons (show 3 ≤ p by omega) (.cons (show 7 ≤ q by omega)
      (.cons (show 17 ≤ r by omega) (.cons (show 19 ≤ s by omega) .nil))))
      (by decide +kernel) (by decide +kernel) ab

private theorem zipWith_append_last {α β γ : Type*} (f : α → β → γ) {xs : List α} {ys : List β}
    (same : xs.length = ys.length) (x : α) (y : β) :
    List.zipWith f (xs ++ [x]) (ys ++ [y]) = List.zipWith f xs ys ++ [f x y] := by
  induction xs generalizing ys with
  | nil => cases ys <;> simp_all
  | cons w xs ih =>
    cases ys with
    | nil => simp at same
    | cons z ys => simp [ih (by simpa using same)]

private theorem append_primeValue {ps es : List ℕ} (length : ps.length = es.length)
    (p e : ℕ) : primeValue (ps ++ [p]) (es ++ [e]) = primeValue ps es * p ^ e := by
  simp [primeValue, zipWith_append_last _ length]

private theorem append_valueRatio {ps es : List ℕ} (length : ps.length = es.length)
    (p e : ℕ) : valueRatio (ps ++ [p]) (es ++ [e]) = valueRatio ps es * primeRatio p e := by
  simp [valueRatio, zipWith_append_last _ length]

private def checkPrefixLeaf (ps : List ℕ) (limit : ℕ) (i : ℕ) (bounds : List ExpRange) : Bool :=
  if i = 0 then decide (upperRatio ps bounds * primeLimit (limit + 1) ≤ 2)
  else decide (2 < valueRatio ps (bounds.map Prod.fst))

private theorem lastPrime_le {ps es : List ℕ} (nodup : ps.Nodup)
    (primes : ∀ p ∈ ps, p.Prime) (length : ps.length = es.length)
    (esPositive : ∀ e ∈ es, 0 < e) {p e limit : ℕ}
    (hp : p.Prime) (he : 0 < e) (limitPos : 1 ≤ limit)
    (abundant : 2 < valueRatio (ps ++ [p]) (es ++ [e]))
    (primitive : ∀ d ∈ (primeValue (ps ++ [p]) (es ++ [e])).properDivisors, ¬ Abundant d)
    {tree : RangeTree} (checked : checkRanges (checkPrefixLeaf ps limit) (initialRanges ps) tree = true) :
    p ≤ limit := by
  by_contra! high
  refine checkRanges_sound ?_ (fits_initial length.symm esPositive) checked
  intro i bounds fits leaf
  by_cases isZero : i = 0
  · have small : upperRatio ps bounds * primeLimit (limit + 1) ≤ 2 := by
      simpa [checkPrefixLeaf, isZero] using leaf
    have caps := valueRatio_le (fun p h => (primes p h).two_le) fits
    have lastBound := (primeRatio_lt_limit (e := e) hp.two_le).le.trans
      (primeLimit_antitone (show 2 ≤ limit + 1 by omega) (show limit + 1 ≤ p by omega))
    rw [append_valueRatio length] at abundant
    exact abundant.not_ge ((mul_le_mul caps lastBound (primeRatio_nonneg hp.two_le)
      ((valueRatio_nonneg (fun p h => (primes p h).two_le)).trans caps)).trans small)
  · have large : 2 < valueRatio ps (bounds.map Prod.fst) := by
      simpa [checkPrefixLeaf, isZero] using leaf
    have d := fitDvd (primes := ps) (fits_lower fits)
    have pos := primeValue_pos primes es
    have inc : primeValue ps es < primeValue (ps ++ [p]) (es ++ [e]) := by
      rw [append_primeValue length]
      exact lt_mul_of_one_lt_right pos (one_lt_pow₀ hp.one_lt he.ne')
    apply primitive _ (Nat.mem_properDivisors.mpr
      ⟨d.trans (by rw [append_primeValue length]; exact dvd_mul_right _ _),
        (Nat.le_of_dvd pos d).trans_lt inc⟩)
    exact (abundance_ratio_iff nodup primes _).mpr large

private structure PrimeBucket where
  last : ℕ
  witnesses : List HalfWitness
  tree : RangeTree

private def checkBucket (ps : List ℕ) (bucket : PrimeBucket) : Bool :=
  let allPrimes := ps ++ [bucket.last]
  checkRanges (checkHalfLeaf allPrimes bucket.witnesses) (initialRanges allPrimes) bucket.tree

private def CoversLastPrimes (lo hi : ℕ) (buckets : List PrimeBucket) : Prop :=
  ∀ p : Fin (hi + 1), lo < p.val → p.val.Prime → p.val ∈ buckets.map PrimeBucket.last

private theorem checkedBucket_of_prime {ps es : List ℕ} {p lo hi : ℕ}
    (nodup : (ps ++ [p]).Nodup) (valid : ∀ q ∈ ps ++ [p], q.Prime)
    (fits : Fits es (initialRanges (ps ++ [p])))
    (abund : Abundant (primeValue (ps ++ [p]) es))
    (prim : ∀ d ∈ (primeValue (ps ++ [p]) es).properDivisors, ¬ Abundant d)
    {buckets : List PrimeBucket} (allChecked : buckets.all (checkBucket ps) = true)
    (cover : CoversLastPrimes lo hi buckets) (small : lo < p) (large : p ≤ hi) :
    HasHalfSum (primeValue (ps ++ [p]) es) := by
  have hp : p.Prime := valid p (by simp)
  obtain ⟨bucket, member, eq⟩ := List.mem_map.mp (cover ⟨p, by omega⟩ small hp)
  change bucket.last = p at eq
  subst p
  have truth := List.all_eq_true.mp allChecked bucket member
  exact checkRanges_sound (fun _ _ => checkHalfLeaf_sound nodup valid abund prim) fits truth

private def group3_5_0 : List PrimeBucket := [
  ⟨7, [
    ⟨[3, 1, 1], [1, 7, 15, 135, 315]⟩,
    ⟨[2, 2, 1], [3, 35, 225, 525]⟩,
    ⟨[2, 1, 2], [1, 3, 49, 315, 735]⟩
  ], .split 0 1 (.leaf 0) (.split 0 2 (.split 1 1 (.split 2 1 (.leaf 0) (.leaf 3)) (.leaf 2)) (.leaf 1))⟩,
  ⟨11, [
    ⟨[3, 2, 1], [1, 5, 11, 99, 297, 825, 2475]⟩
  ], .split 0 1 (.leaf 0) (.split 0 2 (.leaf 0) (.split 1 1 (.leaf 0) (.leaf 1)))⟩,
  ⟨13, [
    ⟨[5, 2, 1], [1, 13, 405, 3159, 5265, 6075, 8775, 15795]⟩,
    ⟨[4, 3, 1], [3, 5, 15, 2025, 5265, 14625, 43875]⟩,
    ⟨[4, 2, 2], [1, 13, 45, 5265, 13689, 38025, 114075]⟩,
    ⟨[3, 3, 2], [3, 5, 15, 75, 8775, 22815, 63375, 190125]⟩
  ], .split 0 1 (.leaf 0) (.split 0 2 (.leaf 0) (.split 1 1 (.leaf 0) (.split 0 3 (.split 1 2 (.leaf 0) (.split 2 1 (.leaf 0) (.leaf 4))) (.split 1 2 (.split 2 1 (.split 0 4 (.leaf 0) (.leaf 1)) (.leaf 3)) (.leaf 2)))))⟩
]

set_option maxRecDepth 12000 in
set_option maxHeartbeats 7500000 in
private theorem group3_5_0_checked : group3_5_0.all (checkBucket [3, 5]) = true := by
  decide +kernel

private def group3_5 : List PrimeBucket := group3_5_0

private theorem group3_5_checked : group3_5.all (checkBucket [3, 5]) = true := by
  exact group3_5_0_checked

set_option maxRecDepth 12000 in
set_option maxHeartbeats 7500000 in
private theorem group3_5_covered : CoversLastPrimes 5 16 group3_5 := by
  unfold CoversLastPrimes
  decide +kernel

set_option maxRecDepth 4000 in
private theorem bound3_5_7 :
    checkRanges (checkPrefixLeaf [3, 5, 7] 104) (initialRanges [3, 5, 7])
      (.split 0 1 (.leaf 0) (.split 0 2 (.split 1 1 (.split 2 1 (.leaf 0) (.leaf 1)) (.leaf 1)) (.leaf 1))) = true := by decide +kernel

private def group3_5_7_0 : List PrimeBucket := [
  ⟨11, [
    ⟨[2, 1, 1, 1], [1, 5, 77, 495, 1155]⟩,
    ⟨[1, 2, 1, 1], [33, 105, 825, 1925]⟩,
    ⟨[1, 1, 2, 1], [7, 21, 165, 1155, 2695]⟩,
    ⟨[1, 1, 1, 2], [1, 5, 11, 55, 231, 1815, 4235]⟩
  ], .split 0 1 (.split 1 1 (.split 2 1 (.split 3 1 (.leaf 0) (.leaf 4)) (.leaf 3)) (.leaf 2)) (.leaf 1)⟩,
  ⟨13, [
    ⟨[2, 1, 1, 1], [7, 91, 585, 1365]⟩,
    ⟨[1, 2, 1, 1], [1, 3, 15, 39, 105, 975, 2275]⟩,
    ⟨[1, 1, 2, 1], [5, 7, 21, 195, 1365, 3185]⟩
  ], .split 0 1 (.split 1 1 (.split 2 1 (.leaf 0) (.leaf 3)) (.leaf 2)) (.leaf 1)⟩,
  ⟨17, [
    ⟨[2, 1, 1, 1], [9, 119, 765, 1785]⟩,
    ⟨[1, 2, 1, 1], [3, 35, 175, 1275, 2975]⟩
  ], .split 0 1 (.split 1 1 (.leaf 0) (.leaf 2)) (.leaf 1)⟩,
  ⟨19, [
    ⟨[2, 1, 1, 1], [1, 9, 133, 855, 1995]⟩,
    ⟨[1, 3, 1, 1], [3, 25, 285, 875, 7125, 16625]⟩,
    ⟨[1, 2, 2, 1], [3, 15, 105, 525, 1995, 3675, 4655, 9975, 13965]⟩
  ], .split 0 1 (.split 1 1 (.leaf 0) (.split 2 1 (.split 1 2 (.leaf 0) (.leaf 2)) (.leaf 3))) (.leaf 1)⟩,
  ⟨23, [
    ⟨[2, 1, 1, 1], [3, 9, 161, 1035, 2415]⟩,
    ⟨[1, 2, 2, 1], [3, 15, 49, 175, 3381, 4025, 5635, 12075, 16905]⟩
  ], .split 0 1 (.split 1 1 (.leaf 0) (.split 2 1 (.leaf 0) (.leaf 2))) (.leaf 1)⟩,
  ⟨29, [
    ⟨[2, 1, 1, 1], [15, 203, 1305, 3045]⟩,
    ⟨[1, 3, 2, 1], [147, 245, 1421, 10875, 76125, 177625]⟩
  ], .split 0 1 (.split 1 1 (.leaf 0) (.split 2 1 (.leaf 0) (.split 1 2 (.leaf 0) (.leaf 2)))) (.leaf 1)⟩,
  ⟨31, [
    ⟨[2, 1, 1, 1], [1, 15, 217, 1395, 3255]⟩,
    ⟨[1, 4, 2, 1], [1, 217, 1875, 7595, 58125, 406875, 949375]⟩,
    ⟨[1, 3, 3, 1], [1, 5, 217, 1715, 11625, 81375, 569625, 1329125]⟩,
    ⟨[1, 3, 2, 2], [1, 3, 15, 105, 1225, 11625, 47089, 360375, 2522625, 5886125]⟩
  ], .split 0 1 (.split 1 1 (.leaf 0) (.split 2 1 (.leaf 0) (.split 1 2 (.leaf 0) (.split 2 2 (.split 1 3 (.split 3 1 (.leaf 0) (.leaf 4)) (.leaf 2)) (.leaf 3))))) (.leaf 1)⟩,
  ⟨37, [
    ⟨[2, 1, 1, 1], [1, 3, 15, 259, 1665, 3885]⟩
  ], .split 0 1 (.leaf 0) (.leaf 1)⟩
]

set_option maxRecDepth 12000 in
set_option maxHeartbeats 7500000 in
private theorem group3_5_7_0_checked : group3_5_7_0.all (checkBucket [3, 5, 7]) = true := by
  decide +kernel

private def group3_5_7_1 : List PrimeBucket := [
  ⟨41, [
    ⟨[2, 1, 1, 1], [21, 287, 1845, 4305]⟩
  ], .split 0 1 (.leaf 0) (.leaf 1)⟩,
  ⟨43, [
    ⟨[2, 1, 1, 1], [1, 7, 315, 1935, 4515]⟩
  ], .split 0 1 (.leaf 0) (.leaf 1)⟩,
  ⟨47, [
    ⟨[2, 1, 1, 1], [3, 21, 329, 2115, 4935]⟩
  ], .split 0 1 (.leaf 0) (.leaf 1)⟩,
  ⟨53, [
    ⟨[2, 1, 1, 1], [1, 5, 21, 371, 2385, 5565]⟩
  ], .split 0 1 (.leaf 0) (.leaf 1)⟩,
  ⟨59, [
    ⟨[2, 1, 1, 1], [9, 21, 413, 2655, 6195]⟩
  ], .split 0 1 (.leaf 0) (.leaf 1)⟩,
  ⟨61, [
    ⟨[2, 1, 1, 1], [1, 9, 21, 427, 2745, 6405]⟩
  ], .split 0 1 (.leaf 0) (.leaf 1)⟩,
  ⟨67, [
    ⟨[2, 1, 1, 1], [1, 3, 9, 21, 469, 3015, 7035]⟩
  ], .split 0 1 (.leaf 0) (.leaf 1)⟩,
  ⟨71, [
    ⟨[2, 1, 1, 1], [1, 35, 497, 3195, 7455]⟩
  ], .split 0 1 (.leaf 0) (.leaf 1)⟩
]

set_option maxRecDepth 12000 in
set_option maxHeartbeats 7500000 in
private theorem group3_5_7_1_checked : group3_5_7_1.all (checkBucket [3, 5, 7]) = true := by
  decide +kernel

private def group3_5_7_2 : List PrimeBucket := [
  ⟨73, [
    ⟨[2, 1, 1, 1], [1, 15, 21, 511, 3285, 7665]⟩
  ], .split 0 1 (.leaf 0) (.leaf 1)⟩,
  ⟨79, [
    ⟨[2, 1, 1, 1], [5, 35, 553, 3555, 8295]⟩
  ], .split 0 1 (.leaf 0) (.leaf 1)⟩,
  ⟨83, [
    ⟨[2, 1, 1, 1], [7, 35, 581, 3735, 8715]⟩
  ], .split 0 1 (.leaf 0) (.leaf 1)⟩,
  ⟨89, [
    ⟨[2, 1, 1, 1], [45, 623, 4005, 9345]⟩
  ], .split 0 1 (.leaf 0) (.leaf 1)⟩,
  ⟨97, [
    ⟨[2, 1, 1, 1], [1, 3, 45, 679, 4365, 10185]⟩
  ], .split 0 1 (.leaf 0) (.leaf 1)⟩,
  ⟨101, [
    ⟨[2, 1, 1, 1], [1, 5, 45, 707, 4545, 10605]⟩
  ], .split 0 1 (.leaf 0) (.leaf 1)⟩,
  ⟨103, [
    ⟨[2, 1, 1, 1], [7, 45, 721, 4635, 10815]⟩
  ], .split 0 1 (.leaf 0) (.leaf 1)⟩
]

set_option maxRecDepth 12000 in
set_option maxHeartbeats 7500000 in
private theorem group3_5_7_2_checked : group3_5_7_2.all (checkBucket [3, 5, 7]) = true := by
  decide +kernel

private def group3_5_7 : List PrimeBucket := group3_5_7_0 ++ group3_5_7_1 ++ group3_5_7_2

private theorem group3_5_7_checked : group3_5_7.all (checkBucket [3, 5, 7]) = true := by
  simp [group3_5_7, List.all_append, group3_5_7_0_checked, group3_5_7_1_checked, group3_5_7_2_checked]

set_option maxRecDepth 12000 in
set_option maxHeartbeats 7500000 in
private theorem group3_5_7_covered : CoversLastPrimes 7 104 group3_5_7 := by
  unfold CoversLastPrimes
  decide +kernel

set_option maxRecDepth 4000 in
private theorem bound3_5_11 :
    checkRanges (checkPrefixLeaf [3, 5, 11] 143) (initialRanges [3, 5, 11])
      (.split 0 1 (.leaf 0) (.split 0 2 (.leaf 0) (.split 1 1 (.leaf 0) (.leaf 1)))) = true := by decide +kernel

private def group3_5_11_0 : List PrimeBucket := [
  ⟨13, [
    ⟨[2, 1, 1, 1], [5, 15, 143, 195, 715, 2145]⟩
  ], .split 0 1 (.leaf 0) (.leaf 1)⟩,
  ⟨17, [
    ⟨[2, 1, 1, 1], [9, 17, 187, 255, 935, 2805]⟩
  ], .split 0 1 (.leaf 0) (.leaf 1)⟩,
  ⟨19, [
    ⟨[3, 1, 1, 1], [11, 15, 57, 1485, 3135, 9405]⟩,
    ⟨[2, 2, 1, 1], [1, 5, 33, 99, 2475, 5225, 15675]⟩,
    ⟨[2, 1, 2, 1], [3, 15, 285, 5445, 11495, 34485]⟩
  ], .split 0 1 (.leaf 0) (.split 0 2 (.split 1 1 (.split 2 1 (.leaf 0) (.leaf 3)) (.leaf 2)) (.leaf 1))⟩,
  ⟨23, [
    ⟨[3, 1, 1, 1], [1, 3, 9, 55, 345, 1485, 3795, 11385]⟩,
    ⟨[2, 2, 1, 1], [3, 11, 99, 575, 2475, 6325, 18975]⟩
  ], .split 0 1 (.leaf 0) (.split 0 2 (.split 1 1 (.leaf 0) (.leaf 2)) (.leaf 1))⟩,
  ⟨29, [
    ⟨[3, 1, 1, 1], [15, 783, 1595, 4785, 14355]⟩,
    ⟨[2, 2, 1, 1], [3, 15, 55, 2175, 4785, 6525, 7975, 14355]⟩
  ], .split 0 1 (.leaf 0) (.split 0 2 (.split 1 1 (.leaf 0) (.leaf 2)) (.leaf 1))⟩,
  ⟨31, [
    ⟨[3, 1, 1, 1], [1, 15, 837, 1705, 5115, 15345]⟩,
    ⟨[2, 2, 1, 1], [3, 75, 2325, 5115, 6975, 8525, 15345]⟩
  ], .split 0 1 (.leaf 0) (.split 0 2 (.split 1 1 (.leaf 0) (.leaf 2)) (.leaf 1))⟩,
  ⟨37, [
    ⟨[3, 2, 1, 0], [1, 5, 11, 99, 297, 825, 2475]⟩,
    ⟨[2, 2, 1, 1], [3, 15, 75, 2775, 6105, 8325, 10175, 18315]⟩,
    ⟨[4, 1, 1, 1], [1, 55, 2997, 6105, 18315, 54945]⟩,
    ⟨[3, 1, 2, 1], [1, 3, 15, 185, 10989, 22385, 67155, 201465]⟩
  ], .split 0 1 (.leaf 0) (.split 0 2 (.split 1 1 (.leaf 0) (.leaf 2)) (.split 1 1 (.split 0 3 (.split 2 1 (.leaf 0) (.leaf 4)) (.leaf 3)) (.leaf 1)))⟩,
  ⟨41, [
    ⟨[3, 2, 1, 0], [1, 5, 11, 99, 297, 825, 2475]⟩,
    ⟨[2, 2, 1, 1], [1, 225, 1353, 4059, 11275, 33825]⟩,
    ⟨[4, 1, 1, 1], [1, 5, 11, 45, 3321, 6765, 20295, 60885]⟩,
    ⟨[3, 1, 2, 1], [1, 5, 15, 205, 12177, 24805, 74415, 223245]⟩
  ], .split 0 1 (.leaf 0) (.split 0 2 (.split 1 1 (.leaf 0) (.leaf 2)) (.split 1 1 (.split 0 3 (.split 2 1 (.leaf 0) (.leaf 4)) (.leaf 3)) (.leaf 1)))⟩
]

set_option maxRecDepth 12000 in
set_option maxHeartbeats 7500000 in
private theorem group3_5_11_0_checked : group3_5_11_0.all (checkBucket [3, 5, 11]) = true := by
  decide +kernel

private def group3_5_11_1 : List PrimeBucket := [
  ⟨43, [
    ⟨[3, 2, 1, 0], [1, 5, 11, 99, 297, 825, 2475]⟩,
    ⟨[4, 1, 1, 1], [1, 9, 55, 3483, 7095, 21285, 63855]⟩,
    ⟨[2, 3, 1, 1], [3, 55, 1125, 7095, 21285, 59125, 177375]⟩,
    ⟨[2, 2, 2, 1], [1, 5, 121, 2475, 15609, 46827, 130075, 390225]⟩,
    ⟨[2, 2, 1, 2], [495, 9675, 61017, 183051, 508475, 1525425]⟩,
    ⟨[3, 1, 3, 1], [1, 5, 11, 55, 165, 2365, 140481, 286165, 858495, 2575485]⟩,
    ⟨[3, 1, 2, 2], [1, 9, 55, 215, 645, 9245, 549153, 1118645, 3355935, 10067805]⟩
  ], .split 0 1 (.leaf 0) (.split 0 2 (.split 1 1 (.leaf 0) (.split 1 2 (.split 2 1 (.split 3 1 (.leaf 0) (.leaf 5)) (.leaf 4)) (.leaf 3))) (.split 1 1 (.split 0 3 (.split 2 1 (.leaf 0) (.split 2 2 (.split 3 1 (.leaf 0) (.leaf 7)) (.leaf 6))) (.leaf 2)) (.leaf 1)))⟩,
  ⟨47, [
    ⟨[3, 2, 1, 0], [1, 5, 11, 99, 297, 825, 2475]⟩,
    ⟨[2, 3, 1, 1], [1, 3, 15, 99, 1175, 7755, 23265, 64625, 193875]⟩,
    ⟨[2, 2, 2, 1], [9, 15, 235, 2585, 17061, 51183, 142175, 426525]⟩,
    ⟨[5, 1, 1, 1], [47, 165, 11421, 23265, 69795, 209385]⟩,
    ⟨[4, 1, 2, 1], [1, 15, 55, 705, 41877, 85305, 255915, 767745]⟩
  ], .split 0 1 (.leaf 0) (.split 0 2 (.split 1 1 (.leaf 0) (.split 1 2 (.split 2 1 (.leaf 0) (.leaf 3)) (.leaf 2))) (.split 1 1 (.split 0 3 (.leaf 0) (.split 2 1 (.split 0 4 (.leaf 0) (.leaf 4)) (.leaf 5))) (.leaf 1)))⟩,
  ⟨53, [
    ⟨[3, 2, 1, 0], [1, 5, 11, 99, 297, 825, 2475]⟩,
    ⟨[2, 3, 1, 1], [3, 5, 75, 1375, 8745, 26235, 72875, 218625]⟩,
    ⟨[2, 2, 2, 1], [1, 5, 11, 165, 3025, 19239, 57717, 160325, 480975]⟩,
    ⟨[4, 1, 2, 1], [1, 9, 15, 55, 795, 47223, 96195, 288585, 865755]⟩,
    ⟨[7, 1, 1, 1], [5, 15, 81, 297, 1749, 115911, 236115, 708345, 2125035]⟩,
    ⟨[6, 1, 1, 2], [27, 1749, 5247, 30899, 2047761, 4171365, 12514095, 37542285]⟩
  ], .split 0 1 (.leaf 0) (.split 0 2 (.split 1 1 (.leaf 0) (.split 1 2 (.split 2 1 (.leaf 0) (.leaf 3)) (.leaf 2))) (.split 1 1 (.split 0 3 (.leaf 0) (.split 2 1 (.split 0 4 (.leaf 0) (.split 0 5 (.leaf 0) (.split 0 6 (.split 3 1 (.leaf 0) (.leaf 6)) (.leaf 5)))) (.leaf 4))) (.leaf 1)))⟩,
  ⟨59, [
    ⟨[3, 2, 1, 0], [1, 5, 11, 99, 297, 825, 2475]⟩,
    ⟨[2, 2, 2, 1], [5, 25, 295, 3245, 21417, 64251, 178475, 535425]⟩,
    ⟨[4, 1, 2, 1], [9, 15, 59, 891, 52569, 107085, 321255, 963765]⟩,
    ⟨[2, 4, 1, 1], [3, 11, 75, 649, 7375, 48675, 146025, 405625, 1216875]⟩,
    ⟨[2, 3, 1, 2], [1, 25, 177, 1125, 7375, 87025, 574365, 1723095, 4786375, 14359125]⟩
  ], .split 0 1 (.leaf 0) (.split 0 2 (.split 1 1 (.leaf 0) (.split 1 2 (.split 2 1 (.leaf 0) (.leaf 2)) (.split 2 1 (.split 1 3 (.split 3 1 (.leaf 0) (.leaf 5)) (.leaf 4)) (.leaf 2)))) (.split 1 1 (.split 0 3 (.leaf 0) (.split 2 1 (.leaf 0) (.leaf 3))) (.leaf 1)))⟩,
  ⟨61, [
    ⟨[3, 2, 1, 0], [1, 5, 11, 99, 297, 825, 2475]⟩,
    ⟨[2, 2, 2, 1], [1, 5, 25, 305, 3355, 22143, 66429, 184525, 553575]⟩,
    ⟨[4, 1, 2, 1], [11, 81, 915, 54351, 110715, 332145, 996435]⟩,
    ⟨[2, 4, 1, 1], [1, 5, 11, 75, 671, 7625, 50325, 150975, 419375, 1258125]⟩
  ], .split 0 1 (.leaf 0) (.split 0 2 (.split 1 1 (.leaf 0) (.split 1 2 (.split 2 1 (.leaf 0) (.leaf 2)) (.split 2 1 (.split 1 3 (.leaf 0) (.leaf 4)) (.leaf 2)))) (.split 1 1 (.split 0 3 (.leaf 0) (.split 2 1 (.leaf 0) (.leaf 3))) (.leaf 1)))⟩,
  ⟨67, [
    ⟨[3, 2, 1, 0], [1, 5, 11, 99, 297, 825, 2475]⟩,
    ⟨[2, 3, 2, 1], [3, 25, 275, 5445, 136125, 364815, 1013375, 3040125]⟩,
    ⟨[5, 1, 2, 1], [5, 45, 3267, 179091, 364815, 1094445, 3283335]⟩,
    ⟨[4, 1, 3, 1], [1, 5, 11, 165, 11979, 656667, 1337655, 4012965, 12038895]⟩,
    ⟨[4, 1, 2, 2], [1, 5, 11, 1089, 72963, 3999699, 8147535, 24442605, 73327815]⟩,
    ⟨[2, 2, 4, 2], [1, 5, 55, 605, 43923, 445885, 8828523, 220713075, 591511041, 1643086225, 4929258675]⟩
  ], .split 0 1 (.leaf 0) (.split 0 2 (.split 1 1 (.leaf 0) (.split 1 2 (.split 2 1 (.leaf 0) (.split 2 2 (.leaf 0) (.split 3 1 (.leaf 0) (.split 2 3 (.leaf 0) (.leaf 6))))) (.split 2 1 (.leaf 0) (.leaf 2)))) (.split 1 1 (.split 0 3 (.leaf 0) (.split 2 1 (.leaf 0) (.split 0 4 (.split 2 2 (.split 3 1 (.leaf 0) (.leaf 5)) (.leaf 4)) (.leaf 3)))) (.leaf 1)))⟩,
  ⟨71, [
    ⟨[3, 2, 1, 0], [1, 5, 11, 99, 297, 825, 2475]⟩,
    ⟨[2, 3, 2, 1], [3, 25, 1815, 12375, 136125, 386595, 1073875, 3221625]⟩,
    ⟨[5, 1, 2, 1], [5, 243, 3267, 189783, 386595, 1159785, 3479355]⟩,
    ⟨[4, 1, 4, 2], [1, 5, 11, 891, 11979, 695871, 9355599, 543475251, 1107079215, 3321237645, 9963712935]⟩
  ], .split 0 1 (.leaf 0) (.split 0 2 (.split 1 1 (.leaf 0) (.split 1 2 (.leaf 0) (.split 2 1 (.leaf 0) (.leaf 2)))) (.split 1 1 (.split 0 3 (.leaf 0) (.split 2 1 (.leaf 0) (.split 0 4 (.split 2 2 (.leaf 0) (.split 3 1 (.leaf 0) (.split 2 3 (.leaf 0) (.leaf 4)))) (.leaf 3)))) (.leaf 1)))⟩,
  ⟨73, [
    ⟨[3, 2, 1, 0], [1, 5, 11, 99, 297, 825, 2475]⟩,
    ⟨[2, 3, 2, 1], [5, 33, 165, 1825, 16425, 136125, 397485, 1104125, 3312375]⟩,
    ⟨[5, 1, 2, 1], [5, 27, 297, 3285, 195129, 397485, 1192455, 3577365]⟩
  ], .split 0 1 (.leaf 0) (.split 0 2 (.split 1 1 (.leaf 0) (.split 1 2 (.leaf 0) (.split 2 1 (.leaf 0) (.leaf 2)))) (.split 1 1 (.split 0 3 (.leaf 0) (.split 2 1 (.leaf 0) (.split 0 4 (.leaf 0) (.leaf 3)))) (.leaf 1)))⟩
]

set_option maxRecDepth 12000 in
set_option maxHeartbeats 7500000 in
private theorem group3_5_11_1_checked : group3_5_11_1.all (checkBucket [3, 5, 11]) = true := by
  decide +kernel

private def group3_5_11_2 : List PrimeBucket := [
  ⟨79, [
    ⟨[3, 2, 1, 0], [1, 5, 11, 99, 297, 825, 2475]⟩,
    ⟨[2, 3, 2, 1], [33, 165, 1975, 21725, 143385, 430155, 1194875, 3584625]⟩,
    ⟨[5, 1, 2, 1], [1, 3, 55, 297, 3555, 211167, 430155, 1290465, 3871395]⟩
  ], .split 0 1 (.leaf 0) (.split 0 2 (.split 1 1 (.leaf 0) (.split 1 2 (.leaf 0) (.split 2 1 (.leaf 0) (.leaf 2)))) (.split 1 1 (.split 0 3 (.leaf 0) (.split 2 1 (.leaf 0) (.split 0 4 (.leaf 0) (.leaf 3)))) (.leaf 1)))⟩,
  ⟨83, [
    ⟨[3, 2, 1, 0], [1, 5, 11, 99, 297, 825, 2475]⟩,
    ⟨[2, 3, 2, 1], [1, 9, 33, 165, 2075, 22825, 150645, 451935, 1255375, 3766125]⟩,
    ⟨[6, 1, 2, 1], [5, 27, 1089, 11205, 665577, 1355805, 4067415, 12202245]⟩,
    ⟨[5, 1, 3, 1], [1, 5, 11, 99, 3993, 41085, 2440449, 4971285, 14913855, 44741565]⟩
  ], .split 0 1 (.leaf 0) (.split 0 2 (.split 1 1 (.leaf 0) (.split 1 2 (.leaf 0) (.split 2 1 (.leaf 0) (.leaf 2)))) (.split 1 1 (.split 0 3 (.leaf 0) (.split 2 1 (.leaf 0) (.split 0 4 (.leaf 0) (.split 0 5 (.split 2 2 (.leaf 0) (.leaf 4)) (.leaf 3))))) (.leaf 1)))⟩,
  ⟨89, [
    ⟨[3, 2, 1, 0], [1, 5, 11, 99, 297, 825, 2475]⟩,
    ⟨[2, 3, 2, 1], [3, 55, 165, 2225, 24475, 161535, 484605, 1346125, 4038375]⟩,
    ⟨[7, 1, 2, 1], [3, 5, 33, 297, 3267, 36045, 2141073, 4361445, 13084335, 39253005]⟩,
    ⟨[6, 1, 3, 1], [3, 11, 99, 1089, 12015, 132165, 7850601, 15991965, 47975895, 143927685]⟩,
    ⟨[6, 1, 2, 2], [3, 11, 33, 165, 9801, 96921, 1069335, 63518499, 129389535, 388168605, 1164505815]⟩
  ], .split 0 1 (.leaf 0) (.split 0 2 (.split 1 1 (.leaf 0) (.split 1 2 (.leaf 0) (.split 2 1 (.leaf 0) (.leaf 2)))) (.split 1 1 (.split 0 3 (.leaf 0) (.split 2 1 (.leaf 0) (.split 0 4 (.leaf 0) (.split 0 5 (.leaf 0) (.split 2 2 (.split 0 6 (.split 3 1 (.leaf 0) (.leaf 5)) (.leaf 3)) (.leaf 4)))))) (.leaf 1)))⟩,
  ⟨97, [
    ⟨[3, 2, 1, 0], [1, 5, 11, 99, 297, 825, 2475]⟩,
    ⟨[2, 3, 2, 1], [1, 11, 291, 1815, 27225, 176055, 528165, 1467125, 4401375]⟩,
    ⟨[8, 1, 3, 1], [1, 5, 1331, 13365, 88209, 1323135, 77006457, 156865005, 470595015, 1411785045]⟩,
    ⟨[7, 1, 4, 1], [5, 33, 165, 23571, 353565, 4851495, 282357009, 575171685, 1725515055, 5176545165]⟩,
    ⟨[7, 1, 3, 2], [3, 5, 405, 28809, 387321, 2910897, 42781365, 2489875443, 5071968495, 15215905485, 45647716455]⟩
  ], .split 0 1 (.leaf 0) (.split 0 2 (.split 1 1 (.leaf 0) (.split 1 2 (.leaf 0) (.split 2 1 (.leaf 0) (.leaf 2)))) (.split 1 1 (.split 0 3 (.leaf 0) (.split 2 1 (.leaf 0) (.split 0 4 (.leaf 0) (.split 0 5 (.leaf 0) (.split 2 2 (.leaf 0) (.split 0 6 (.leaf 0) (.split 0 7 (.split 3 1 (.split 2 3 (.leaf 0) (.leaf 4)) (.leaf 5)) (.leaf 3)))))))) (.leaf 1)))⟩,
  ⟨101, [
    ⟨[3, 2, 1, 0], [1, 5, 11, 99, 297, 825, 2475]⟩,
    ⟨[2, 3, 2, 1], [3, 25, 225, 2525, 27775, 183315, 549945, 1527625, 4582875]⟩
  ], .split 0 1 (.leaf 0) (.split 0 2 (.split 1 1 (.leaf 0) (.split 1 2 (.leaf 0) (.split 2 1 (.leaf 0) (.leaf 2)))) (.split 1 1 (.leaf 0) (.leaf 1)))⟩,
  ⟨103, [
    ⟨[3, 2, 1, 0], [1, 5, 11, 99, 297, 825, 2475]⟩,
    ⟨[2, 3, 2, 1], [33, 225, 2575, 28325, 186945, 560835, 1557875, 4673625]⟩
  ], .split 0 1 (.leaf 0) (.split 0 2 (.split 1 1 (.leaf 0) (.split 1 2 (.leaf 0) (.split 2 1 (.leaf 0) (.leaf 2)))) (.split 1 1 (.leaf 0) (.leaf 1)))⟩,
  ⟨107, [
    ⟨[3, 2, 1, 0], [1, 5, 11, 99, 297, 825, 2475]⟩,
    ⟨[2, 4, 2, 1], [3, 33, 125, 1177, 13375, 147125, 971025, 2913075, 8091875, 24275625]⟩,
    ⟨[2, 3, 3, 1], [1, 9, 33, 225, 2675, 29425, 323675, 2136255, 6408765, 17802125, 53406375]⟩,
    ⟨[2, 3, 2, 2], [3, 5, 15, 1375, 27225, 286225, 3148475, 20779935, 62339805, 173166125, 519498375]⟩
  ], .split 0 1 (.leaf 0) (.split 0 2 (.split 1 1 (.leaf 0) (.split 1 2 (.leaf 0) (.split 2 1 (.leaf 0) (.split 1 3 (.split 2 2 (.split 3 1 (.leaf 0) (.leaf 4)) (.leaf 3)) (.leaf 2))))) (.split 1 1 (.leaf 0) (.leaf 1)))⟩,
  ⟨109, [
    ⟨[3, 2, 1, 0], [1, 5, 11, 99, 297, 825, 2475]⟩,
    ⟨[2, 4, 2, 1], [1, 5, 33, 125, 1199, 13625, 149875, 989175, 2967525, 8243125, 24729375]⟩,
    ⟨[2, 3, 3, 1], [3, 45, 225, 2725, 29975, 329725, 2176185, 6528555, 18134875, 54404625]⟩
  ], .split 0 1 (.leaf 0) (.split 0 2 (.split 1 1 (.leaf 0) (.split 1 2 (.leaf 0) (.split 2 1 (.leaf 0) (.split 1 3 (.split 2 2 (.leaf 0) (.leaf 3)) (.leaf 2))))) (.split 1 1 (.leaf 0) (.leaf 1)))⟩
]

set_option maxRecDepth 12000 in
set_option maxHeartbeats 7500000 in
private theorem group3_5_11_2_checked : group3_5_11_2.all (checkBucket [3, 5, 11]) = true := by
  decide +kernel

private def group3_5_11_3 : List PrimeBucket := [
  ⟨113, [
    ⟨[3, 2, 1, 0], [1, 5, 11, 99, 297, 825, 2475]⟩,
    ⟨[2, 4, 2, 1], [5, 33, 375, 15125, 155375, 1025475, 3076425, 8545625, 25636875]⟩,
    ⟨[2, 3, 3, 1], [3, 5, 75, 825, 33275, 341825, 2256045, 6768135, 18800375, 56401125]⟩
  ], .split 0 1 (.leaf 0) (.split 0 2 (.split 1 1 (.leaf 0) (.split 1 2 (.leaf 0) (.split 2 1 (.leaf 0) (.split 1 3 (.split 2 2 (.leaf 0) (.leaf 3)) (.leaf 2))))) (.split 1 1 (.leaf 0) (.leaf 1)))⟩,
  ⟨127, [
    ⟨[3, 2, 1, 0], [1, 5, 11, 99, 297, 825, 2475]⟩,
    ⟨[2, 5, 2, 1], [1, 127, 825, 6985, 79375, 873125, 5762625, 17287875, 48021875, 144065625]⟩,
    ⟨[2, 4, 3, 1], [1, 25, 165, 1397, 15875, 174625, 1920875, 12677775, 38033325, 105648125, 316944375]⟩
  ], .split 0 1 (.leaf 0) (.split 0 2 (.split 1 1 (.leaf 0) (.split 1 2 (.leaf 0) (.split 2 1 (.leaf 0) (.split 1 3 (.leaf 0) (.split 2 2 (.split 1 4 (.leaf 0) (.leaf 2)) (.leaf 3)))))) (.split 1 1 (.leaf 0) (.leaf 1)))⟩,
  ⟨131, [
    ⟨[3, 2, 1, 0], [1, 5, 11, 99, 297, 825, 2475]⟩,
    ⟨[2, 4, 3, 1], [1, 5, 11, 15, 165, 1441, 16375, 180125, 1981375, 13077075, 39231225, 108975625, 326926875]⟩
  ], .split 0 1 (.leaf 0) (.split 0 2 (.split 1 1 (.leaf 0) (.split 1 2 (.leaf 0) (.split 2 1 (.leaf 0) (.split 1 3 (.leaf 0) (.split 2 2 (.leaf 0) (.leaf 2)))))) (.split 1 1 (.leaf 0) (.leaf 1)))⟩,
  ⟨137, [
    ⟨[3, 2, 1, 0], [1, 5, 11, 99, 297, 825, 2475]⟩,
    ⟨[2, 5, 3, 1], [5, 33, 165, 825, 7535, 85625, 941875, 10360625, 68380125, 205140375, 569834375, 1709503125]⟩,
    ⟨[2, 4, 4, 2], [3, 5, 15, 1875, 22605, 911735, 27451875, 283881125, 3122692375, 20609769675, 61829309025, 171748080625, 515244241875]⟩
  ], .split 0 1 (.leaf 0) (.split 0 2 (.split 1 1 (.leaf 0) (.split 1 2 (.leaf 0) (.split 2 1 (.leaf 0) (.split 1 3 (.leaf 0) (.split 2 2 (.leaf 0) (.split 1 4 (.split 2 3 (.leaf 0) (.split 3 1 (.leaf 0) (.leaf 3))) (.leaf 2))))))) (.split 1 1 (.leaf 0) (.leaf 1)))⟩,
  ⟨139, [
    ⟨[3, 2, 1, 0], [1, 5, 11, 99, 297, 825, 2475]⟩,
    ⟨[2, 5, 3, 1], [3, 5, 45, 165, 825, 7645, 86875, 955625, 10511875, 69378375, 208135125, 578153125, 1734459375]⟩
  ], .split 0 1 (.leaf 0) (.split 0 2 (.split 1 1 (.leaf 0) (.split 1 2 (.leaf 0) (.split 2 1 (.leaf 0) (.split 1 3 (.leaf 0) (.split 2 2 (.leaf 0) (.split 1 4 (.leaf 0) (.leaf 2))))))) (.split 1 1 (.leaf 0) (.leaf 1)))⟩
]

set_option maxRecDepth 12000 in
set_option maxHeartbeats 7500000 in
private theorem group3_5_11_3_checked : group3_5_11_3.all (checkBucket [3, 5, 11]) = true := by
  decide +kernel

private def group3_5_11 : List PrimeBucket := group3_5_11_0 ++ group3_5_11_1 ++ group3_5_11_2 ++ group3_5_11_3

private theorem group3_5_11_checked : group3_5_11.all (checkBucket [3, 5, 11]) = true := by
  simp [group3_5_11, List.all_append, group3_5_11_0_checked, group3_5_11_1_checked, group3_5_11_2_checked, group3_5_11_3_checked]

set_option maxRecDepth 12000 in
set_option maxHeartbeats 7500000 in
private theorem group3_5_11_covered : CoversLastPrimes 11 143 group3_5_11 := by
  unfold CoversLastPrimes
  decide +kernel

set_option maxRecDepth 4000 in
private theorem bound3_5_13 :
    checkRanges (checkPrefixLeaf [3, 5, 13] 387) (initialRanges [3, 5, 13])
      (.split 0 1 (.leaf 0) (.split 0 2 (.leaf 0) (.split 1 1 (.leaf 0) (.split 0 3 (.split 1 2 (.leaf 0) (.split 2 1 (.leaf 0) (.leaf 1))) (.split 1 2 (.split 2 1 (.split 0 4 (.leaf 0) (.leaf 1)) (.leaf 1)) (.leaf 1)))))) = true := by decide +kernel

private def group3_5_13_0 : List PrimeBucket := [
  ⟨17, [
    ⟨[3, 1, 1, 1], [9, 85, 459, 1105, 3315, 9945]⟩,
    ⟨[2, 2, 1, 1], [9, 765, 1989, 5525, 16575]⟩
  ], .split 0 1 (.leaf 0) (.split 0 2 (.split 1 1 (.leaf 0) (.leaf 2)) (.leaf 1))⟩,
  ⟨19, [
    ⟨[3, 1, 1, 1], [3, 95, 1755, 3705, 11115]⟩,
    ⟨[2, 2, 1, 1], [1, 45, 117, 2925, 6175, 18525]⟩
  ], .split 0 1 (.leaf 0) (.split 0 2 (.split 1 1 (.leaf 0) (.leaf 2)) (.leaf 1))⟩,
  ⟨23, [
    ⟨[2, 2, 1, 1], [1, 5, 117, 2925, 4485, 5175, 7475, 13455]⟩,
    ⟨[4, 1, 1, 1], [5, 405, 1053, 5265, 13455, 40365]⟩,
    ⟨[3, 1, 2, 1], [5, 15, 1755, 4563, 22815, 58305, 174915]⟩,
    ⟨[3, 1, 1, 2], [3, 5, 27, 3105, 8073, 40365, 103155, 309465]⟩
  ], .split 0 1 (.leaf 0) (.split 0 2 (.split 1 1 (.leaf 0) (.leaf 1)) (.split 1 1 (.split 0 3 (.split 2 1 (.split 3 1 (.leaf 0) (.leaf 4)) (.leaf 3)) (.leaf 2)) (.leaf 1)))⟩,
  ⟨29, [
    ⟨[3, 2, 1, 1], [5, 39, 3915, 10179, 28275, 84825]⟩,
    ⟨[2, 3, 1, 1], [3, 5, 65, 6525, 16965, 47125, 141375]⟩,
    ⟨[2, 2, 2, 1], [5, 15, 169, 16965, 44109, 122525, 367575]⟩,
    ⟨[5, 1, 1, 1], [1, 13, 117, 1305, 7047, 16965, 50895, 152685]⟩,
    ⟨[4, 1, 2, 1], [1, 13, 45, 507, 5655, 30537, 73515, 220545, 661635]⟩
  ], .split 0 1 (.leaf 0) (.split 0 2 (.split 1 1 (.leaf 0) (.split 1 2 (.split 2 1 (.leaf 0) (.leaf 3)) (.leaf 2))) (.split 1 1 (.split 0 3 (.leaf 0) (.split 2 1 (.split 0 4 (.leaf 0) (.leaf 4)) (.leaf 5))) (.leaf 1)))⟩,
  ⟨31, [
    ⟨[3, 2, 1, 1], [3, 5, 39, 4185, 10881, 30225, 90675]⟩,
    ⟨[2, 3, 1, 1], [3, 75, 6975, 18135, 50375, 151125]⟩,
    ⟨[2, 2, 2, 1], [3, 5, 25, 169, 18135, 47151, 130975, 392925]⟩,
    ⟨[4, 1, 2, 1], [5, 15, 585, 6045, 32643, 78585, 235755, 707265]⟩,
    ⟨[6, 1, 1, 1], [1, 13, 405, 4185, 22599, 54405, 163215, 489645]⟩,
    ⟨[5, 1, 1, 2], [5, 135, 4185, 43245, 233523, 562185, 1686555, 5059665]⟩
  ], .split 0 1 (.leaf 0) (.split 0 2 (.split 1 1 (.leaf 0) (.split 1 2 (.split 2 1 (.leaf 0) (.leaf 3)) (.leaf 2))) (.split 1 1 (.split 0 3 (.leaf 0) (.split 2 1 (.split 0 4 (.leaf 0) (.split 0 5 (.split 3 1 (.leaf 0) (.leaf 6)) (.leaf 5))) (.leaf 4))) (.leaf 1)))⟩,
  ⟨37, [
    ⟨[3, 2, 1, 1], [1, 3, 13, 39, 4995, 12987, 36075, 108225]⟩,
    ⟨[2, 3, 2, 1], [3, 75, 1125, 108225, 281385, 781625, 2344875]⟩,
    ⟨[6, 1, 2, 1], [5, 39, 405, 2535, 68445, 350649, 844155, 2532465, 7597395]⟩,
    ⟨[5, 1, 2, 2], [9, 15, 243, 5265, 31265, 844155, 4324671, 10411245, 31233735, 93701205]⟩
  ], .split 0 1 (.leaf 0) (.split 0 2 (.split 1 1 (.leaf 0) (.split 1 2 (.leaf 0) (.split 2 1 (.leaf 0) (.leaf 2)))) (.split 1 1 (.split 0 3 (.leaf 0) (.split 2 1 (.leaf 0) (.split 0 4 (.leaf 0) (.split 0 5 (.split 3 1 (.leaf 0) (.leaf 4)) (.leaf 3))))) (.leaf 1)))⟩,
  ⟨41, [
    ⟨[3, 2, 1, 1], [1, 3, 13, 45, 5535, 14391, 39975, 119925]⟩,
    ⟨[2, 4, 2, 1], [13, 1025, 5625, 599625, 1559025, 4330625, 12991875]⟩,
    ⟨[2, 3, 3, 1], [3, 25, 75, 1845, 15375, 1559025, 4053465, 11259625, 33778875]⟩,
    ⟨[2, 3, 2, 2], [3, 25, 75, 8405, 46125, 4916925, 12784005, 35511125, 106533375]⟩
  ], .split 0 1 (.leaf 0) (.split 0 2 (.split 1 1 (.leaf 0) (.split 1 2 (.leaf 0) (.split 2 1 (.leaf 0) (.split 1 3 (.split 3 1 (.split 2 2 (.leaf 0) (.leaf 3)) (.leaf 4)) (.leaf 2))))) (.split 1 1 (.leaf 0) (.leaf 1)))⟩,
  ⟨43, [
    ⟨[3, 2, 1, 1], [65, 5805, 15093, 41925, 125775]⟩,
    ⟨[2, 5, 2, 1], [3, 15, 45, 1125, 5625, 28125, 3144375, 8175375, 22709375, 68128125]⟩,
    ⟨[2, 4, 3, 1], [1, 5, 25, 507, 9675, 80625, 8175375, 21255975, 59044375, 177133125]⟩,
    ⟨[2, 4, 2, 2], [1, 5, 25, 507, 9675, 48375, 241875, 27041625, 70308225, 195300625, 585901875]⟩
  ], .split 0 1 (.leaf 0) (.split 0 2 (.split 1 1 (.leaf 0) (.split 1 2 (.leaf 0) (.split 2 1 (.leaf 0) (.split 1 3 (.leaf 0) (.split 3 1 (.split 2 2 (.split 1 4 (.leaf 0) (.leaf 2)) (.leaf 3)) (.leaf 4)))))) (.split 1 1 (.leaf 0) (.leaf 1)))⟩
]

set_option maxRecDepth 12000 in
set_option maxHeartbeats 7500000 in
private theorem group3_5_13_0_checked : group3_5_13_0.all (checkBucket [3, 5, 13]) = true := by
  decide +kernel

private def group3_5_13_1 : List PrimeBucket := [
  ⟨47, [
    ⟨[3, 2, 1, 1], [1, 5, 65, 6345, 16497, 45825, 137475]⟩
  ], .split 0 1 (.leaf 0) (.split 0 2 (.leaf 0) (.split 1 1 (.leaf 0) (.leaf 1)))⟩,
  ⟨53, [
    ⟨[3, 2, 1, 1], [5, 75, 7155, 18603, 51675, 155025]⟩
  ], .split 0 1 (.leaf 0) (.split 0 2 (.leaf 0) (.split 1 1 (.leaf 0) (.leaf 1)))⟩,
  ⟨59, [
    ⟨[3, 2, 1, 1], [1, 13, 75, 7965, 20709, 57525, 172575]⟩
  ], .split 0 1 (.leaf 0) (.split 0 2 (.leaf 0) (.split 1 1 (.leaf 0) (.leaf 1)))⟩,
  ⟨61, [
    ⟨[3, 2, 1, 1], [1, 3, 13, 75, 8235, 21411, 59475, 178425]⟩
  ], .split 0 1 (.leaf 0) (.split 0 2 (.leaf 0) (.split 1 1 (.leaf 0) (.leaf 1)))⟩,
  ⟨67, [
    ⟨[3, 2, 1, 1], [1, 25, 75, 9045, 23517, 65325, 195975]⟩
  ], .split 0 1 (.leaf 0) (.split 0 2 (.leaf 0) (.split 1 1 (.leaf 0) (.leaf 1)))⟩,
  ⟨71, [
    ⟨[3, 2, 1, 1], [5, 27, 75, 9585, 24921, 69225, 207675]⟩
  ], .split 0 1 (.leaf 0) (.split 0 2 (.leaf 0) (.split 1 1 (.leaf 0) (.leaf 1)))⟩,
  ⟨73, [
    ⟨[3, 2, 1, 1], [3, 5, 27, 75, 9855, 25623, 71175, 213525]⟩
  ], .split 0 1 (.leaf 0) (.split 0 2 (.leaf 0) (.split 1 1 (.leaf 0) (.leaf 1)))⟩,
  ⟨79, [
    ⟨[3, 2, 1, 1], [1, 39, 79, 10665, 27729, 77025, 231075]⟩
  ], .split 0 1 (.leaf 0) (.split 0 2 (.leaf 0) (.split 1 1 (.leaf 0) (.leaf 1)))⟩
]

set_option maxRecDepth 12000 in
set_option maxHeartbeats 7500000 in
private theorem group3_5_13_1_checked : group3_5_13_1.all (checkBucket [3, 5, 13]) = true := by
  decide +kernel

private def group3_5_13_2 : List PrimeBucket := [
  ⟨83, [
    ⟨[3, 2, 1, 1], [3, 5, 117, 11205, 29133, 80925, 242775]⟩
  ], .split 0 1 (.leaf 0) (.split 0 2 (.leaf 0) (.split 1 1 (.leaf 0) (.leaf 1)))⟩,
  ⟨89, [
    ⟨[3, 2, 1, 1], [1, 3, 13, 117, 12015, 31239, 86775, 260325]⟩
  ], .split 0 1 (.leaf 0) (.split 0 2 (.leaf 0) (.split 1 1 (.leaf 0) (.leaf 1)))⟩,
  ⟨97, [
    ⟨[4, 2, 1, 1], [5, 27, 405, 39285, 102141, 283725, 851175]⟩,
    ⟨[3, 3, 1, 1], [3, 5, 45, 675, 65475, 170235, 472875, 1418625]⟩,
    ⟨[3, 2, 2, 1], [5, 15, 117, 1755, 170235, 442611, 1229475, 3688425]⟩
  ], .split 0 1 (.leaf 0) (.split 0 2 (.leaf 0) (.split 1 1 (.leaf 0) (.split 0 3 (.split 1 2 (.split 2 1 (.leaf 0) (.leaf 3)) (.leaf 2)) (.leaf 1))))⟩,
  ⟨101, [
    ⟨[4, 2, 1, 1], [5, 45, 405, 40905, 106353, 295425, 886275]⟩,
    ⟨[3, 3, 1, 1], [3, 5, 75, 675, 68175, 177255, 492375, 1477125]⟩,
    ⟨[3, 2, 2, 1], [5, 15, 195, 1755, 177255, 460863, 1280175, 3840525]⟩
  ], .split 0 1 (.leaf 0) (.split 0 2 (.leaf 0) (.split 1 1 (.leaf 0) (.split 0 3 (.split 1 2 (.split 2 1 (.leaf 0) (.leaf 3)) (.leaf 2)) (.leaf 1))))⟩,
  ⟨103, [
    ⟨[4, 2, 1, 1], [1, 13, 45, 405, 41715, 108459, 301275, 903825]⟩,
    ⟨[3, 3, 1, 1], [3, 5, 15, 75, 675, 69525, 180765, 502125, 1506375]⟩,
    ⟨[3, 2, 2, 1], [1, 3, 25, 225, 1755, 180765, 469989, 1305525, 3916575]⟩
  ], .split 0 1 (.leaf 0) (.split 0 2 (.leaf 0) (.split 1 1 (.leaf 0) (.split 0 3 (.split 1 2 (.split 2 1 (.leaf 0) (.leaf 3)) (.leaf 2)) (.leaf 1))))⟩,
  ⟨107, [
    ⟨[4, 2, 1, 1], [3, 9, 65, 405, 43335, 112671, 312975, 938925]⟩,
    ⟨[3, 3, 1, 1], [3, 125, 675, 72225, 187785, 521625, 1564875]⟩,
    ⟨[3, 2, 2, 1], [107, 225, 1755, 187785, 488241, 1356225, 4068675]⟩
  ], .split 0 1 (.leaf 0) (.split 0 2 (.leaf 0) (.split 1 1 (.leaf 0) (.split 0 3 (.split 1 2 (.split 2 1 (.leaf 0) (.leaf 3)) (.leaf 2)) (.leaf 1))))⟩,
  ⟨109, [
    ⟨[4, 2, 1, 1], [5, 81, 405, 44145, 114777, 318825, 956475]⟩,
    ⟨[3, 3, 1, 1], [3, 5, 135, 675, 73575, 191295, 531375, 1594125]⟩,
    ⟨[3, 2, 2, 1], [5, 15, 351, 1755, 191295, 497367, 1381575, 4144725]⟩
  ], .split 0 1 (.leaf 0) (.split 0 2 (.leaf 0) (.split 1 1 (.leaf 0) (.split 0 3 (.split 1 2 (.split 2 1 (.leaf 0) (.leaf 3)) (.leaf 2)) (.leaf 1))))⟩,
  ⟨113, [
    ⟨[4, 2, 1, 1], [3, 5, 15, 81, 405, 45765, 118989, 330525, 991575]⟩,
    ⟨[3, 3, 1, 1], [13, 25, 135, 675, 76275, 198315, 550875, 1652625]⟩,
    ⟨[3, 2, 2, 1], [3, 5, 15, 75, 351, 1755, 198315, 515619, 1432275, 4296825]⟩
  ], .split 0 1 (.leaf 0) (.split 0 2 (.leaf 0) (.split 1 1 (.leaf 0) (.split 0 3 (.split 1 2 (.split 2 1 (.leaf 0) (.leaf 3)) (.leaf 2)) (.leaf 1))))⟩
]

set_option maxRecDepth 12000 in
set_option maxHeartbeats 7500000 in
private theorem group3_5_13_2_checked : group3_5_13_2.all (checkBucket [3, 5, 13]) = true := by
  decide +kernel

private def group3_5_13_3 : List PrimeBucket := [
  ⟨127, [
    ⟨[4, 2, 1, 1], [5, 27, 135, 405, 51435, 133731, 371475, 1114425]⟩,
    ⟨[3, 3, 1, 1], [3, 5, 45, 225, 675, 85725, 222885, 619125, 1857375]⟩,
    ⟨[3, 2, 2, 1], [65, 507, 1905, 222885, 579501, 1609725, 4829175]⟩
  ], .split 0 1 (.leaf 0) (.split 0 2 (.leaf 0) (.split 1 1 (.leaf 0) (.split 0 3 (.split 1 2 (.split 2 1 (.leaf 0) (.leaf 3)) (.leaf 2)) (.leaf 1))))⟩,
  ⟨131, [
    ⟨[4, 2, 1, 1], [5, 585, 53055, 137943, 383175, 1149525]⟩,
    ⟨[3, 3, 1, 1], [3, 5, 975, 88425, 229905, 638625, 1915875]⟩,
    ⟨[3, 2, 2, 1], [5, 15, 2535, 229905, 597753, 1660425, 4981275]⟩
  ], .split 0 1 (.leaf 0) (.split 0 2 (.leaf 0) (.split 1 1 (.leaf 0) (.split 0 3 (.split 1 2 (.split 2 1 (.leaf 0) (.leaf 3)) (.leaf 2)) (.leaf 1))))⟩,
  ⟨137, [
    ⟨[4, 2, 1, 1], [5, 27, 585, 55485, 144261, 400725, 1202175]⟩,
    ⟨[3, 3, 1, 1], [3, 5, 45, 975, 92475, 240435, 667875, 2003625]⟩,
    ⟨[3, 2, 2, 1], [137, 2535, 240435, 625131, 1736475, 5209425]⟩
  ], .split 0 1 (.leaf 0) (.split 0 2 (.leaf 0) (.split 1 1 (.leaf 0) (.split 0 3 (.split 1 2 (.split 2 1 (.leaf 0) (.leaf 3)) (.leaf 2)) (.leaf 1))))⟩,
  ⟨139, [
    ⟨[4, 2, 1, 1], [1, 13, 27, 585, 56295, 146367, 406575, 1219725]⟩,
    ⟨[3, 3, 1, 1], [3, 65, 975, 93825, 243945, 677625, 2032875]⟩,
    ⟨[3, 2, 2, 1], [1, 9, 27, 139, 2535, 243945, 634257, 1761825, 5285475]⟩
  ], .split 0 1 (.leaf 0) (.split 0 2 (.leaf 0) (.split 1 1 (.leaf 0) (.split 0 3 (.split 1 2 (.split 2 1 (.leaf 0) (.leaf 3)) (.leaf 2)) (.leaf 1))))⟩,
  ⟨149, [
    ⟨[4, 2, 1, 1], [5, 81, 585, 60345, 156897, 435825, 1307475]⟩,
    ⟨[3, 3, 1, 1], [3, 5, 135, 975, 100575, 261495, 726375, 2179125]⟩,
    ⟨[3, 2, 2, 1], [5, 15, 351, 2535, 261495, 679887, 1888575, 5665725]⟩
  ], .split 0 1 (.leaf 0) (.split 0 2 (.leaf 0) (.split 1 1 (.leaf 0) (.split 0 3 (.split 1 2 (.split 2 1 (.leaf 0) (.leaf 3)) (.leaf 2)) (.leaf 1))))⟩,
  ⟨151, [
    ⟨[4, 2, 1, 1], [5, 675, 61155, 159003, 441675, 1325025]⟩,
    ⟨[3, 3, 1, 1], [3, 5, 1125, 101925, 265005, 736125, 2208375]⟩,
    ⟨[3, 2, 2, 1], [5, 15, 2925, 265005, 689013, 1913925, 5741775]⟩
  ], .split 0 1 (.leaf 0) (.split 0 2 (.leaf 0) (.split 1 1 (.leaf 0) (.split 0 3 (.split 1 2 (.split 2 1 (.leaf 0) (.leaf 3)) (.leaf 2)) (.leaf 1))))⟩,
  ⟨157, [
    ⟨[4, 2, 1, 1], [5, 27, 675, 63585, 165321, 459225, 1377675]⟩,
    ⟨[3, 3, 1, 1], [3, 5, 45, 1125, 105975, 275535, 765375, 2296125]⟩,
    ⟨[3, 2, 2, 1], [5, 15, 117, 2925, 275535, 716391, 1989975, 5969925]⟩
  ], .split 0 1 (.leaf 0) (.split 0 2 (.leaf 0) (.split 1 1 (.leaf 0) (.split 0 3 (.split 1 2 (.split 2 1 (.leaf 0) (.leaf 3)) (.leaf 2)) (.leaf 1))))⟩,
  ⟨163, [
    ⟨[4, 2, 1, 1], [1, 13, 45, 675, 66015, 171639, 476775, 1430325]⟩,
    ⟨[3, 3, 1, 1], [3, 5, 15, 75, 1125, 110025, 286065, 794625, 2383875]⟩,
    ⟨[3, 2, 2, 1], [1, 3, 25, 225, 2925, 286065, 743769, 2066025, 6198075]⟩
  ], .split 0 1 (.leaf 0) (.split 0 2 (.leaf 0) (.split 1 1 (.leaf 0) (.split 0 3 (.split 1 2 (.split 2 1 (.leaf 0) (.leaf 3)) (.leaf 2)) (.leaf 1))))⟩
]

set_option maxRecDepth 12000 in
set_option maxHeartbeats 7500000 in
private theorem group3_5_13_3_checked : group3_5_13_3.all (checkBucket [3, 5, 13]) = true := by
  decide +kernel

private def group3_5_13_4 : List PrimeBucket := [
  ⟨167, [
    ⟨[4, 2, 1, 1], [3, 9, 65, 675, 67635, 175851, 488475, 1465425]⟩,
    ⟨[3, 3, 1, 1], [3, 125, 1125, 112725, 293085, 814125, 2442375]⟩,
    ⟨[3, 2, 2, 1], [5, 27, 75, 225, 2925, 293085, 762021, 2116725, 6350175]⟩
  ], .split 0 1 (.leaf 0) (.split 0 2 (.leaf 0) (.split 1 1 (.leaf 0) (.split 0 3 (.split 1 2 (.split 2 1 (.leaf 0) (.leaf 3)) (.leaf 2)) (.leaf 1))))⟩,
  ⟨173, [
    ⟨[4, 2, 1, 1], [3, 5, 15, 81, 675, 70065, 182169, 506025, 1518075]⟩,
    ⟨[3, 3, 1, 1], [173, 1125, 116775, 303615, 843375, 2530125]⟩,
    ⟨[3, 2, 2, 1], [3, 5, 15, 75, 351, 2925, 303615, 789399, 2192775, 6578325]⟩
  ], .split 0 1 (.leaf 0) (.split 0 2 (.leaf 0) (.split 1 1 (.leaf 0) (.split 0 3 (.split 1 2 (.split 2 1 (.leaf 0) (.leaf 3)) (.leaf 2)) (.leaf 1))))⟩,
  ⟨179, [
    ⟨[4, 2, 1, 1], [1, 13, 117, 675, 72495, 188487, 523575, 1570725]⟩,
    ⟨[3, 3, 1, 1], [3, 5, 15, 195, 1125, 120825, 314145, 872625, 2617875]⟩,
    ⟨[3, 2, 2, 1], [1, 3, 25, 537, 2925, 314145, 816777, 2268825, 6806475]⟩
  ], .split 0 1 (.leaf 0) (.split 0 2 (.leaf 0) (.split 1 1 (.leaf 0) (.split 0 3 (.split 1 2 (.split 2 1 (.leaf 0) (.leaf 3)) (.leaf 2)) (.leaf 1))))⟩,
  ⟨181, [
    ⟨[4, 2, 1, 1], [5, 135, 675, 73305, 190593, 529425, 1588275]⟩,
    ⟨[3, 3, 1, 1], [3, 5, 225, 1125, 122175, 317655, 882375, 2647125]⟩,
    ⟨[3, 2, 2, 1], [5, 15, 585, 2925, 317655, 825903, 2294175, 6882525]⟩
  ], .split 0 1 (.leaf 0) (.split 0 2 (.leaf 0) (.split 1 1 (.leaf 0) (.split 0 3 (.split 1 2 (.split 2 1 (.leaf 0) (.leaf 3)) (.leaf 2)) (.leaf 1))))⟩,
  ⟨191, [
    ⟨[4, 2, 1, 1], [5, 45, 135, 675, 77355, 201123, 558675, 1676025]⟩,
    ⟨[3, 3, 1, 1], [3, 5, 75, 225, 1125, 128925, 335205, 931125, 2793375]⟩,
    ⟨[3, 2, 3, 1], [1, 3, 13, 45, 225, 5157, 42975, 4357665, 11329929, 31472025, 94416075]⟩
  ], .split 0 1 (.leaf 0) (.split 0 2 (.leaf 0) (.split 1 1 (.leaf 0) (.split 0 3 (.split 1 2 (.split 2 1 (.leaf 0) (.split 2 2 (.leaf 0) (.leaf 3))) (.leaf 2)) (.leaf 1))))⟩,
  ⟨193, [
    ⟨[4, 2, 1, 1], [1, 193, 675, 78165, 203229, 564525, 1693575]⟩,
    ⟨[3, 3, 1, 1], [3, 5, 15, 75, 225, 1125, 130275, 338715, 940875, 2822625]⟩,
    ⟨[3, 2, 3, 1], [65, 225, 5211, 43425, 4403295, 11448567, 31801575, 95404725]⟩
  ], .split 0 1 (.leaf 0) (.split 0 2 (.leaf 0) (.split 1 1 (.leaf 0) (.split 0 3 (.split 1 2 (.split 2 1 (.leaf 0) (.split 2 2 (.leaf 0) (.leaf 3))) (.leaf 2)) (.leaf 1))))⟩,
  ⟨197, [
    ⟨[4, 2, 1, 1], [15, 197, 675, 79785, 207441, 576225, 1728675]⟩,
    ⟨[3, 3, 1, 1], [1, 27, 325, 1125, 132975, 345735, 960375, 2881125]⟩,
    ⟨[3, 2, 3, 1], [1, 5, 65, 225, 5319, 44325, 4494555, 11685843, 32460675, 97382025]⟩
  ], .split 0 1 (.leaf 0) (.split 0 2 (.leaf 0) (.split 1 1 (.leaf 0) (.split 0 3 (.split 1 2 (.split 2 1 (.leaf 0) (.split 2 2 (.leaf 0) (.leaf 3))) (.leaf 2)) (.leaf 1))))⟩,
  ⟨199, [
    ⟨[4, 2, 1, 1], [9, 13, 199, 675, 80595, 209547, 582075, 1746225]⟩,
    ⟨[3, 3, 1, 1], [1, 3, 13, 351, 1125, 134325, 349245, 970125, 2910375]⟩,
    ⟨[3, 2, 3, 1], [9, 65, 225, 5373, 44775, 4540185, 11804481, 32790225, 98370675]⟩
  ], .split 0 1 (.leaf 0) (.split 0 2 (.leaf 0) (.split 1 1 (.leaf 0) (.split 0 3 (.split 1 2 (.split 2 1 (.leaf 0) (.split 2 2 (.leaf 0) (.leaf 3))) (.leaf 2)) (.leaf 1))))⟩
]

set_option maxRecDepth 12000 in
set_option maxHeartbeats 7500000 in
private theorem group3_5_13_4_checked : group3_5_13_4.all (checkBucket [3, 5, 13]) = true := by
  decide +kernel

private def group3_5_13_5 : List PrimeBucket := [
  ⟨211, [
    ⟨[4, 2, 1, 1], [5, 45, 225, 675, 85455, 222183, 617175, 1851525]⟩,
    ⟨[3, 3, 1, 1], [3, 5, 75, 375, 1125, 142425, 370305, 1028625, 3085875]⟩
  ], .split 0 1 (.leaf 0) (.split 0 2 (.leaf 0) (.split 1 1 (.leaf 0) (.split 0 3 (.split 1 2 (.leaf 0) (.leaf 2)) (.leaf 1))))⟩,
  ⟨223, [
    ⟨[4, 2, 1, 1], [1, 3, 25, 975, 90315, 234819, 652275, 1956825]⟩,
    ⟨[3, 3, 1, 1], [3, 45, 1625, 150525, 391365, 1087125, 3261375]⟩
  ], .split 0 1 (.leaf 0) (.split 0 2 (.leaf 0) (.split 1 1 (.leaf 0) (.split 0 3 (.split 1 2 (.leaf 0) (.leaf 2)) (.leaf 1))))⟩,
  ⟨227, [
    ⟨[3, 3, 2, 0], [3, 5, 15, 75, 8775, 22815, 63375, 190125]⟩,
    ⟨[4, 2, 1, 1], [3, 5, 39, 975, 91935, 239031, 663975, 1991925]⟩,
    ⟨[3, 4, 1, 1], [13, 375, 8125, 766125, 1991925, 5533125, 16599375]⟩
  ], .split 0 1 (.leaf 0) (.split 0 2 (.leaf 0) (.split 1 1 (.leaf 0) (.split 0 3 (.split 1 2 (.leaf 0) (.split 2 1 (.split 1 3 (.leaf 0) (.leaf 3)) (.leaf 1))) (.leaf 2))))⟩,
  ⟨229, [
    ⟨[3, 3, 2, 0], [3, 5, 15, 75, 8775, 22815, 63375, 190125]⟩,
    ⟨[4, 2, 1, 1], [1, 3, 13, 39, 975, 92745, 241137, 669825, 2009475]⟩,
    ⟨[3, 4, 1, 1], [13, 75, 375, 8125, 772875, 2009475, 5581875, 16745625]⟩
  ], .split 0 1 (.leaf 0) (.split 0 2 (.leaf 0) (.split 1 1 (.leaf 0) (.split 0 3 (.split 1 2 (.leaf 0) (.split 2 1 (.split 1 3 (.leaf 0) (.leaf 3)) (.leaf 1))) (.leaf 2))))⟩,
  ⟨233, [
    ⟨[3, 3, 2, 0], [3, 5, 15, 75, 8775, 22815, 63375, 190125]⟩,
    ⟨[4, 2, 1, 1], [9, 65, 975, 94365, 245349, 681525, 2044575]⟩,
    ⟨[3, 4, 1, 1], [1, 27, 585, 8125, 786375, 2044575, 5679375, 17038125]⟩
  ], .split 0 1 (.leaf 0) (.split 0 2 (.leaf 0) (.split 1 1 (.leaf 0) (.split 0 3 (.split 1 2 (.leaf 0) (.split 2 1 (.split 1 3 (.leaf 0) (.leaf 3)) (.leaf 1))) (.leaf 2))))⟩,
  ⟨239, [
    ⟨[3, 3, 2, 0], [3, 5, 15, 75, 8775, 22815, 63375, 190125]⟩,
    ⟨[4, 2, 1, 1], [3, 5, 15, 1053, 96795, 251667, 699075, 2097225]⟩,
    ⟨[3, 4, 1, 1], [3, 5, 45, 135, 8775, 806625, 2097225, 5825625, 17476875]⟩
  ], .split 0 1 (.leaf 0) (.split 0 2 (.leaf 0) (.split 1 1 (.leaf 0) (.split 0 3 (.split 1 2 (.leaf 0) (.split 2 1 (.split 1 3 (.leaf 0) (.leaf 3)) (.leaf 1))) (.leaf 2))))⟩,
  ⟨241, [
    ⟨[3, 3, 2, 0], [3, 5, 15, 75, 8775, 22815, 63375, 190125]⟩,
    ⟨[4, 2, 1, 1], [5, 27, 1053, 97605, 253773, 704925, 2114775]⟩,
    ⟨[3, 4, 1, 1], [9, 13, 241, 8775, 813375, 2114775, 5874375, 17623125]⟩
  ], .split 0 1 (.leaf 0) (.split 0 2 (.leaf 0) (.split 1 1 (.leaf 0) (.split 0 3 (.split 1 2 (.leaf 0) (.split 2 1 (.split 1 3 (.leaf 0) (.leaf 3)) (.leaf 1))) (.leaf 2))))⟩,
  ⟨251, [
    ⟨[3, 3, 2, 0], [3, 5, 15, 75, 8775, 22815, 63375, 190125]⟩,
    ⟨[4, 2, 1, 1], [3, 9, 65, 1053, 101655, 264303, 734175, 2202525]⟩,
    ⟨[3, 4, 1, 1], [13, 625, 8775, 847125, 2202525, 6118125, 18354375]⟩
  ], .split 0 1 (.leaf 0) (.split 0 2 (.leaf 0) (.split 1 1 (.leaf 0) (.split 0 3 (.split 1 2 (.leaf 0) (.split 2 1 (.split 1 3 (.leaf 0) (.leaf 3)) (.leaf 1))) (.leaf 2))))⟩
]

set_option maxRecDepth 12000 in
set_option maxHeartbeats 7500000 in
private theorem group3_5_13_5_checked : group3_5_13_5.all (checkBucket [3, 5, 13]) = true := by
  decide +kernel

private def group3_5_13_6 : List PrimeBucket := [
  ⟨257, [
    ⟨[3, 3, 2, 0], [3, 5, 15, 75, 8775, 22815, 63375, 190125]⟩,
    ⟨[4, 2, 1, 1], [3, 5, 15, 81, 1053, 104085, 270621, 751725, 2255175]⟩,
    ⟨[3, 4, 1, 1], [1, 3, 13, 75, 771, 8775, 867375, 2255175, 6264375, 18793125]⟩
  ], .split 0 1 (.leaf 0) (.split 0 2 (.leaf 0) (.split 1 1 (.leaf 0) (.split 0 3 (.split 1 2 (.leaf 0) (.split 2 1 (.split 1 3 (.leaf 0) (.leaf 3)) (.leaf 1))) (.leaf 2))))⟩,
  ⟨263, [
    ⟨[3, 3, 2, 0], [3, 5, 15, 75, 8775, 22815, 63375, 190125]⟩,
    ⟨[4, 2, 1, 1], [1, 13, 117, 1053, 106515, 276939, 769275, 2307825]⟩,
    ⟨[3, 4, 1, 1], [13, 25, 75, 975, 8775, 887625, 2307825, 6410625, 19231875]⟩
  ], .split 0 1 (.leaf 0) (.split 0 2 (.leaf 0) (.split 1 1 (.leaf 0) (.split 0 3 (.split 1 2 (.leaf 0) (.split 2 1 (.split 1 3 (.leaf 0) (.leaf 3)) (.leaf 1))) (.leaf 2))))⟩,
  ⟨269, [
    ⟨[3, 3, 2, 0], [3, 5, 15, 75, 8775, 22815, 63375, 190125]⟩,
    ⟨[4, 2, 1, 1], [3, 5, 15, 135, 1053, 108945, 283257, 786825, 2360475]⟩,
    ⟨[3, 4, 1, 1], [3, 5, 45, 135, 1125, 8775, 907875, 2360475, 6556875, 19670625]⟩
  ], .split 0 1 (.leaf 0) (.split 0 2 (.leaf 0) (.split 1 1 (.leaf 0) (.split 0 3 (.split 1 2 (.leaf 0) (.split 2 1 (.split 1 3 (.leaf 0) (.leaf 3)) (.leaf 1))) (.leaf 2))))⟩,
  ⟨271, [
    ⟨[3, 3, 2, 0], [3, 5, 15, 75, 8775, 22815, 63375, 190125]⟩,
    ⟨[4, 2, 1, 1], [5, 27, 135, 1053, 109755, 285363, 792675, 2378025]⟩,
    ⟨[3, 4, 1, 1], [1, 5, 27, 1355, 8775, 914625, 2378025, 6605625, 19816875]⟩
  ], .split 0 1 (.leaf 0) (.split 0 2 (.leaf 0) (.split 1 1 (.leaf 0) (.split 0 3 (.split 1 2 (.leaf 0) (.split 2 1 (.split 1 3 (.leaf 0) (.leaf 3)) (.leaf 1))) (.leaf 2))))⟩,
  ⟨277, [
    ⟨[3, 3, 2, 0], [3, 5, 15, 75, 8775, 22815, 63375, 190125]⟩,
    ⟨[4, 2, 1, 1], [1, 13, 45, 135, 1053, 112185, 291681, 810225, 2430675]⟩,
    ⟨[3, 4, 1, 1], [3, 225, 1385, 8775, 934875, 2430675, 6751875, 20255625]⟩
  ], .split 0 1 (.leaf 0) (.split 0 2 (.leaf 0) (.split 1 1 (.leaf 0) (.split 0 3 (.split 1 2 (.leaf 0) (.split 2 1 (.split 1 3 (.leaf 0) (.leaf 3)) (.leaf 1))) (.leaf 2))))⟩,
  ⟨281, [
    ⟨[3, 3, 2, 0], [3, 5, 15, 75, 8775, 22815, 63375, 190125]⟩,
    ⟨[4, 2, 1, 1], [1, 3, 13, 195, 1053, 113805, 295893, 821925, 2465775]⟩,
    ⟨[3, 4, 1, 1], [3, 5, 1755, 8775, 948375, 2465775, 6849375, 20548125]⟩
  ], .split 0 1 (.leaf 0) (.split 0 2 (.leaf 0) (.split 1 1 (.leaf 0) (.split 0 3 (.split 1 2 (.leaf 0) (.split 2 1 (.split 1 3 (.leaf 0) (.leaf 3)) (.leaf 1))) (.leaf 2))))⟩,
  ⟨283, [
    ⟨[3, 3, 2, 0], [3, 5, 15, 75, 8775, 22815, 63375, 190125]⟩,
    ⟨[4, 2, 1, 1], [1, 25, 195, 1053, 114615, 297999, 827775, 2483325]⟩,
    ⟨[3, 4, 1, 1], [3, 5, 75, 1755, 8775, 955125, 2483325, 6898125, 20694375]⟩
  ], .split 0 1 (.leaf 0) (.split 0 2 (.leaf 0) (.split 1 1 (.leaf 0) (.split 0 3 (.split 1 2 (.leaf 0) (.split 2 1 (.split 1 3 (.leaf 0) (.leaf 3)) (.leaf 1))) (.leaf 2))))⟩,
  ⟨293, [
    ⟨[3, 3, 2, 0], [3, 5, 15, 75, 8775, 22815, 63375, 190125]⟩,
    ⟨[4, 2, 1, 1], [1, 13, 27, 225, 1053, 118665, 308529, 857025, 2571075]⟩,
    ⟨[3, 4, 1, 1], [13, 325, 1875, 8775, 988875, 2571075, 7141875, 21425625]⟩
  ], .split 0 1 (.leaf 0) (.split 0 2 (.leaf 0) (.split 1 1 (.leaf 0) (.split 0 3 (.split 1 2 (.leaf 0) (.split 2 1 (.split 1 3 (.leaf 0) (.leaf 3)) (.leaf 1))) (.leaf 2))))⟩
]

set_option maxRecDepth 12000 in
set_option maxHeartbeats 7500000 in
private theorem group3_5_13_6_checked : group3_5_13_6.all (checkBucket [3, 5, 13]) = true := by
  decide +kernel

private def group3_5_13_7 : List PrimeBucket := [
  ⟨307, [
    ⟨[3, 3, 2, 0], [3, 5, 15, 75, 8775, 22815, 63375, 190125]⟩,
    ⟨[4, 2, 1, 1], [1, 3, 325, 1053, 124335, 323271, 897975, 2693925]⟩,
    ⟨[3, 4, 1, 1], [3, 5, 45, 135, 675, 1875, 8775, 1036125, 2693925, 7483125, 22449375]⟩
  ], .split 0 1 (.leaf 0) (.split 0 2 (.leaf 0) (.split 1 1 (.leaf 0) (.split 0 3 (.split 1 2 (.leaf 0) (.split 2 1 (.split 1 3 (.leaf 0) (.leaf 3)) (.leaf 1))) (.leaf 2))))⟩,
  ⟨311, [
    ⟨[3, 3, 2, 0], [3, 5, 15, 75, 8775, 22815, 63375, 190125]⟩,
    ⟨[4, 2, 1, 1], [9, 13, 325, 1053, 125955, 327483, 909675, 2729025]⟩,
    ⟨[3, 4, 1, 1], [1, 13, 75, 2799, 8775, 1049625, 2729025, 7580625, 22741875]⟩
  ], .split 0 1 (.leaf 0) (.split 0 2 (.leaf 0) (.split 1 1 (.leaf 0) (.split 0 3 (.split 1 2 (.leaf 0) (.split 2 1 (.split 1 3 (.leaf 0) (.leaf 3)) (.leaf 1))) (.leaf 2))))⟩,
  ⟨313, [
    ⟨[3, 3, 2, 0], [3, 5, 15, 75, 8775, 22815, 63375, 190125]⟩,
    ⟨[4, 2, 1, 1], [5, 351, 1053, 126765, 329589, 915525, 2746575]⟩,
    ⟨[3, 4, 1, 1], [13, 25, 2925, 8775, 1056375, 2746575, 7629375, 22888125]⟩
  ], .split 0 1 (.leaf 0) (.split 0 2 (.leaf 0) (.split 1 1 (.leaf 0) (.split 0 3 (.split 1 2 (.leaf 0) (.split 2 1 (.split 1 3 (.leaf 0) (.leaf 3)) (.leaf 1))) (.leaf 2))))⟩,
  ⟨317, [
    ⟨[3, 3, 2, 0], [3, 5, 15, 75, 8775, 22815, 63375, 190125]⟩,
    ⟨[4, 2, 1, 1], [3, 5, 15, 351, 1053, 128385, 333801, 927225, 2781675]⟩,
    ⟨[3, 5, 1, 1], [13, 25, 225, 675, 14625, 43875, 5349375, 13908375, 38634375, 115903125]⟩
  ], .split 0 1 (.leaf 0) (.split 0 2 (.leaf 0) (.split 1 1 (.leaf 0) (.split 0 3 (.split 1 2 (.leaf 0) (.split 2 1 (.split 1 3 (.leaf 0) (.split 1 4 (.leaf 0) (.leaf 3))) (.leaf 1))) (.leaf 2))))⟩,
  ⟨331, [
    ⟨[3, 3, 2, 0], [3, 5, 15, 75, 8775, 22815, 63375, 190125]⟩,
    ⟨[4, 2, 1, 1], [5, 27, 405, 1053, 134055, 348543, 968175, 2904525]⟩,
    ⟨[3, 5, 1, 1], [3, 125, 375, 16875, 44685, 5585625, 14522625, 40340625, 121021875]⟩
  ], .split 0 1 (.leaf 0) (.split 0 2 (.leaf 0) (.split 1 1 (.leaf 0) (.split 0 3 (.split 1 2 (.leaf 0) (.split 2 1 (.split 1 3 (.leaf 0) (.split 1 4 (.leaf 0) (.leaf 3))) (.leaf 1))) (.leaf 2))))⟩,
  ⟨337, [
    ⟨[3, 3, 2, 0], [3, 5, 15, 75, 8775, 22815, 63375, 190125]⟩,
    ⟨[4, 2, 1, 1], [1, 13, 45, 405, 1053, 136485, 354861, 985725, 2957175]⟩,
    ⟨[3, 5, 1, 1], [3, 5, 135, 675, 16875, 45495, 5686875, 14785875, 41071875, 123215625]⟩
  ], .split 0 1 (.leaf 0) (.split 0 2 (.leaf 0) (.split 1 1 (.leaf 0) (.split 0 3 (.split 1 2 (.leaf 0) (.split 2 1 (.split 1 3 (.leaf 0) (.split 1 4 (.leaf 0) (.leaf 3))) (.leaf 1))) (.leaf 2))))⟩,
  ⟨347, [
    ⟨[3, 3, 2, 0], [3, 5, 15, 75, 8775, 22815, 63375, 190125]⟩,
    ⟨[4, 2, 1, 1], [3, 5, 15, 81, 405, 1053, 140535, 365391, 1014975, 3044925]⟩,
    ⟨[3, 6, 1, 1], [3, 5, 39, 1041, 5625, 84375, 234225, 29278125, 76123125, 211453125, 634359375]⟩
  ], .split 0 1 (.leaf 0) (.split 0 2 (.leaf 0) (.split 1 1 (.leaf 0) (.split 0 3 (.split 1 2 (.leaf 0) (.split 2 1 (.split 1 3 (.leaf 0) (.split 1 4 (.leaf 0) (.split 1 5 (.leaf 0) (.leaf 3)))) (.leaf 1))) (.leaf 2))))⟩,
  ⟨349, [
    ⟨[3, 3, 2, 0], [3, 5, 15, 75, 8775, 22815, 63375, 190125]⟩,
    ⟨[4, 2, 1, 1], [5, 27, 81, 405, 1053, 141345, 367497, 1020825, 3062475]⟩,
    ⟨[3, 7, 1, 1], [3, 5, 45, 135, 375, 1875, 5625, 28125, 421875, 1177875, 147234375, 382809375, 1063359375, 3190078125]⟩,
    ⟨[3, 6, 1, 2], [13, 25, 225, 140625, 421875, 1963125, 29446875, 82215675, 10276959375, 26720094375, 74222484375, 222667453125]⟩
  ], .split 0 1 (.leaf 0) (.split 0 2 (.leaf 0) (.split 1 1 (.leaf 0) (.split 0 3 (.split 1 2 (.leaf 0) (.split 2 1 (.split 1 3 (.leaf 0) (.split 1 4 (.leaf 0) (.split 1 5 (.leaf 0) (.split 1 6 (.split 3 1 (.leaf 0) (.leaf 4)) (.leaf 3))))) (.leaf 1))) (.leaf 2))))⟩
]

set_option maxRecDepth 12000 in
set_option maxHeartbeats 7500000 in
private theorem group3_5_13_7_checked : group3_5_13_7.all (checkBucket [3, 5, 13]) = true := by
  decide +kernel

private def group3_5_13_8 : List PrimeBucket := [
  ⟨353, [
    ⟨[3, 3, 2, 0], [3, 5, 15, 75, 8775, 22815, 63375, 190125]⟩,
    ⟨[4, 2, 1, 1], [3, 5, 117, 405, 1059, 142965, 371709, 1032525, 3097575]⟩
  ], .split 0 1 (.leaf 0) (.split 0 2 (.leaf 0) (.split 1 1 (.leaf 0) (.split 0 3 (.split 1 2 (.leaf 0) (.split 2 1 (.leaf 0) (.leaf 1))) (.leaf 2))))⟩,
  ⟨359, [
    ⟨[3, 3, 2, 0], [3, 5, 15, 75, 8775, 22815, 63375, 190125]⟩,
    ⟨[4, 2, 1, 1], [1, 3, 13, 117, 405, 1077, 145395, 378027, 1050075, 3150225]⟩
  ], .split 0 1 (.leaf 0) (.split 0 2 (.leaf 0) (.split 1 1 (.leaf 0) (.split 0 3 (.split 1 2 (.leaf 0) (.split 2 1 (.leaf 0) (.leaf 1))) (.leaf 2))))⟩,
  ⟨367, [
    ⟨[3, 3, 2, 0], [3, 5, 15, 75, 8775, 22815, 63375, 190125]⟩,
    ⟨[4, 2, 1, 1], [1, 3, 25, 117, 405, 1101, 148635, 386451, 1073475, 3220425]⟩
  ], .split 0 1 (.leaf 0) (.split 0 2 (.leaf 0) (.split 1 1 (.leaf 0) (.split 0 3 (.split 1 2 (.leaf 0) (.split 2 1 (.leaf 0) (.leaf 1))) (.leaf 2))))⟩,
  ⟨373, [
    ⟨[3, 3, 2, 0], [3, 5, 15, 75, 8775, 22815, 63375, 190125]⟩,
    ⟨[4, 2, 1, 1], [5, 15, 135, 405, 1119, 151065, 392769, 1091025, 3273075]⟩
  ], .split 0 1 (.leaf 0) (.split 0 2 (.leaf 0) (.split 1 1 (.leaf 0) (.split 0 3 (.split 1 2 (.leaf 0) (.split 2 1 (.leaf 0) (.leaf 1))) (.leaf 2))))⟩,
  ⟨379, [
    ⟨[3, 3, 2, 0], [3, 5, 15, 75, 8775, 22815, 63375, 190125]⟩,
    ⟨[4, 2, 1, 1], [1, 3, 25, 135, 405, 1137, 153495, 399087, 1108575, 3325725]⟩
  ], .split 0 1 (.leaf 0) (.split 0 2 (.leaf 0) (.split 1 1 (.leaf 0) (.split 0 3 (.split 1 2 (.leaf 0) (.split 2 1 (.leaf 0) (.leaf 1))) (.leaf 2))))⟩,
  ⟨383, [
    ⟨[3, 3, 2, 0], [3, 5, 15, 75, 8775, 22815, 63375, 190125]⟩,
    ⟨[4, 2, 1, 1], [3, 5, 27, 135, 405, 1149, 155115, 403299, 1120275, 3360825]⟩
  ], .split 0 1 (.leaf 0) (.split 0 2 (.leaf 0) (.split 1 1 (.leaf 0) (.split 0 3 (.split 1 2 (.leaf 0) (.split 2 1 (.leaf 0) (.leaf 1))) (.leaf 2))))⟩
]

set_option maxRecDepth 12000 in
set_option maxHeartbeats 7500000 in
private theorem group3_5_13_8_checked : group3_5_13_8.all (checkBucket [3, 5, 13]) = true := by
  decide +kernel

private def group3_5_13 : List PrimeBucket := group3_5_13_0 ++ group3_5_13_1 ++ group3_5_13_2 ++ group3_5_13_3 ++ group3_5_13_4 ++ group3_5_13_5 ++ group3_5_13_6 ++ group3_5_13_7 ++ group3_5_13_8

private theorem group3_5_13_checked : group3_5_13.all (checkBucket [3, 5, 13]) = true := by
  simp [group3_5_13, List.all_append, group3_5_13_0_checked, group3_5_13_1_checked, group3_5_13_2_checked, group3_5_13_3_checked, group3_5_13_4_checked, group3_5_13_5_checked, group3_5_13_6_checked, group3_5_13_7_checked, group3_5_13_8_checked]

set_option maxRecDepth 12000 in
set_option maxHeartbeats 7500000 in
private theorem group3_5_13_covered : CoversLastPrimes 13 387 group3_5_13 := by
  unfold CoversLastPrimes
  decide +kernel

set_option maxRecDepth 4000 in
private theorem bound3_5_17 :
    checkRanges (checkPrefixLeaf [3, 5, 17] 255) (initialRanges [3, 5, 17])
      (.leaf 0) = true := by decide +kernel

private def group3_5_17_0 : List PrimeBucket := [
  ⟨19, [
    ⟨[3, 2, 1, 1], [3, 27, 95, 513, 11475, 24225, 72675]⟩,
    ⟨[2, 3, 1, 1], [9, 85, 969, 19125, 40375, 121125]⟩,
    ⟨[2, 2, 2, 1], [1, 5, 225, 475, 2907, 65025, 137275, 411825]⟩,
    ⟨[2, 2, 1, 2], [17, 25, 171, 3825, 72675, 153425, 460275]⟩,
    ⟨[5, 1, 1, 1], [3, 5, 171, 969, 20655, 43605, 130815]⟩,
    ⟨[4, 1, 2, 1], [1, 15, 27, 969, 5491, 117045, 247095, 741285]⟩,
    ⟨[4, 1, 1, 2], [3, 19, 361, 6885, 130815, 276165, 828495]⟩
  ], .split 0 1 (.leaf 0) (.split 0 2 (.split 1 1 (.leaf 0) (.split 1 2 (.split 2 1 (.split 3 1 (.leaf 0) (.leaf 4)) (.leaf 3)) (.leaf 2))) (.split 1 1 (.split 0 3 (.leaf 0) (.split 0 4 (.split 2 1 (.split 3 1 (.leaf 0) (.leaf 7)) (.leaf 6)) (.leaf 5))) (.leaf 1)))⟩,
  ⟨23, [
    ⟨[3, 2, 1, 1], [3, 5, 75, 3105, 11475, 29325, 87975]⟩,
    ⟨[2, 4, 2, 1], [3, 25, 1035, 10625, 439875, 1625625, 4154375, 12463125]⟩,
    ⟨[2, 3, 2, 2], [3, 9, 115, 4761, 48875, 2023425, 7477875, 19110125, 57330375]⟩
  ], .split 0 1 (.leaf 0) (.split 0 2 (.split 1 1 (.leaf 0) (.split 1 2 (.leaf 0) (.split 2 1 (.leaf 0) (.split 1 3 (.split 3 1 (.leaf 0) (.leaf 3)) (.leaf 2))))) (.split 1 1 (.leaf 0) (.leaf 1)))⟩,
  ⟨29, [
    ⟨[3, 2, 1, 1], [15, 725, 4437, 13311, 36975, 110925]⟩
  ], .split 0 1 (.leaf 0) (.split 0 2 (.leaf 0) (.split 1 1 (.leaf 0) (.leaf 1)))⟩,
  ⟨31, [
    ⟨[3, 2, 1, 1], [1, 15, 775, 4743, 14229, 39525, 118575]⟩
  ], .split 0 1 (.leaf 0) (.split 0 2 (.leaf 0) (.split 1 1 (.leaf 0) (.leaf 1)))⟩,
  ⟨37, [
    ⟨[4, 2, 1, 1], [5, 51, 2775, 16983, 50949, 141525, 424575]⟩,
    ⟨[3, 3, 1, 1], [3, 5, 85, 4625, 28305, 84915, 235875, 707625]⟩,
    ⟨[3, 2, 2, 1], [1, 25, 289, 15725, 96237, 288711, 801975, 2405925]⟩
  ], .split 0 1 (.leaf 0) (.split 0 2 (.leaf 0) (.split 1 1 (.leaf 0) (.split 0 3 (.split 1 2 (.split 2 1 (.leaf 0) (.leaf 3)) (.leaf 2)) (.leaf 1))))⟩,
  ⟨41, [
    ⟨[4, 2, 1, 1], [17, 45, 3075, 18819, 56457, 156825, 470475]⟩,
    ⟨[3, 3, 1, 1], [1, 17, 85, 5125, 31365, 94095, 261375, 784125]⟩,
    ⟨[3, 2, 2, 2], [9, 1275, 13005, 714425, 4372281, 13116843, 36435675, 109307025]⟩
  ], .split 0 1 (.leaf 0) (.split 0 2 (.leaf 0) (.split 1 1 (.leaf 0) (.split 0 3 (.split 1 2 (.split 2 1 (.leaf 0) (.split 3 1 (.leaf 0) (.leaf 3))) (.leaf 2)) (.leaf 1))))⟩,
  ⟨43, [
    ⟨[4, 2, 1, 1], [5, 9, 51, 3225, 19737, 59211, 164475, 493425]⟩,
    ⟨[3, 3, 1, 1], [1, 5, 17, 85, 5375, 32895, 98685, 274125, 822375]⟩
  ], .split 0 1 (.leaf 0) (.split 0 2 (.leaf 0) (.split 1 1 (.leaf 0) (.split 0 3 (.split 1 2 (.leaf 0) (.leaf 2)) (.leaf 1))))⟩,
  ⟨47, [
    ⟨[4, 2, 1, 1], [3, 17, 51, 3525, 21573, 64719, 179775, 539325]⟩,
    ⟨[3, 4, 1, 1], [1, 3, 125, 459, 29375, 179775, 539325, 1498125, 4494375]⟩,
    ⟨[3, 3, 2, 1], [9, 85, 459, 1445, 99875, 611235, 1833705, 5093625, 15280875]⟩,
    ⟨[3, 3, 1, 2], [1, 17, 235, 1275, 3995, 276125, 1689885, 5069655, 14082375, 42247125]⟩
  ], .split 0 1 (.leaf 0) (.split 0 2 (.leaf 0) (.split 1 1 (.leaf 0) (.split 0 3 (.split 1 2 (.leaf 0) (.split 2 1 (.split 1 3 (.split 3 1 (.leaf 0) (.leaf 4)) (.leaf 2)) (.leaf 3))) (.leaf 1))))⟩
]

set_option maxRecDepth 12000 in
set_option maxHeartbeats 7500000 in
private theorem group3_5_17_0_checked : group3_5_17_0.all (checkBucket [3, 5, 17]) = true := by
  decide +kernel

private def group3_5_17_1 : List PrimeBucket := [
  ⟨53, [
    ⟨[5, 2, 1, 1], [5, 9, 225, 11925, 72981, 218943, 608175, 1824525]⟩,
    ⟨[4, 3, 1, 1], [1, 5, 17, 375, 19875, 121635, 364905, 1013625, 3040875]⟩,
    ⟨[4, 2, 2, 1], [27, 1325, 67575, 413559, 1240677, 3446325, 10338975]⟩,
    ⟨[3, 3, 2, 1], [3, 125, 2125, 112625, 689265, 2067795, 5743875, 17231625]⟩
  ], .split 0 1 (.leaf 0) (.split 0 2 (.leaf 0) (.split 1 1 (.leaf 0) (.split 0 3 (.split 1 2 (.leaf 0) (.split 2 1 (.leaf 0) (.leaf 4))) (.split 1 2 (.split 0 4 (.split 2 1 (.leaf 0) (.leaf 3)) (.leaf 1)) (.leaf 2)))))⟩,
  ⟨59, [
    ⟨[5, 2, 1, 1], [1, 5, 17, 243, 13275, 81243, 243729, 677025, 2031075]⟩,
    ⟨[4, 3, 1, 1], [1, 17, 425, 22125, 135405, 406215, 1128375, 3385125]⟩,
    ⟨[4, 2, 2, 1], [3, 27, 1475, 75225, 460377, 1381131, 3836475, 11509425]⟩,
    ⟨[3, 5, 2, 1], [3, 295, 5015, 57375, 3134375, 19182375, 57547125, 159853125, 479559375]⟩,
    ⟨[3, 4, 3, 1], [1, 3, 59, 675, 13275, 199125, 10656875, 65220075, 195660225, 543500625, 1630501875]⟩,
    ⟨[3, 4, 2, 2], [3, 27, 3481, 59177, 677025, 36985625, 226352025, 679056075, 1886266875, 5658800625]⟩
  ], .split 0 1 (.leaf 0) (.split 0 2 (.leaf 0) (.split 1 1 (.leaf 0) (.split 0 3 (.split 1 2 (.leaf 0) (.split 2 1 (.leaf 0) (.split 1 3 (.leaf 0) (.split 1 4 (.split 3 1 (.split 2 2 (.leaf 0) (.leaf 5)) (.leaf 6)) (.leaf 4))))) (.split 1 2 (.split 0 4 (.split 2 1 (.leaf 0) (.leaf 3)) (.leaf 1)) (.leaf 2)))))⟩,
  ⟨61, [
    ⟨[4, 3, 1, 1], [1, 5, 27, 425, 22875, 139995, 419985, 1166625, 3499875]⟩,
    ⟨[6, 2, 1, 1], [3, 5, 51, 765, 41175, 251991, 755973, 2099925, 6299775]⟩,
    ⟨[5, 2, 2, 1], [17, 75, 4575, 233325, 1427949, 4283847, 11899575, 35698725]⟩,
    ⟨[4, 2, 3, 1], [9, 51, 459, 25925, 1322175, 8091711, 24275133, 67430925, 202292775]⟩,
    ⟨[4, 2, 2, 2], [1, 3, 27, 183, 1647, 93025, 4744275, 29034963, 87104889, 241958025, 725874075]⟩,
    ⟨[3, 5, 3, 2], [3, 11475, 221085, 4186125, 62791875, 3360528125, 20566432125, 61699296375, 171386934375, 514160803125]⟩
  ], .split 0 1 (.leaf 0) (.split 0 2 (.leaf 0) (.split 1 1 (.leaf 0) (.split 0 3 (.split 1 2 (.leaf 0) (.split 2 1 (.leaf 0) (.split 1 3 (.leaf 0) (.split 1 4 (.leaf 0) (.split 3 1 (.leaf 0) (.split 2 2 (.leaf 0) (.leaf 6))))))) (.split 1 2 (.split 0 4 (.split 2 1 (.leaf 0) (.split 3 1 (.split 2 2 (.leaf 0) (.leaf 4)) (.leaf 5))) (.split 2 1 (.split 0 5 (.leaf 0) (.leaf 2)) (.leaf 3))) (.leaf 1)))))⟩,
  ⟨67, [
    ⟨[4, 3, 1, 1], [3, 5, 375, 6885, 172125, 461295, 1281375, 3844125]⟩,
    ⟨[5, 2, 2, 1], [1, 9, 67, 3825, 70227, 1755675, 4705209, 13070025, 39210075]⟩
  ], .split 0 1 (.leaf 0) (.split 0 2 (.leaf 0) (.split 1 1 (.leaf 0) (.split 0 3 (.leaf 0) (.split 1 2 (.split 0 4 (.leaf 0) (.split 2 1 (.leaf 0) (.leaf 2))) (.leaf 1)))))⟩,
  ⟨71, [
    ⟨[4, 3, 1, 1], [1, 85, 1917, 15975, 172125, 488835, 1357875, 4073625]⟩,
    ⟨[5, 2, 2, 1], [1, 25, 2295, 18105, 162945, 1755675, 4986117, 13850325, 41550975]⟩
  ], .split 0 1 (.leaf 0) (.split 0 2 (.leaf 0) (.split 1 1 (.leaf 0) (.split 0 3 (.leaf 0) (.split 1 2 (.split 0 4 (.leaf 0) (.split 2 1 (.leaf 0) (.leaf 2))) (.leaf 1)))))⟩,
  ⟨73, [
    ⟨[4, 3, 1, 1], [3, 5, 375, 3825, 19125, 172125, 502605, 1396125, 4188375]⟩,
    ⟨[5, 2, 2, 1], [1, 3, 73, 3825, 39015, 195075, 1755675, 5126571, 14240475, 42721425]⟩
  ], .split 0 1 (.leaf 0) (.split 0 2 (.leaf 0) (.split 1 1 (.leaf 0) (.split 0 3 (.leaf 0) (.split 1 2 (.split 0 4 (.leaf 0) (.split 2 1 (.leaf 0) (.leaf 2))) (.leaf 1)))))⟩,
  ⟨79, [
    ⟨[5, 3, 1, 1], [1, 5, 395, 1377, 88875, 543915, 1631745, 4532625, 13597875]⟩,
    ⟨[4, 4, 1, 1], [1, 15, 27, 625, 2295, 148125, 906525, 2719575, 7554375, 22663125]⟩,
    ⟨[4, 3, 2, 1], [45, 153, 9875, 503625, 3082185, 9246555, 25684875, 77054625]⟩,
    ⟨[7, 2, 2, 1], [3, 17, 27, 153, 867, 53325, 2719575, 16643799, 49931397, 138698325, 416094975]⟩,
    ⟨[6, 2, 3, 1], [9, 25, 85, 5925, 302175, 15410925, 94314861, 282944583, 785957175, 2357871525]⟩,
    ⟨[6, 2, 2, 2], [1, 51, 289, 4335, 23409, 1404225, 71615475, 438286707, 1314860121, 3652389225, 10957167675]⟩
  ], .split 0 1 (.leaf 0) (.split 0 2 (.leaf 0) (.split 1 1 (.leaf 0) (.split 0 3 (.leaf 0) (.split 1 2 (.split 0 4 (.leaf 0) (.split 2 1 (.leaf 0) (.split 0 5 (.leaf 0) (.split 0 6 (.split 2 2 (.split 3 1 (.leaf 0) (.leaf 6)) (.leaf 5)) (.leaf 4))))) (.split 0 4 (.split 2 1 (.split 1 3 (.leaf 0) (.leaf 2)) (.leaf 3)) (.leaf 1))))))⟩,
  ⟨83, [
    ⟨[5, 3, 1, 1], [5, 27, 425, 1411, 93375, 571455, 1714365, 4762125, 14286375]⟩,
    ⟨[4, 4, 1, 1], [3, 5, 45, 765, 2295, 155625, 952425, 2857275, 7936875, 23810625]⟩,
    ⟨[4, 3, 2, 1], [1, 3, 51, 153, 10375, 529125, 3238245, 9714735, 26985375, 80956125]⟩,
    ⟨[7, 2, 3, 2], [1, 3, 9, 45, 153, 6225, 24565, 1550025, 79051275, 4031615025, 24673483953, 74020451859, 205612366275, 616837098825]⟩,
    ⟨[9, 2, 3, 1], [5, 9, 747, 2601, 168075, 8571825, 437163075, 2675438019, 8026314057, 22295316825, 66885950475]⟩
  ], .split 0 1 (.leaf 0) (.split 0 2 (.leaf 0) (.split 1 1 (.leaf 0) (.split 0 3 (.leaf 0) (.split 1 2 (.split 0 4 (.leaf 0) (.split 2 1 (.leaf 0) (.split 0 5 (.leaf 0) (.split 0 6 (.leaf 0) (.split 0 7 (.split 2 2 (.leaf 0) (.split 3 1 (.leaf 0) (.leaf 4))) (.split 2 2 (.leaf 0) (.split 3 1 (.split 0 8 (.leaf 0) (.leaf 5)) (.leaf 4)))))))) (.split 0 4 (.split 2 1 (.split 1 3 (.leaf 0) (.leaf 2)) (.leaf 3)) (.leaf 1))))))⟩
]

set_option maxRecDepth 12000 in
set_option maxHeartbeats 7500000 in
private theorem group3_5_17_1_checked : group3_5_17_1.all (checkBucket [3, 5, 17]) = true := by
  decide +kernel

private def group3_5_17_2 : List PrimeBucket := [
  ⟨89, [
    ⟨[5, 3, 1, 1], [1, 3, 27, 459, 1513, 100125, 612765, 1838295, 5106375, 15319125]⟩,
    ⟨[4, 3, 2, 1], [1, 3, 15, 51, 153, 11125, 567375, 3472335, 10417005, 28936125, 86808375]⟩
  ], .split 0 1 (.leaf 0) (.split 0 2 (.leaf 0) (.split 1 1 (.leaf 0) (.split 0 3 (.leaf 0) (.split 1 2 (.leaf 0) (.split 0 4 (.split 2 1 (.leaf 0) (.leaf 2)) (.leaf 1))))))⟩,
  ⟨97, [
    ⟨[4, 3, 2, 1], [1, 17, 225, 12125, 618375, 3784455, 11353365, 31537125, 94611375]⟩,
    ⟨[6, 3, 1, 1], [3, 17, 153, 6375, 327375, 2003535, 6010605, 16696125, 50088375]⟩,
    ⟨[5, 4, 1, 1], [1, 5, 27, 255, 10625, 545625, 3339225, 10017675, 27826875, 83480625]⟩,
    ⟨[5, 3, 1, 2], [1, 3, 17, 125, 485, 4947, 206125, 10585125, 64780965, 194342895, 539841375, 1619524125]⟩
  ], .split 0 1 (.leaf 0) (.split 0 2 (.leaf 0) (.split 1 1 (.leaf 0) (.split 0 3 (.leaf 0) (.split 1 2 (.leaf 0) (.split 0 4 (.split 2 1 (.leaf 0) (.leaf 1)) (.split 2 1 (.split 0 5 (.split 1 3 (.split 3 1 (.leaf 0) (.leaf 4)) (.leaf 3)) (.leaf 2)) (.leaf 1)))))))⟩,
  ⟨101, [
    ⟨[4, 3, 2, 1], [1, 27, 225, 12625, 643875, 3940515, 11821545, 32837625, 98512875]⟩,
    ⟨[6, 3, 1, 1], [1, 17, 425, 6375, 340875, 2086155, 6258465, 17384625, 52153875]⟩,
    ⟨[5, 4, 1, 1], [3, 9, 51, 675, 10625, 568125, 3476925, 10430775, 28974375, 86923125]⟩
  ], .split 0 1 (.leaf 0) (.split 0 2 (.leaf 0) (.split 1 1 (.leaf 0) (.split 0 3 (.leaf 0) (.split 1 2 (.leaf 0) (.split 0 4 (.split 2 1 (.leaf 0) (.leaf 1)) (.split 2 1 (.split 0 5 (.split 1 3 (.leaf 0) (.leaf 3)) (.leaf 2)) (.leaf 1)))))))⟩,
  ⟨103, [
    ⟨[6, 3, 1, 1], [17, 51, 6885, 347625, 2127465, 6382395, 17728875, 53186625]⟩,
    ⟨[5, 4, 1, 1], [1, 9, 103, 11475, 579375, 3545775, 10637325, 29548125, 88644375]⟩,
    ⟨[5, 3, 2, 1], [3, 5, 375, 39015, 1969875, 12055635, 36166905, 100463625, 301390875]⟩,
    ⟨[4, 4, 2, 1], [1, 3, 9, 625, 65025, 3283125, 20092725, 60278175, 167439375, 502318125]⟩,
    ⟨[4, 3, 3, 1], [1, 15, 27, 2125, 221085, 11162625, 68315265, 204945795, 569293875, 1707881625]⟩
  ], .split 0 1 (.leaf 0) (.split 0 2 (.leaf 0) (.split 1 1 (.leaf 0) (.split 0 3 (.leaf 0) (.split 1 2 (.leaf 0) (.split 0 4 (.split 2 1 (.leaf 0) (.split 1 3 (.split 2 2 (.leaf 0) (.leaf 5)) (.leaf 4))) (.split 2 1 (.split 0 5 (.split 1 3 (.leaf 0) (.leaf 2)) (.leaf 1)) (.leaf 3)))))))⟩,
  ⟨107, [
    ⟨[5, 4, 1, 1], [1, 27, 535, 11475, 601875, 3683475, 11050425, 30695625, 92086875]⟩,
    ⟨[5, 3, 2, 1], [1, 3, 9, 25, 765, 40125, 2046375, 12523815, 37571445, 104365125, 313095375]⟩,
    ⟨[4, 4, 2, 1], [3, 9, 51, 1275, 66875, 3410625, 20873025, 62619075, 173941875, 521825625]⟩,
    ⟨[7, 3, 1, 1], [5, 45, 963, 20655, 1083375, 6630255, 19890765, 55252125, 165756375]⟩
  ], .split 0 1 (.leaf 0) (.split 0 2 (.leaf 0) (.split 1 1 (.leaf 0) (.split 0 3 (.leaf 0) (.split 1 2 (.leaf 0) (.split 0 4 (.split 2 1 (.leaf 0) (.split 1 3 (.leaf 0) (.leaf 3))) (.split 2 1 (.split 0 5 (.split 1 3 (.leaf 0) (.leaf 1)) (.split 1 3 (.split 0 6 (.leaf 0) (.leaf 4)) (.leaf 1))) (.leaf 2)))))))⟩,
  ⟨109, [
    ⟨[5, 4, 1, 1], [1, 5, 17, 765, 11475, 613125, 3752325, 11256975, 31269375, 93808125]⟩,
    ⟨[5, 3, 2, 1], [3, 5, 45, 765, 40875, 2084625, 12757905, 38273715, 106315875, 318947625]⟩,
    ⟨[4, 4, 2, 1], [3, 85, 1275, 68125, 3474375, 21263175, 63789525, 177193125, 531579375]⟩,
    ⟨[8, 3, 1, 1], [1, 3, 9, 109, 4131, 61965, 3310875, 20262555, 60787665, 168854625, 506563875]⟩,
    ⟨[7, 3, 1, 2], [1, 3, 25, 255, 4131, 150093, 2251395, 120295125, 736206165, 2208618495, 6135051375, 18405154125]⟩
  ], .split 0 1 (.leaf 0) (.split 0 2 (.leaf 0) (.split 1 1 (.leaf 0) (.split 0 3 (.leaf 0) (.split 1 2 (.leaf 0) (.split 0 4 (.split 2 1 (.leaf 0) (.split 1 3 (.leaf 0) (.leaf 3))) (.split 2 1 (.split 0 5 (.split 1 3 (.leaf 0) (.leaf 1)) (.split 1 3 (.split 0 6 (.leaf 0) (.split 0 7 (.split 3 1 (.leaf 0) (.leaf 5)) (.leaf 4))) (.leaf 1))) (.leaf 2)))))))⟩,
  ⟨113, [
    ⟨[5, 3, 2, 1], [3, 5, 75, 765, 42375, 2161125, 13226085, 39678255, 110217375, 330652125]⟩,
    ⟨[4, 4, 2, 1], [9, 27, 1377, 70625, 3601875, 22043475, 66130425, 183695625, 551086875]⟩,
    ⟨[6, 4, 1, 1], [17, 51, 3645, 34425, 1906875, 11670075, 35010225, 97250625, 291751875]⟩,
    ⟨[5, 6, 1, 1], [1, 3, 15, 85, 459, 30375, 286875, 15890625, 97250625, 291751875, 810421875, 2431265625]⟩,
    ⟨[5, 5, 1, 2], [1, 5, 17, 1215, 11475, 686475, 6483375, 359128125, 2197864125, 6593592375, 18315534375, 54946603125]⟩
  ], .split 0 1 (.leaf 0) (.split 0 2 (.leaf 0) (.split 1 1 (.leaf 0) (.split 0 3 (.leaf 0) (.split 1 2 (.leaf 0) (.split 0 4 (.split 2 1 (.leaf 0) (.split 1 3 (.leaf 0) (.leaf 2))) (.split 2 1 (.split 0 5 (.split 1 3 (.leaf 0) (.split 1 4 (.leaf 0) (.split 1 5 (.split 3 1 (.leaf 0) (.leaf 5)) (.leaf 4)))) (.split 1 3 (.leaf 0) (.leaf 3))) (.leaf 1)))))))⟩,
  ⟨127, [
    ⟨[5, 3, 2, 1], [1, 85, 867, 47625, 2428875, 14864715, 44594145, 123872625, 371617875]⟩,
    ⟨[8, 4, 1, 1], [5, 45, 153, 1377, 12393, 61965, 309825, 19288125, 118043325, 354129975, 983694375, 2951083125]⟩,
    ⟨[7, 5, 1, 1], [3, 5, 75, 255, 2295, 12393, 103275, 524637, 32146875, 196738875, 590216625, 1639490625, 4918471875]⟩,
    ⟨[7, 4, 1, 2], [5, 765, 4131, 61965, 524637, 2623185, 13115925, 816530625, 4997167425, 14991502275, 41643061875, 124929185625]⟩,
    ⟨[6, 5, 1, 2], [3, 5, 1275, 6885, 103275, 524637, 4371975, 22209633, 1360884375, 8328612375, 24985837125, 69405103125, 208215309375]⟩,
    ⟨[6, 7, 1, 1], [3, 5, 1275, 6885, 103275, 874395, 4371975, 267890625, 1639490625, 4918471875, 13662421875, 40987265625]⟩
  ], .split 0 1 (.leaf 0) (.split 0 2 (.leaf 0) (.split 1 1 (.leaf 0) (.split 0 3 (.leaf 0) (.split 1 2 (.leaf 0) (.split 0 4 (.leaf 0) (.split 2 1 (.split 0 5 (.leaf 0) (.split 1 3 (.leaf 0) (.split 0 6 (.split 1 4 (.leaf 0) (.split 1 5 (.split 3 1 (.leaf 0) (.leaf 5)) (.split 3 1 (.split 1 6 (.leaf 0) (.leaf 6)) (.leaf 5)))) (.split 1 4 (.split 0 7 (.split 3 1 (.leaf 0) (.leaf 4)) (.leaf 2)) (.leaf 3))))) (.leaf 1)))))))⟩
]

set_option maxRecDepth 12000 in
set_option maxHeartbeats 7500000 in
private theorem group3_5_17_2_checked : group3_5_17_2.all (checkBucket [3, 5, 17]) = true := by
  decide +kernel

private def group3_5_17_3 : List PrimeBucket := [
  ⟨131, [
    ⟨[5, 3, 2, 1], [1, 3, 27, 85, 867, 49125, 2505375, 15332895, 45998685, 127774125, 383322375]⟩,
    ⟨[7, 5, 1, 1], [17, 51, 459, 18225, 103275, 541161, 33159375, 202935375, 608806125, 1691128125, 5073384375]⟩
  ], .split 0 1 (.leaf 0) (.split 0 2 (.leaf 0) (.split 1 1 (.leaf 0) (.split 0 3 (.leaf 0) (.split 1 2 (.leaf 0) (.split 0 4 (.leaf 0) (.split 2 1 (.split 0 5 (.leaf 0) (.split 1 3 (.leaf 0) (.split 0 6 (.leaf 0) (.split 1 4 (.leaf 0) (.leaf 2))))) (.leaf 1)))))))⟩,
  ⟨137, [
    ⟨[5, 3, 2, 1], [3, 5, 153, 867, 51375, 2620125, 16035165, 48105495, 133626375, 400879125]⟩
  ], .split 0 1 (.leaf 0) (.split 0 2 (.leaf 0) (.split 1 1 (.leaf 0) (.split 0 3 (.leaf 0) (.split 1 2 (.leaf 0) (.split 0 4 (.leaf 0) (.split 2 1 (.leaf 0) (.leaf 1)))))))⟩,
  ⟨139, [
    ⟨[5, 3, 2, 1], [1, 5, 17, 153, 867, 52125, 2658375, 16269255, 48807765, 135577125, 406731375]⟩
  ], .split 0 1 (.leaf 0) (.split 0 2 (.leaf 0) (.split 1 1 (.leaf 0) (.split 0 3 (.leaf 0) (.split 1 2 (.leaf 0) (.split 0 4 (.leaf 0) (.split 2 1 (.leaf 0) (.leaf 1)))))))⟩,
  ⟨149, [
    ⟨[6, 3, 2, 1], [1, 5, 17, 729, 2601, 167625, 8548875, 52319115, 156957345, 435992625, 1307977875]⟩,
    ⟨[5, 4, 2, 1], [1, 3, 9, 25, 1215, 4335, 279375, 14248125, 87198525, 261595575, 726654375, 2179963125]⟩
  ], .split 0 1 (.leaf 0) (.split 0 2 (.leaf 0) (.split 1 1 (.leaf 0) (.split 0 3 (.leaf 0) (.split 1 2 (.leaf 0) (.split 0 4 (.leaf 0) (.split 2 1 (.leaf 0) (.split 0 5 (.split 1 3 (.leaf 0) (.leaf 2)) (.leaf 1))))))))⟩,
  ⟨151, [
    ⟨[6, 3, 2, 1], [1, 5, 17, 1125, 57375, 8778375, 53021385, 159064155, 441844875, 1325534625]⟩,
    ⟨[5, 4, 2, 1], [1, 3, 9, 25, 1875, 95625, 14630625, 88368975, 265106925, 736408125, 2209224375]⟩
  ], .split 0 1 (.leaf 0) (.split 0 2 (.leaf 0) (.split 1 1 (.leaf 0) (.split 0 3 (.leaf 0) (.split 1 2 (.leaf 0) (.split 0 4 (.leaf 0) (.split 2 1 (.leaf 0) (.split 0 5 (.split 1 3 (.leaf 0) (.leaf 2)) (.leaf 1))))))))⟩,
  ⟨157, [
    ⟨[6, 3, 2, 1], [1, 157, 3375, 176625, 9007875, 55128195, 165384585, 459401625, 1378204875]⟩,
    ⟨[5, 4, 2, 1], [3, 5, 255, 5625, 294375, 15013125, 91880325, 275640975, 765669375, 2297008125]⟩
  ], .split 0 1 (.leaf 0) (.split 0 2 (.leaf 0) (.split 1 1 (.leaf 0) (.split 0 3 (.leaf 0) (.split 1 2 (.leaf 0) (.split 0 4 (.leaf 0) (.split 2 1 (.leaf 0) (.split 0 5 (.split 1 3 (.leaf 0) (.leaf 2)) (.leaf 1))))))))⟩,
  ⟨163, [
    ⟨[5, 4, 2, 1], [1, 3, 9, 25, 6075, 305625, 15586875, 95391675, 286175025, 794930625, 2384791875]⟩,
    ⟨[7, 3, 2, 1], [17, 51, 10935, 550125, 28056375, 171705015, 515115045, 1430875125, 4292625375]⟩,
    ⟨[6, 3, 3, 1], [3, 5, 375, 61965, 3117375, 158986125, 972995085, 2918985255, 8108292375, 24324877125]⟩
  ], .split 0 1 (.leaf 0) (.split 0 2 (.leaf 0) (.split 1 1 (.leaf 0) (.split 0 3 (.leaf 0) (.split 1 2 (.leaf 0) (.split 0 4 (.leaf 0) (.split 2 1 (.leaf 0) (.split 0 5 (.split 1 3 (.leaf 0) (.leaf 1)) (.split 1 3 (.split 0 6 (.split 2 2 (.leaf 0) (.leaf 3)) (.leaf 2)) (.leaf 1)))))))))⟩,
  ⟨167, [
    ⟨[5, 4, 2, 1], [1, 3, 17, 167, 6075, 313125, 15969375, 97732575, 293197725, 814438125, 2443314375]⟩,
    ⟨[7, 3, 2, 1], [1, 3, 45, 289, 10935, 563625, 28744875, 175918635, 527755905, 1465988625, 4397965875]⟩,
    ⟨[6, 3, 3, 2], [1, 3, 17, 167, 6075, 202905, 10458375, 533377125, 27202233375, 166477668255, 499433004765, 1387313902125, 4161941706375]⟩
  ], .split 0 1 (.leaf 0) (.split 0 2 (.leaf 0) (.split 1 1 (.leaf 0) (.split 0 3 (.leaf 0) (.split 1 2 (.leaf 0) (.split 0 4 (.leaf 0) (.split 2 1 (.leaf 0) (.split 0 5 (.split 1 3 (.leaf 0) (.leaf 1)) (.split 1 3 (.split 0 6 (.split 2 2 (.leaf 0) (.split 3 1 (.leaf 0) (.leaf 3))) (.leaf 2)) (.leaf 1)))))))))⟩
]

set_option maxRecDepth 12000 in
set_option maxHeartbeats 7500000 in
private theorem group3_5_17_3_checked : group3_5_17_3.all (checkBucket [3, 5, 17]) = true := by
  decide +kernel

private def group3_5_17_4 : List PrimeBucket := [
  ⟨173, [
    ⟨[6, 4, 2, 1], [1, 3, 45, 289, 16875, 975375, 49629375, 303731775, 911195325, 2531098125, 7593294375]⟩,
    ⟨[5, 5, 2, 1], [17, 27, 519, 28125, 1625625, 82715625, 506219625, 1518658875, 4218496875, 12655490625]⟩,
    ⟨[5, 4, 3, 1], [1, 3, 9, 25, 1875, 95625, 5527125, 281233125, 1721146725, 5163440175, 14342889375, 43028668125]⟩,
    ⟨[7, 3, 3, 1], [17, 51, 3375, 172125, 9948825, 506219625, 3098064105, 9294192315, 25817200875, 77451602625]⟩,
    ⟨[9, 3, 2, 1], [1, 5, 17, 243, 1557, 91125, 5267025, 267998625, 1640151585, 4920454755, 13667929875, 41003789625]⟩,
    ⟨[8, 3, 2, 2], [1, 5, 17, 243, 1557, 91125, 5267025, 303731775, 15454587375, 94582074735, 283746224205, 788183956125, 2364551868375]⟩
  ], .split 0 1 (.leaf 0) (.split 0 2 (.leaf 0) (.split 1 1 (.leaf 0) (.split 0 3 (.leaf 0) (.split 1 2 (.leaf 0) (.split 0 4 (.leaf 0) (.split 2 1 (.leaf 0) (.split 0 5 (.split 1 3 (.leaf 0) (.split 1 4 (.split 2 2 (.leaf 0) (.leaf 3)) (.leaf 2))) (.split 1 3 (.split 0 6 (.leaf 0) (.split 0 7 (.split 2 2 (.leaf 0) (.leaf 4)) (.split 2 2 (.split 0 8 (.split 3 1 (.leaf 0) (.leaf 6)) (.leaf 5)) (.leaf 4)))) (.leaf 1)))))))))⟩,
  ⟨179, [
    ⟨[6, 4, 2, 1], [1, 5, 27, 85, 895, 19125, 1006875, 51350625, 314265825, 942797475, 2618881875, 7856645625]⟩,
    ⟨[5, 5, 2, 1], [1, 25, 51, 1611, 31875, 1678125, 85584375, 523776375, 1571329125, 4364803125, 13094409375]⟩,
    ⟨[9, 3, 3, 1], [3, 17, 153, 6075, 1842375, 92431125, 4713987375, 28849602735, 86548808205, 240413356125, 721240068375]⟩,
    ⟨[8, 3, 4, 1], [3, 5, 75, 895, 34425, 10440125, 523776375, 26712595125, 163481082165, 490443246495, 1362342351375, 4087027054125]⟩,
    ⟨[8, 3, 3, 2], [9, 153, 4131, 368475, 109928375, 5515057125, 281267913375, 1721359629855, 5164078889565, 14344663582125, 43033990746375]⟩
  ], .split 0 1 (.leaf 0) (.split 0 2 (.leaf 0) (.split 1 1 (.leaf 0) (.split 0 3 (.leaf 0) (.split 1 2 (.leaf 0) (.split 0 4 (.leaf 0) (.split 2 1 (.leaf 0) (.split 0 5 (.split 1 3 (.leaf 0) (.split 1 4 (.leaf 0) (.leaf 2))) (.split 1 3 (.split 0 6 (.leaf 0) (.split 0 7 (.leaf 0) (.split 2 2 (.leaf 0) (.split 0 8 (.split 3 1 (.split 2 3 (.leaf 0) (.leaf 4)) (.leaf 5)) (.leaf 3))))) (.leaf 1)))))))))⟩,
  ⟨181, [
    ⟨[6, 4, 2, 1], [1, 5, 17, 1215, 19125, 1018125, 51924375, 317777175, 953331525, 2648143125, 7944429375]⟩,
    ⟨[5, 6, 2, 1], [3, 5, 27, 153, 10125, 159375, 8484375, 432703125, 2648143125, 7944429375, 22067859375, 66203578125]⟩,
    ⟨[5, 5, 3, 1], [1, 3, 9, 675, 10625, 565625, 28846875, 1471190625, 9003686625, 27011059875, 75030721875, 225092165625]⟩,
    ⟨[10, 3, 3, 2], [1, 25, 51, 2601, 663255, 13942125, 1000409625, 50750884125, 2588295090375, 15840365953095, 47521097859285, 132003049609125, 396009148827375]⟩,
    ⟨[9, 3, 4, 2], [9, 425, 14739, 3758445, 79005375, 5668987875, 287588343375, 14667005512125, 89762073734205, 269286221202615, 748017281118375, 2244051843355125]⟩
  ], .split 0 1 (.leaf 0) (.split 0 2 (.leaf 0) (.split 1 1 (.leaf 0) (.split 0 3 (.leaf 0) (.split 1 2 (.leaf 0) (.split 0 4 (.leaf 0) (.split 2 1 (.leaf 0) (.split 0 5 (.split 1 3 (.leaf 0) (.split 1 4 (.leaf 0) (.split 2 2 (.split 1 5 (.leaf 0) (.leaf 2)) (.leaf 3)))) (.split 1 3 (.split 0 6 (.leaf 0) (.split 0 7 (.leaf 0) (.split 2 2 (.leaf 0) (.split 0 8 (.leaf 0) (.split 3 1 (.leaf 0) (.split 0 9 (.split 2 3 (.leaf 0) (.leaf 5)) (.leaf 4))))))) (.leaf 1)))))))))⟩,
  ⟨191, [
    ⟨[6, 4, 2, 1], [17, 51, 765, 20655, 1074375, 54793125, 335333925, 1006001775, 2794449375, 8383348125]⟩
  ], .split 0 1 (.leaf 0) (.split 0 2 (.leaf 0) (.split 1 1 (.leaf 0) (.split 0 3 (.leaf 0) (.split 1 2 (.leaf 0) (.split 0 4 (.leaf 0) (.split 2 1 (.leaf 0) (.split 0 5 (.leaf 0) (.split 1 3 (.leaf 0) (.leaf 1)))))))))⟩,
  ⟨193, [
    ⟨[6, 4, 2, 1], [1, 3, 9, 25, 21675, 1085625, 55366875, 338845275, 1016535825, 2823710625, 8471131875]⟩
  ], .split 0 1 (.leaf 0) (.split 0 2 (.leaf 0) (.split 1 1 (.leaf 0) (.split 0 3 (.leaf 0) (.split 1 2 (.leaf 0) (.split 0 4 (.leaf 0) (.split 2 1 (.leaf 0) (.split 0 5 (.leaf 0) (.split 1 3 (.leaf 0) (.leaf 1)))))))))⟩,
  ⟨197, [
    ⟨[6, 4, 2, 1], [1, 3, 25, 459, 21675, 1108125, 56514375, 345867975, 1037603925, 2882233125, 8646699375]⟩
  ], .split 0 1 (.leaf 0) (.split 0 2 (.leaf 0) (.split 1 1 (.leaf 0) (.split 0 3 (.leaf 0) (.split 1 2 (.leaf 0) (.split 0 4 (.leaf 0) (.split 2 1 (.leaf 0) (.split 0 5 (.leaf 0) (.split 1 3 (.leaf 0) (.leaf 1)))))))))⟩,
  ⟨199, [
    ⟨[6, 4, 2, 1], [1, 3, 9, 25, 675, 21675, 1119375, 57088125, 349379325, 1048137975, 2911494375, 8734483125]⟩
  ], .split 0 1 (.leaf 0) (.split 0 2 (.leaf 0) (.split 1 1 (.leaf 0) (.split 0 3 (.leaf 0) (.split 1 2 (.leaf 0) (.split 0 4 (.leaf 0) (.split 2 1 (.leaf 0) (.split 0 5 (.leaf 0) (.split 1 3 (.leaf 0) (.leaf 1)))))))))⟩,
  ⟨211, [
    ⟨[7, 4, 2, 1], [9, 25, 85, 867, 70227, 3560625, 181591875, 1111342275, 3334026825, 9261185625, 27783556875]⟩,
    ⟨[6, 5, 2, 1], [45, 153, 1445, 117045, 5934375, 302653125, 1852237125, 5556711375, 15435309375, 46305928125]⟩,
    ⟨[6, 4, 3, 1], [1, 3, 17, 289, 5275, 397953, 20176875, 1029020625, 6297606225, 18892818675, 52480051875, 157440155625]⟩
  ], .split 0 1 (.leaf 0) (.split 0 2 (.leaf 0) (.split 1 1 (.leaf 0) (.split 0 3 (.leaf 0) (.split 1 2 (.leaf 0) (.split 0 4 (.leaf 0) (.split 2 1 (.leaf 0) (.split 0 5 (.leaf 0) (.split 1 3 (.leaf 0) (.split 0 6 (.split 1 4 (.split 2 2 (.leaf 0) (.leaf 3)) (.leaf 2)) (.leaf 1))))))))))⟩
]

set_option maxRecDepth 12000 in
set_option maxHeartbeats 7500000 in
private theorem group3_5_17_4_checked : group3_5_17_4.all (checkBucket [3, 5, 17]) = true := by
  decide +kernel

private def group3_5_17_5 : List PrimeBucket := [
  ⟨223, [
    ⟨[7, 5, 2, 1], [3, 5, 27, 289, 1445, 23409, 351135, 18815625, 959596875, 5872732875, 17618198625, 48939440625, 146818321875]⟩,
    ⟨[7, 4, 3, 1], [1, 3, 9, 51, 459, 24565, 1254375, 63973125, 3262629375, 19967291775, 59901875325, 166394098125, 499182294375]⟩,
    ⟨[6, 5, 3, 1], [17, 27, 153, 2601, 39015, 2090625, 106621875, 5437715625, 33278819625, 99836458875, 277323496875, 831970490625]⟩,
    ⟨[9, 4, 2, 1], [5, 225, 6075, 39015, 632043, 33868125, 1727274375, 10570919175, 31712757525, 88090993125, 264272979375]⟩,
    ⟨[8, 4, 2, 2], [5, 9, 135, 459, 20655, 2926125, 47403225, 2517530625, 128394061875, 785771658675, 2357314976025, 6548097155625, 19644291466875]⟩
  ], .split 0 1 (.leaf 0) (.split 0 2 (.leaf 0) (.split 1 1 (.leaf 0) (.split 0 3 (.leaf 0) (.split 1 2 (.leaf 0) (.split 0 4 (.leaf 0) (.split 2 1 (.leaf 0) (.split 0 5 (.leaf 0) (.split 1 3 (.leaf 0) (.split 0 6 (.split 1 4 (.leaf 0) (.split 2 2 (.leaf 0) (.leaf 3))) (.split 1 4 (.split 0 7 (.split 2 2 (.leaf 0) (.leaf 2)) (.split 2 2 (.split 0 8 (.split 3 1 (.leaf 0) (.leaf 5)) (.leaf 4)) (.leaf 2))) (.leaf 1)))))))))))⟩,
  ⟨227, [
    ⟨[7, 5, 2, 1], [3, 5, 45, 31875, 351135, 19153125, 976809375, 5978073375, 17934220125, 49817278125, 149451834375]⟩,
    ⟨[8, 4, 3, 1], [1, 27, 289, 2601, 73695, 3830625, 195361875, 9963455625, 60976348425, 182929045275, 508136236875, 1524408710625]⟩,
    ⟨[7, 4, 4, 1], [1, 3, 25, 681, 7803, 425625, 21706875, 1107050625, 56459581875, 345532641075, 1036597923225, 2879438675625, 8638316026875]⟩,
    ⟨[7, 4, 3, 2], [1, 5, 81, 2187, 7803, 210681, 5576255, 289850625, 14782381875, 753901475625, 4613877030825, 13841631092475, 38448975256875, 115346925770625]⟩,
    ⟨[6, 7, 3, 1], [1, 5, 27, 10625, 1053405, 53203125, 2713359375, 138381328125, 846893728125, 2540681184375, 7057447734375, 21172343203125]⟩,
    ⟨[6, 6, 4, 1], [1, 25, 85, 36125, 3581577, 180890625, 9225421875, 470496515625, 2879438675625, 8638316026875, 23995322296875, 71985966890625]⟩,
    ⟨[6, 6, 3, 2], [1, 3, 27, 1445, 482375, 47824587, 2415421875, 123186515625, 6282512296875, 38448975256875, 115346925770625, 320408127140625, 961224381421875]⟩
  ], .split 0 1 (.leaf 0) (.split 0 2 (.leaf 0) (.split 1 1 (.leaf 0) (.split 0 3 (.leaf 0) (.split 1 2 (.leaf 0) (.split 0 4 (.leaf 0) (.split 2 1 (.leaf 0) (.split 0 5 (.leaf 0) (.split 1 3 (.leaf 0) (.split 0 6 (.split 1 4 (.leaf 0) (.split 2 2 (.leaf 0) (.split 1 5 (.leaf 0) (.split 3 1 (.split 1 6 (.split 2 3 (.leaf 0) (.leaf 6)) (.leaf 5)) (.leaf 7))))) (.split 1 4 (.split 0 7 (.split 2 2 (.leaf 0) (.split 3 1 (.split 2 3 (.leaf 0) (.leaf 3)) (.leaf 4))) (.split 2 2 (.leaf 0) (.leaf 2))) (.leaf 1)))))))))))⟩,
  ⟨229, [
    ⟨[7, 5, 2, 1], [1, 5, 17, 243, 35037, 351135, 19321875, 985415625, 6030743625, 18092230875, 50256196875, 150768590625]⟩,
    ⟨[8, 4, 3, 1], [5, 153, 3435, 73695, 3864375, 197083125, 10051239375, 61513584975, 184540754925, 512613208125, 1537839624375]⟩,
    ⟨[6, 7, 4, 2], [1, 25, 153, 2295, 24565, 1193859, 76765625, 4100905665, 208944609375, 10656175078125, 543464928984375, 3326005365384375, 9978016096153125, 27716711378203125, 83150134134609375]⟩
  ], .split 0 1 (.leaf 0) (.split 0 2 (.leaf 0) (.split 1 1 (.leaf 0) (.split 0 3 (.leaf 0) (.split 1 2 (.leaf 0) (.split 0 4 (.leaf 0) (.split 2 1 (.leaf 0) (.split 0 5 (.leaf 0) (.split 1 3 (.leaf 0) (.split 0 6 (.split 1 4 (.leaf 0) (.split 2 2 (.leaf 0) (.split 1 5 (.leaf 0) (.split 3 1 (.leaf 0) (.split 1 6 (.leaf 0) (.split 2 3 (.leaf 0) (.leaf 3))))))) (.split 1 4 (.split 0 7 (.leaf 0) (.split 2 2 (.leaf 0) (.leaf 2))) (.leaf 1)))))))))))⟩,
  ⟨233, [
    ⟨[8, 5, 2, 1], [3, 5, 27, 1275, 7803, 117045, 1053405, 58978125, 3007884375, 18408252375, 55224757125, 153402103125, 460206309375]⟩,
    ⟨[7, 5, 3, 1], [1, 9, 425, 7803, 122825, 6553125, 334209375, 17044678125, 104313430125, 312940290375, 869278584375, 2607835753125]⟩,
    ⟨[7, 7, 2, 1], [3, 5, 125, 10935, 728125, 9090495, 491484375, 25065703125, 153402103125, 460206309375, 1278350859375, 3835052578125]⟩,
    ⟨[9, 4, 3, 1], [1, 3, 85, 14739, 221085, 11795625, 601576875, 30680420625, 187764174225, 563292522675, 1564701451875, 4694104355625]⟩,
    ⟨[7, 6, 2, 2], [1, 3, 17, 233, 867, 273375, 34171875, 423617067, 22903171875, 1168061765625, 7148538005625, 21445614016875, 59571150046875, 178713450140625]⟩,
    ⟨[8, 4, 3, 2], [1, 85, 1875, 14739, 397953, 17907885, 916126875, 46722470625, 2382846001875, 14583017531475, 43749052594425, 121525146095625, 364575438286875]⟩
  ], .split 0 1 (.leaf 0) (.split 0 2 (.leaf 0) (.split 1 1 (.leaf 0) (.split 0 3 (.leaf 0) (.split 1 2 (.leaf 0) (.split 0 4 (.leaf 0) (.split 2 1 (.leaf 0) (.split 0 5 (.leaf 0) (.split 1 3 (.leaf 0) (.split 0 6 (.leaf 0) (.split 1 4 (.split 0 7 (.leaf 0) (.split 2 2 (.leaf 0) (.split 0 8 (.split 3 1 (.leaf 0) (.leaf 6)) (.leaf 4)))) (.split 0 7 (.split 2 2 (.split 1 5 (.leaf 0) (.split 3 1 (.split 1 6 (.leaf 0) (.leaf 3)) (.leaf 5))) (.leaf 2)) (.leaf 1))))))))))))⟩,
  ⟨239, [
    ⟨[7, 5, 3, 1], [3, 5, 255, 21675, 6834375, 342815625, 17483596875, 106999612875, 320998838625, 891663440625, 2674990321875]⟩,
    ⟨[9, 6, 2, 1], [3, 5, 27, 85, 20315, 1344375, 16784253, 907453125, 46280109375, 283234269375, 849702808125, 2360285578125, 7080856734375]⟩,
    ⟨[8, 7, 2, 1], [1, 3, 9, 25, 1215, 32805, 2240625, 27973755, 1512421875, 77133515625, 472057115625, 1416171346875, 3933809296875, 11801427890625]⟩,
    ⟨[8, 6, 2, 2], [1, 3, 25, 2295, 1625625, 107101875, 1337145489, 72293765625, 3686982046875, 22564330126875, 67692990380625, 188036084390625, 564108253171875]⟩,
    ⟨[10, 5, 2, 2], [5, 9, 51, 1875, 13005, 522693, 9480645, 326683125, 2265874155, 130128778125, 6636567684375, 40615794228375, 121847382685125, 338464951903125, 1015394855709375]⟩
  ], .split 0 1 (.leaf 0) (.split 0 2 (.leaf 0) (.split 1 1 (.leaf 0) (.split 0 3 (.leaf 0) (.split 1 2 (.leaf 0) (.split 0 4 (.leaf 0) (.split 2 1 (.leaf 0) (.split 0 5 (.leaf 0) (.split 1 3 (.leaf 0) (.split 0 6 (.leaf 0) (.split 1 4 (.leaf 0) (.split 0 7 (.split 2 2 (.leaf 0) (.leaf 1)) (.split 2 2 (.split 1 5 (.split 0 8 (.leaf 0) (.split 0 9 (.leaf 0) (.split 3 1 (.leaf 0) (.leaf 5)))) (.split 0 8 (.split 3 1 (.split 1 6 (.leaf 0) (.leaf 3)) (.leaf 4)) (.leaf 2))) (.leaf 1)))))))))))))⟩,
  ⟨241, [
    ⟨[8, 5, 3, 1], [1, 3, 85, 2025, 14739, 221085, 20503125, 1037053125, 52889709375, 323685021375, 971055064125, 2697375178125, 8092125534375]⟩,
    ⟨[7, 6, 3, 1], [1, 3, 9, 135, 3375, 24565, 368475, 34171875, 1728421875, 88149515625, 539475035625, 1618425106875, 4495625296875, 13486875890625]⟩,
    ⟨[7, 5, 4, 1], [1, 3, 9, 25, 4335, 91125, 1252815, 116184375, 5876634375, 299708353125, 1834215121125, 5502645363375, 15285126009375, 45855378028125]⟩,
    ⟨[7, 5, 3, 2], [1, 5, 17, 153, 12393, 1193859, 17907885, 1647084375, 83309934375, 4248806653125, 26002696717125, 78008090151375, 216689139309375, 650067417928125]⟩,
    ⟨[10, 6, 2, 1], [9, 25, 289, 4335, 23409, 4100625, 50774121, 2745140625, 140002171875, 856813291875, 2570439875625, 7140110765625, 21420332296875]⟩,
    ⟨[9, 7, 2, 1], [1, 3, 75, 459, 7225, 39015, 6834375, 84623535, 4575234375, 233336953125, 1428022153125, 4284066459375, 11900184609375, 35700553828125]⟩,
    ⟨[9, 6, 2, 2], [9, 25, 153, 7225, 351135, 1896129, 329416875, 4078854387, 220526296875, 11246841140625, 68830667780625, 206492003341875, 573588898171875, 1720766694515625]⟩
  ], .split 0 1 (.leaf 0) (.split 0 2 (.leaf 0) (.split 1 1 (.leaf 0) (.split 0 3 (.leaf 0) (.split 1 2 (.leaf 0) (.split 0 4 (.leaf 0) (.split 2 1 (.leaf 0) (.split 0 5 (.leaf 0) (.split 1 3 (.leaf 0) (.split 0 6 (.leaf 0) (.split 1 4 (.leaf 0) (.split 0 7 (.split 2 2 (.leaf 0) (.split 1 5 (.split 3 1 (.split 2 3 (.leaf 0) (.leaf 3)) (.leaf 4)) (.leaf 2))) (.split 2 2 (.split 1 5 (.leaf 0) (.split 0 8 (.leaf 0) (.split 0 9 (.split 3 1 (.split 1 6 (.leaf 0) (.leaf 6)) (.leaf 7)) (.leaf 5)))) (.leaf 1)))))))))))))⟩,
  ⟨251, [
    ⟨[9, 6, 3, 1], [1, 27, 255, 1445, 185895, 6165815, 317671875, 16201265625, 826264546875, 5056739026875, 15170217080625, 42139491890625, 126418475671875]⟩,
    ⟨[8, 6, 3, 2], [1, 3, 135, 867, 44217, 1265625, 30829075, 499431015, 26578546875, 1355505890625, 69130800421875, 423080498581875, 1269241495745625, 3525670821515625, 10577012464546875]⟩,
    ⟨[8, 7, 4, 1], [1, 5, 125, 2601, 210681, 3316275, 176484375, 9000703125, 459035859375, 23410828828125, 143274272428125, 429822817284375, 1193952270234375, 3581856810703125]⟩,
    ⟨[11, 5, 3, 2], [3, 27, 425, 20655, 759375, 83987361, 2785715217, 143524153125, 7319731809375, 373306322278125, 2284634692342125, 6853904077026375, 19038622436184375, 57115867308553125]⟩,
    ⟨[10, 5, 4, 2], [1, 9, 51, 2187, 180625, 4303125, 314456565, 15947128125, 813303534375, 41478480253125, 2115402492909375, 12946263256605375, 38838789769816125, 107885527138378125, 323656581415134375]⟩
  ], .split 0 1 (.leaf 0) (.split 0 2 (.leaf 0) (.split 1 1 (.leaf 0) (.split 0 3 (.leaf 0) (.split 1 2 (.leaf 0) (.split 0 4 (.leaf 0) (.split 2 1 (.leaf 0) (.split 0 5 (.leaf 0) (.split 1 3 (.leaf 0) (.split 0 6 (.leaf 0) (.split 1 4 (.leaf 0) (.split 0 7 (.leaf 0) (.split 2 2 (.leaf 0) (.split 1 5 (.split 0 8 (.leaf 0) (.split 0 9 (.leaf 0) (.split 3 1 (.leaf 0) (.split 2 3 (.split 0 10 (.leaf 0) (.leaf 4)) (.leaf 5))))) (.split 0 8 (.split 1 6 (.split 3 1 (.leaf 0) (.leaf 2)) (.split 3 1 (.split 2 3 (.leaf 0) (.leaf 3)) (.leaf 2))) (.leaf 1)))))))))))))))⟩
]

set_option maxRecDepth 12000 in
set_option maxHeartbeats 7500000 in
private theorem group3_5_17_5_checked : group3_5_17_5.all (checkBucket [3, 5, 17]) = true := by
  decide +kernel

private def group3_5_17 : List PrimeBucket := group3_5_17_0 ++ group3_5_17_1 ++ group3_5_17_2 ++ group3_5_17_3 ++ group3_5_17_4 ++ group3_5_17_5

private theorem group3_5_17_checked : group3_5_17.all (checkBucket [3, 5, 17]) = true := by
  simp [group3_5_17, List.all_append, group3_5_17_0_checked, group3_5_17_1_checked, group3_5_17_2_checked, group3_5_17_3_checked, group3_5_17_4_checked, group3_5_17_5_checked]

set_option maxRecDepth 12000 in
set_option maxHeartbeats 7500000 in
private theorem group3_5_17_covered : CoversLastPrimes 17 255 group3_5_17 := by
  unfold CoversLastPrimes
  decide +kernel

set_option maxRecDepth 4000 in
private theorem bound3_5_19 :
    checkRanges (checkPrefixLeaf [3, 5, 19] 95) (initialRanges [3, 5, 19])
      (.leaf 0) = true := by decide +kernel

private def group3_5_19_0 : List PrimeBucket := [
  ⟨23, [
    ⟨[3, 2, 1, 1], [3, 5, 855, 15525, 32775, 98325]⟩
  ], .split 0 1 (.leaf 0) (.split 0 2 (.leaf 0) (.split 1 1 (.leaf 0) (.leaf 1)))⟩,
  ⟨29, [
    ⟨[3, 2, 1, 1], [3, 5, 225, 855, 19575, 41325, 123975]⟩
  ], .split 0 1 (.leaf 0) (.split 0 2 (.leaf 0) (.split 1 1 (.leaf 0) (.leaf 1)))⟩,
  ⟨31, [
    ⟨[4, 2, 1, 1], [3, 27, 513, 2945, 62775, 132525, 397575]⟩,
    ⟨[3, 3, 1, 1], [1, 5, 31, 475, 5301, 104625, 220875, 662625]⟩,
    ⟨[3, 2, 2, 1], [5, 75, 1083, 20925, 397575, 839325, 2517975]⟩
  ], .split 0 1 (.leaf 0) (.split 0 2 (.leaf 0) (.split 1 1 (.leaf 0) (.split 0 3 (.split 1 2 (.split 2 1 (.leaf 0) (.leaf 3)) (.leaf 2)) (.leaf 1))))⟩,
  ⟨37, [
    ⟨[4, 2, 1, 1], [3, 9, 81, 555, 3515, 74925, 158175, 474525]⟩,
    ⟨[3, 4, 1, 1], [3, 5, 45, 225, 2775, 31635, 624375, 1318125, 3954375]⟩,
    ⟨[3, 3, 2, 1], [19, 37, 555, 6327, 124875, 2372625, 5008875, 15026625]⟩,
    ⟨[3, 3, 1, 2], [5, 9, 75, 1125, 21375, 234099, 4620375, 9754125, 29262375]⟩
  ], .split 0 1 (.leaf 0) (.split 0 2 (.leaf 0) (.split 1 1 (.leaf 0) (.split 0 3 (.split 1 2 (.leaf 0) (.split 2 1 (.split 1 3 (.split 3 1 (.leaf 0) (.leaf 4)) (.leaf 2)) (.leaf 3))) (.leaf 1))))⟩,
  ⟨41, [
    ⟨[5, 2, 1, 1], [1, 3, 19, 135, 855, 12825, 249075, 525825, 1577475]⟩,
    ⟨[4, 3, 1, 1], [5, 9, 135, 1539, 21375, 415125, 876375, 2629125]⟩,
    ⟨[4, 2, 2, 1], [3, 5, 45, 285, 4275, 83025, 1577475, 3330225, 9990675]⟩,
    ⟨[3, 4, 2, 1], [1, 3, 19, 225, 2565, 35625, 691875, 13145625, 27751875, 83255625]⟩,
    ⟨[3, 3, 2, 2], [1, 3, 9, 25, 225, 1425, 21375, 292125, 5673375, 107794125, 227565375, 682696125]⟩
  ], .split 0 1 (.leaf 0) (.split 0 2 (.leaf 0) (.split 1 1 (.leaf 0) (.split 0 3 (.split 1 2 (.leaf 0) (.split 2 1 (.leaf 0) (.split 1 3 (.split 3 1 (.leaf 0) (.leaf 5)) (.leaf 4)))) (.split 1 2 (.split 0 4 (.split 2 1 (.leaf 0) (.leaf 3)) (.leaf 1)) (.leaf 2)))))⟩,
  ⟨43, [
    ⟨[5, 2, 1, 1], [5, 9, 135, 1539, 12825, 261225, 551475, 1654425]⟩,
    ⟨[4, 3, 1, 1], [9, 95, 2025, 22059, 435375, 919125, 2757375]⟩,
    ⟨[4, 2, 2, 1], [5, 45, 513, 4275, 87075, 1654425, 3492675, 10478025]⟩,
    ⟨[3, 4, 2, 2], [3, 5, 57, 7353, 145125, 1580895, 31201875, 592835625, 1251541875, 3754625625]⟩,
    ⟨[3, 5, 3, 1], [125, 16245, 185193, 3628125, 68934375, 1309753125, 2765034375, 8295103125]⟩
  ], .split 0 1 (.leaf 0) (.split 0 2 (.leaf 0) (.split 1 1 (.leaf 0) (.split 0 3 (.split 1 2 (.leaf 0) (.split 2 1 (.leaf 0) (.split 1 3 (.leaf 0) (.split 3 1 (.split 1 4 (.leaf 0) (.split 2 2 (.leaf 0) (.leaf 5))) (.leaf 4))))) (.split 1 2 (.split 0 4 (.split 2 1 (.leaf 0) (.leaf 3)) (.leaf 1)) (.leaf 2)))))⟩,
  ⟨47, [
    ⟨[4, 3, 1, 1], [5, 9, 27, 171, 2115, 24111, 475875, 1004625, 3013875]⟩,
    ⟨[5, 2, 2, 1], [1, 5, 15, 47, 285, 2115, 13395, 285525, 5424975, 11452725, 34358175]⟩,
    ⟨[7, 2, 1, 2], [1, 25, 285, 4617, 1038825, 5666085, 120777075, 254973825, 764921475]⟩
  ], .split 0 1 (.leaf 0) (.split 0 2 (.leaf 0) (.split 1 1 (.leaf 0) (.split 0 3 (.leaf 0) (.split 1 2 (.split 0 4 (.leaf 0) (.split 2 1 (.split 0 5 (.leaf 0) (.split 0 6 (.leaf 0) (.split 3 1 (.leaf 0) (.leaf 3)))) (.leaf 2))) (.leaf 1)))))⟩,
  ⟨53, [
    ⟨[5, 3, 1, 1], [5, 171, 7695, 81567, 1609875, 3398625, 10195875]⟩,
    ⟨[4, 4, 1, 1], [3, 5, 285, 12825, 135945, 2683125, 5664375, 16993125]⟩,
    ⟨[4, 3, 2, 1], [1, 5, 53, 513, 29241, 536625, 10195875, 21524625, 64573875]⟩,
    ⟨[4, 3, 1, 2], [5, 75, 3021, 135945, 1441017, 28441125, 60042375, 180127125]⟩,
    ⟨[7, 2, 3, 1], [1, 19, 57, 855, 13851, 146205, 2897775, 55057725, 1046096775, 2208426525, 6625279575]⟩,
    ⟨[7, 2, 2, 2], [27, 95, 513, 48735, 734103, 7748865, 153582075, 2918059425, 6160347675, 18481043025]⟩,
    ⟨[6, 2, 3, 2], [3, 15, 1805, 64395, 2777895, 51194025, 972686475, 18481043025, 39015535275, 117046605825]⟩,
    ⟨[9, 2, 2, 1], [5, 57, 13851, 1434975, 26079975, 495519525, 1046096775, 3138290325]⟩
  ], .split 0 1 (.leaf 0) (.split 0 2 (.leaf 0) (.split 1 1 (.leaf 0) (.split 0 3 (.leaf 0) (.split 1 2 (.split 0 4 (.leaf 0) (.split 2 1 (.leaf 0) (.split 0 5 (.leaf 0) (.split 0 6 (.split 3 1 (.leaf 0) (.split 2 2 (.leaf 0) (.leaf 7))) (.split 3 1 (.split 0 7 (.split 2 2 (.leaf 0) (.leaf 5)) (.split 2 2 (.split 0 8 (.leaf 0) (.leaf 8)) (.leaf 5))) (.leaf 6)))))) (.split 0 4 (.split 2 1 (.split 1 3 (.split 3 1 (.leaf 0) (.leaf 4)) (.leaf 2)) (.leaf 3)) (.leaf 1))))))⟩
]

set_option maxRecDepth 12000 in
set_option maxHeartbeats 7500000 in
private theorem group3_5_19_0_checked : group3_5_19_0.all (checkBucket [3, 5, 19]) = true := by
  decide +kernel

private def group3_5_19_1 : List PrimeBucket := [
  ⟨59, [
    ⟨[5, 3, 1, 1], [27, 95, 675, 7965, 90801, 1792125, 3783375, 11350125]⟩,
    ⟨[4, 3, 2, 1], [5, 9, 27, 225, 2655, 30267, 597375, 11350125, 23961375, 71884125]⟩
  ], .split 0 1 (.leaf 0) (.split 0 2 (.leaf 0) (.split 1 1 (.leaf 0) (.split 0 3 (.leaf 0) (.split 1 2 (.leaf 0) (.split 0 4 (.split 2 1 (.leaf 0) (.leaf 2)) (.leaf 1))))))⟩,
  ⟨61, [
    ⟨[5, 3, 1, 1], [5, 9, 135, 675, 8235, 93879, 1852875, 3911625, 11734875]⟩,
    ⟨[4, 4, 2, 1], [1, 3, 27, 183, 1159, 13725, 156465, 3088125, 58674375, 123868125, 371604375]⟩,
    ⟨[4, 3, 3, 1], [3, 15, 34295, 617625, 11734875, 222962625, 470698875, 1412096625]⟩,
    ⟨[4, 3, 2, 2], [25, 475, 16245, 167445, 1908873, 37675125, 715827375, 1511191125, 4533573375]⟩
  ], .split 0 1 (.leaf 0) (.split 0 2 (.leaf 0) (.split 1 1 (.leaf 0) (.split 0 3 (.leaf 0) (.split 1 2 (.leaf 0) (.split 0 4 (.split 2 1 (.leaf 0) (.split 1 3 (.split 3 1 (.split 2 2 (.leaf 0) (.leaf 3)) (.leaf 4)) (.leaf 2))) (.leaf 1))))))⟩,
  ⟨67, [
    ⟨[5, 3, 2, 1], [5, 27, 171, 9747, 103113, 2035125, 38667375, 81631125, 244893375]⟩,
    ⟨[6, 4, 1, 1], [5, 9, 729, 12825, 135675, 1546695, 30526875, 64445625, 193336875]⟩,
    ⟨[5, 5, 1, 1], [1, 3, 19, 1215, 21375, 226125, 2577825, 50878125, 107409375, 322228125]⟩,
    ⟨[4, 5, 2, 1], [1, 3, 9, 1675, 81225, 859275, 16959375, 322228125, 680259375, 2040778125]⟩,
    ⟨[5, 4, 1, 2], [3, 5, 9, 285, 16281, 286425, 3030075, 34542855, 681766875, 1439285625, 4317856875]⟩,
    ⟨[7, 3, 1, 2], [5, 9, 135, 2565, 27135, 515565, 5454135, 62177139, 1227180375, 2590714125, 7772142375]⟩,
    ⟨[4, 4, 3, 2], [3, 5, 9, 285, 15075, 202005, 12407931, 227255625, 4317856875, 82039280625, 173194036875, 519582110625]⟩
  ], .split 0 1 (.leaf 0) (.split 0 2 (.leaf 0) (.split 1 1 (.leaf 0) (.split 0 3 (.leaf 0) (.split 1 2 (.leaf 0) (.split 0 4 (.split 2 1 (.leaf 0) (.split 1 3 (.leaf 0) (.split 1 4 (.split 3 1 (.leaf 0) (.split 2 2 (.leaf 0) (.leaf 7))) (.leaf 4)))) (.split 2 1 (.split 0 5 (.split 1 3 (.leaf 0) (.split 1 4 (.split 3 1 (.leaf 0) (.leaf 5)) (.leaf 3))) (.split 1 3 (.split 0 6 (.leaf 0) (.split 0 7 (.split 3 1 (.leaf 0) (.leaf 6)) (.split 3 1 (.leaf 0) (.leaf 6)))) (.leaf 2))) (.leaf 1)))))))⟩,
  ⟨71, [
    ⟨[5, 3, 2, 1], [3, 15, 95, 2025, 81225, 2193075, 40975875, 86504625, 259513875]⟩,
    ⟨[7, 4, 1, 1], [5, 9, 27, 405, 4617, 192375, 5194125, 97048125, 204879375, 614638125]⟩,
    ⟨[6, 5, 1, 1], [5, 9, 27, 1215, 327807, 8656875, 161746875, 341465625, 1024396875]⟩,
    ⟨[6, 4, 1, 2], [3, 15, 95, 4275, 115425, 4552875, 122927625, 2296805625, 4848811875, 14546435625]⟩
  ], .split 0 1 (.leaf 0) (.split 0 2 (.leaf 0) (.split 1 1 (.leaf 0) (.split 0 3 (.leaf 0) (.split 1 2 (.leaf 0) (.split 0 4 (.leaf 0) (.split 2 1 (.split 0 5 (.leaf 0) (.split 1 3 (.leaf 0) (.split 0 6 (.split 1 4 (.split 3 1 (.leaf 0) (.leaf 4)) (.leaf 3)) (.leaf 2)))) (.leaf 1)))))))⟩,
  ⟨73, [
    ⟨[5, 3, 2, 1], [1, 3, 19, 45, 7695, 115425, 2217375, 42130125, 88941375, 266824125]⟩,
    ⟨[7, 5, 1, 1], [27, 95, 1215, 13851, 1731375, 25970625, 498909375, 1053253125, 3159759375]⟩,
    ⟨[7, 4, 1, 2], [27, 95, 13851, 207765, 25278075, 379171125, 7284076875, 15377495625, 46132486875]⟩,
    ⟨[6, 5, 1, 2], [5, 27, 171, 23085, 346275, 42130125, 631951875, 12140128125, 25629159375, 76887478125]⟩,
    ⟨[9, 4, 1, 1], [3, 5, 9, 75, 4161, 23085, 3116475, 46747125, 898036875, 1895855625, 5687566875]⟩
  ], .split 0 1 (.leaf 0) (.split 0 2 (.leaf 0) (.split 1 1 (.leaf 0) (.split 0 3 (.leaf 0) (.split 1 2 (.leaf 0) (.split 0 4 (.leaf 0) (.split 2 1 (.split 0 5 (.leaf 0) (.split 1 3 (.leaf 0) (.split 0 6 (.split 1 4 (.leaf 0) (.split 3 1 (.leaf 0) (.leaf 4))) (.split 1 4 (.split 0 7 (.split 3 1 (.leaf 0) (.leaf 3)) (.split 3 1 (.split 0 8 (.leaf 0) (.leaf 5)) (.leaf 3))) (.leaf 2))))) (.leaf 1)))))))⟩,
  ⟨79, [
    ⟨[5, 4, 2, 1], [5, 711, 4617, 53325, 607905, 11998125, 227964375, 481258125, 1443774375]⟩,
    ⟨[7, 3, 2, 1], [1, 3, 57, 513, 9025, 95985, 1094229, 21596625, 410335875, 866264625, 2598793875]⟩,
    ⟨[6, 3, 3, 1], [45, 855, 34295, 364743, 7198875, 136778625, 2598793875, 5486342625, 16459027875]⟩,
    ⟨[6, 3, 2, 2], [1, 3, 57, 9025, 243675, 2527605, 28814697, 568711125, 10805511375, 22811635125, 68434905375]⟩
  ], .split 0 1 (.leaf 0) (.split 0 2 (.leaf 0) (.split 1 1 (.leaf 0) (.split 0 3 (.leaf 0) (.split 1 2 (.leaf 0) (.split 0 4 (.leaf 0) (.split 2 1 (.leaf 0) (.split 0 5 (.split 1 3 (.leaf 0) (.leaf 1)) (.split 1 3 (.split 0 6 (.split 3 1 (.split 2 2 (.leaf 0) (.leaf 3)) (.leaf 4)) (.leaf 2)) (.leaf 1)))))))))⟩,
  ⟨83, [
    ⟨[6, 4, 2, 1], [5, 27, 171, 855, 69255, 2030625, 37816875, 718520625, 1516876875, 4550630625]⟩,
    ⟨[5, 5, 3, 1], [27, 95, 2241, 31125, 2193075, 64303125, 1197534375, 22753153125, 48034434375, 144103303125]⟩,
    ⟨[5, 5, 2, 2], [83, 146205, 9580275, 280903125, 5231334375, 99395353125, 209834634375, 629503903125]⟩,
    ⟨[9, 3, 3, 2], [1, 27, 95, 855, 16245, 310005, 12434645, 159032565, 17719369125, 322040944125, 6118777938375, 12917420092125, 38752260276375]⟩
  ], .split 0 1 (.leaf 0) (.split 0 2 (.leaf 0) (.split 1 1 (.leaf 0) (.split 0 3 (.leaf 0) (.split 1 2 (.leaf 0) (.split 0 4 (.leaf 0) (.split 2 1 (.leaf 0) (.split 0 5 (.split 1 3 (.leaf 0) (.split 1 4 (.leaf 0) (.split 2 2 (.split 3 1 (.leaf 0) (.leaf 3)) (.leaf 2)))) (.split 1 3 (.split 0 6 (.leaf 0) (.split 0 7 (.leaf 0) (.split 2 2 (.leaf 0) (.split 3 1 (.leaf 0) (.split 0 8 (.leaf 0) (.leaf 4)))))) (.leaf 1)))))))))⟩,
  ⟨89, [
    ⟨[7, 4, 2, 1], [1, 3, 9, 25, 285, 12015, 166875, 6579225, 121651875, 2311385625, 4879591875, 14638775625]⟩,
    ⟨[6, 5, 2, 1], [3, 5, 9, 135, 9375, 289161, 10965375, 202753125, 3852309375, 8132653125, 24397959375]⟩,
    ⟨[6, 4, 3, 2], [19, 1539, 180225, 6772455, 94061875, 3708489825, 68571106875, 1302851030625, 2750463286875, 8251389860625]⟩
  ], .split 0 1 (.leaf 0) (.split 0 2 (.leaf 0) (.split 1 1 (.leaf 0) (.split 0 3 (.leaf 0) (.split 1 2 (.leaf 0) (.split 0 4 (.leaf 0) (.split 2 1 (.leaf 0) (.split 0 5 (.leaf 0) (.split 1 3 (.leaf 0) (.split 0 6 (.split 1 4 (.split 2 2 (.leaf 0) (.split 3 1 (.leaf 0) (.leaf 3))) (.leaf 2)) (.leaf 1))))))))))⟩
]

set_option maxRecDepth 12000 in
set_option maxHeartbeats 7500000 in
private theorem group3_5_19_1_checked : group3_5_19_1.all (checkBucket [3, 5, 19]) = true := by
  decide +kernel

private def group3_5_19 : List PrimeBucket := group3_5_19_0 ++ group3_5_19_1

private theorem group3_5_19_checked : group3_5_19.all (checkBucket [3, 5, 19]) = true := by
  simp [group3_5_19, List.all_append, group3_5_19_0_checked, group3_5_19_1_checked]

set_option maxRecDepth 12000 in
set_option maxHeartbeats 7500000 in
private theorem group3_5_19_covered : CoversLastPrimes 19 95 group3_5_19 := by
  unfold CoversLastPrimes
  decide +kernel

set_option maxRecDepth 4000 in
private theorem bound3_5_23 :
    checkRanges (checkPrefixLeaf [3, 5, 23] 50) (initialRanges [3, 5, 23])
      (.leaf 0) = true := by decide +kernel

private def group3_5_23_0 : List PrimeBucket := [
  ⟨29, [
    ⟨[5, 2, 1, 1], [5, 9, 2349, 46575, 176175, 450225, 1350675]⟩,
    ⟨[4, 3, 1, 1], [23, 3915, 77625, 293625, 750375, 2251125]⟩,
    ⟨[4, 2, 2, 1], [3, 5, 9, 87, 18009, 357075, 1350675, 3451725, 10355175]⟩,
    ⟨[4, 2, 1, 2], [1, 15, 115, 22707, 450225, 1703025, 4352175, 13056525]⟩,
    ⟨[3, 4, 2, 1], [5, 75, 783, 150075, 2975625, 11255625, 28764375, 86293125]⟩,
    ⟨[3, 4, 1, 2], [3, 5, 45, 1035, 189225, 3751875, 14191875, 36268125, 108804375]⟩,
    ⟨[3, 3, 2, 2], [3, 5, 9, 225, 4761, 870435, 17258625, 65282625, 166833375, 500500125]⟩
  ], .split 0 1 (.leaf 0) (.split 0 2 (.leaf 0) (.split 1 1 (.leaf 0) (.split 0 3 (.split 1 2 (.leaf 0) (.split 1 3 (.split 2 1 (.leaf 0) (.split 3 1 (.leaf 0) (.leaf 7))) (.split 2 1 (.split 3 1 (.leaf 0) (.leaf 6)) (.leaf 5)))) (.split 1 2 (.split 0 4 (.split 2 1 (.split 3 1 (.leaf 0) (.leaf 4)) (.leaf 3)) (.leaf 1)) (.leaf 2)))))⟩,
  ⟨31, [
    ⟨[5, 2, 1, 1], [5, 9, 135, 5589, 46575, 188325, 481275, 1443825]⟩,
    ⟨[4, 3, 1, 1], [23, 225, 9315, 77625, 313875, 802125, 2406375]⟩,
    ⟨[4, 2, 2, 2], [23, 81, 3105, 32085, 1328319, 11069325, 44758575, 114383025, 343149075]⟩,
    ⟨[3, 5, 2, 2], [3, 75, 3875, 129735, 1336875, 55346625, 461221875, 1864940625, 4765959375, 14297878125]⟩
  ], .split 0 1 (.leaf 0) (.split 0 2 (.leaf 0) (.split 1 1 (.leaf 0) (.split 0 3 (.split 1 2 (.leaf 0) (.split 1 3 (.leaf 0) (.split 2 1 (.leaf 0) (.split 3 1 (.leaf 0) (.split 1 4 (.leaf 0) (.leaf 4)))))) (.split 1 2 (.split 0 4 (.split 2 1 (.leaf 0) (.split 3 1 (.leaf 0) (.leaf 3))) (.leaf 1)) (.leaf 2)))))⟩,
  ⟨37, [
    ⟨[5, 3, 1, 1], [23, 1665, 77625, 232875, 1123875, 2872125, 8616375]⟩,
    ⟨[4, 4, 1, 1], [1, 37, 2775, 129375, 388125, 1873125, 4786875, 14360625]⟩,
    ⟨[4, 3, 2, 1], [1, 37, 135, 12765, 595125, 1785375, 8616375, 22019625, 66058875]⟩
  ], .split 0 1 (.leaf 0) (.split 0 2 (.leaf 0) (.split 1 1 (.leaf 0) (.split 0 3 (.leaf 0) (.split 1 2 (.leaf 0) (.split 0 4 (.split 1 3 (.split 2 1 (.leaf 0) (.leaf 3)) (.leaf 2)) (.leaf 1))))))⟩,
  ⟨41, [
    ⟨[6, 3, 1, 1], [1, 69, 943, 10125, 30375, 249075, 747225, 3736125, 9547875, 28643625]⟩,
    ⟨[5, 4, 1, 1], [23, 45, 405, 1215, 16875, 50625, 415125, 1245375, 6226875, 15913125, 47739375]⟩,
    ⟨[5, 3, 2, 1], [3, 5, 45, 135, 2875, 66125, 249075, 1909575, 5728725, 28643625, 73200375, 219601125]⟩,
    ⟨[4, 4, 2, 2], [3, 9, 81, 2025, 46575, 232875, 4446245, 17020125, 130487625, 391462875, 1957314375, 5002025625, 15006076875]⟩
  ], .split 0 1 (.leaf 0) (.split 0 2 (.leaf 0) (.split 1 1 (.leaf 0) (.split 0 3 (.leaf 0) (.split 1 2 (.leaf 0) (.split 0 4 (.split 1 3 (.leaf 0) (.split 2 1 (.leaf 0) (.split 3 1 (.leaf 0) (.leaf 4)))) (.split 0 5 (.split 1 3 (.split 2 1 (.leaf 0) (.leaf 3)) (.leaf 2)) (.leaf 1)))))))⟩,
  ⟨43, [
    ⟨[6, 4, 1, 1], [3, 5, 75, 8625, 52245, 156735, 1306125, 3918375, 19591875, 50068125, 150204375]⟩,
    ⟨[6, 3, 2, 1], [23, 45, 3375, 214245, 783675, 6008175, 18024525, 90122625, 230313375, 690940125]⟩,
    ⟨[5, 4, 2, 1], [5, 27, 81, 5625, 357075, 1306125, 10013625, 30040875, 150204375, 383855625, 1151566875]⟩,
    ⟨[5, 3, 2, 2], [5, 45, 243, 675, 48375, 3070845, 11232675, 86117175, 258351525, 1291757625, 3301158375, 9903475125]⟩,
    ⟨[5, 5, 1, 2], [27, 81, 5805, 618125, 3744225, 11232675, 93605625, 280816875, 1404084375, 3588215625, 10764646875]⟩
  ], .split 0 1 (.leaf 0) (.split 0 2 (.leaf 0) (.split 1 1 (.leaf 0) (.split 0 3 (.leaf 0) (.split 1 2 (.leaf 0) (.split 0 4 (.leaf 0) (.split 0 5 (.split 1 3 (.split 2 1 (.leaf 0) (.split 3 1 (.leaf 0) (.leaf 4))) (.split 2 1 (.split 3 1 (.leaf 0) (.split 1 4 (.leaf 0) (.leaf 5))) (.leaf 3))) (.split 1 3 (.split 2 1 (.leaf 0) (.leaf 2)) (.leaf 1))))))))⟩,
  ⟨47, [
    ⟨[6, 4, 2, 1], [5, 27, 81, 2115, 19035, 95175, 5356125, 32835375, 98506125, 492530625, 1258689375, 3776068125]⟩,
    ⟨[5, 6, 3, 2], [9, 345, 2209, 84375, 1520875, 20709375, 1026590625, 48249759375, 295792003125, 887376009375, 4436880046875, 11338693453125, 34016080359375]⟩
  ], .split 0 1 (.leaf 0) (.split 0 2 (.leaf 0) (.split 1 1 (.leaf 0) (.split 0 3 (.leaf 0) (.split 1 2 (.leaf 0) (.split 0 4 (.leaf 0) (.split 0 5 (.split 1 3 (.leaf 0) (.split 2 1 (.leaf 0) (.split 3 1 (.leaf 0) (.split 1 4 (.leaf 0) (.split 2 2 (.leaf 0) (.split 1 5 (.leaf 0) (.leaf 2))))))) (.split 1 3 (.leaf 0) (.split 2 1 (.leaf 0) (.leaf 1)))))))))⟩
]

set_option maxRecDepth 12000 in
set_option maxHeartbeats 7500000 in
private theorem group3_5_23_0_checked : group3_5_23_0.all (checkBucket [3, 5, 23]) = true := by
  decide +kernel

private def group3_5_23 : List PrimeBucket := group3_5_23_0

private theorem group3_5_23_checked : group3_5_23.all (checkBucket [3, 5, 23]) = true := by
  exact group3_5_23_0_checked

set_option maxRecDepth 12000 in
set_option maxHeartbeats 7500000 in
private theorem group3_5_23_covered : CoversLastPrimes 23 50 group3_5_23 := by
  unfold CoversLastPrimes
  decide +kernel

set_option maxRecDepth 4000 in
private theorem bound3_5_29 :
    checkRanges (checkPrefixLeaf [3, 5, 29] 34) (initialRanges [3, 5, 29])
      (.leaf 0) = true := by decide +kernel

private def group3_5_29_0 : List PrimeBucket := [
  ⟨31, [
    ⟨[6, 4, 1, 1], [5, 125, 465, 4495, 24273, 880875, 5461425, 16384275, 45511875, 136535625]⟩,
    ⟨[6, 3, 2, 1], [3, 75, 2025, 37845, 130355, 5109075, 31676265, 95028795, 263968875, 791906625]⟩,
    ⟨[6, 3, 1, 2], [5, 9, 93, 961, 4805, 176175, 5461425, 33860835, 101582505, 282173625, 846520875]⟩,
    ⟨[5, 4, 2, 1], [1, 27, 625, 8091, 40455, 234639, 8515125, 52793775, 158381325, 439948125, 1319844375]⟩,
    ⟨[5, 4, 1, 2], [5, 9, 1125, 8649, 293625, 9102375, 56434725, 169304175, 470289375, 1410868125]⟩,
    ⟨[5, 3, 2, 2], [9, 29, 13485, 43245, 1703025, 52793775, 327321405, 981964215, 2727678375, 8183035125]⟩
  ], .split 0 1 (.leaf 0) (.split 0 2 (.leaf 0) (.split 1 1 (.leaf 0) (.split 0 3 (.leaf 0) (.split 1 2 (.leaf 0) (.split 0 4 (.leaf 0) (.split 0 5 (.split 1 3 (.split 2 1 (.leaf 0) (.split 3 1 (.leaf 0) (.leaf 6))) (.split 2 1 (.split 3 1 (.leaf 0) (.leaf 5)) (.leaf 4))) (.split 1 3 (.split 2 1 (.split 3 1 (.leaf 0) (.leaf 3)) (.leaf 2)) (.leaf 1))))))))⟩
]

set_option maxRecDepth 12000 in
set_option maxHeartbeats 7500000 in
private theorem group3_5_29_0_checked : group3_5_29_0.all (checkBucket [3, 5, 29]) = true := by
  decide +kernel

private def group3_5_29 : List PrimeBucket := group3_5_29_0

private theorem group3_5_29_checked : group3_5_29.all (checkBucket [3, 5, 29]) = true := by
  exact group3_5_29_0_checked

set_option maxRecDepth 12000 in
set_option maxHeartbeats 7500000 in
private theorem group3_5_29_covered : CoversLastPrimes 29 34 group3_5_29 := by
  unfold CoversLastPrimes
  decide +kernel

set_option maxRecDepth 4000 in
private theorem bound3_7_11 :
    checkRanges (checkPrefixLeaf [3, 7, 11] 26) (initialRanges [3, 7, 11])
      (.leaf 0) = true := by decide +kernel

private def group3_7_11_0 : List PrimeBucket := [
  ⟨13, [
    ⟨[4, 1, 1, 1], [1, 9, 13, 2457, 3861, 6237, 7371, 9009, 11583]⟩,
    ⟨[3, 2, 1, 1], [7, 637, 3861, 27027, 63063]⟩,
    ⟨[3, 1, 2, 1], [1, 7, 273, 2079, 4719, 42471, 99099]⟩,
    ⟨[3, 1, 1, 2], [1, 7, 27, 297, 2457, 5577, 50193, 117117]⟩,
    ⟨[2, 3, 2, 2], [7, 91, 5733, 24843, 184041, 1288287, 9018009, 21042021]⟩,
    ⟨[2, 2, 3, 2], [9, 63, 1001, 63063, 273273, 2024451, 14171157, 33066033]⟩,
    ⟨[2, 2, 2, 3], [1, 7, 77, 1183, 74529, 322959, 2392533, 16747731, 39078039]⟩
  ], .split 0 1 (.leaf 0) (.split 0 2 (.split 1 1 (.leaf 0) (.split 2 1 (.leaf 0) (.split 3 1 (.leaf 0) (.split 1 2 (.split 2 2 (.split 3 2 (.leaf 0) (.leaf 7)) (.leaf 6)) (.leaf 5))))) (.split 1 1 (.split 0 3 (.split 2 1 (.split 3 1 (.leaf 0) (.leaf 4)) (.leaf 3)) (.leaf 1)) (.leaf 2)))⟩,
  ⟨17, [
    ⟨[4, 2, 1, 1], [9, 17, 2499, 15147, 106029, 247401]⟩,
    ⟨[3, 2, 2, 1], [17, 77, 9163, 55539, 388773, 907137]⟩,
    ⟨[3, 3, 1, 2], [9, 17, 119, 867, 99127, 600831, 4205817, 9813573]⟩,
    ⟨[6, 1, 2, 2], [11, 27, 243, 15147, 734349, 3498957, 25492401, 59482269]⟩,
    ⟨[5, 1, 3, 2], [17, 121, 891, 55539, 2692613, 12829509, 93472137, 218101653]⟩
  ], .split 0 1 (.leaf 0) (.split 0 2 (.leaf 0) (.split 1 1 (.split 0 3 (.leaf 0) (.split 2 1 (.leaf 0) (.split 0 4 (.leaf 0) (.split 3 1 (.leaf 0) (.split 0 5 (.split 2 2 (.leaf 0) (.leaf 5)) (.leaf 4)))))) (.split 0 3 (.split 2 1 (.split 3 1 (.leaf 0) (.split 1 2 (.leaf 0) (.leaf 3))) (.leaf 2)) (.leaf 1))))⟩,
  ⟨19, [
    ⟨[5, 2, 1, 1], [9, 77, 8379, 50787, 355509, 829521]⟩,
    ⟨[4, 3, 1, 1], [11, 189, 19551, 118503, 829521, 1935549]⟩,
    ⟨[4, 2, 2, 1], [1, 7, 9, 297, 30723, 186219, 1303533, 3041577]⟩,
    ⟨[4, 2, 1, 2], [3, 539, 53067, 321651, 2251557, 5253633]⟩,
    ⟨[3, 3, 3, 1], [1, 3, 21, 399, 7623, 788557, 4779621, 33457347, 78067143]⟩,
    ⟨[3, 3, 2, 2], [1, 11, 27, 693, 13167, 1362053, 8255709, 57789963, 134843247]⟩,
    ⟨[3, 2, 3, 2], [1, 3, 57, 1089, 20691, 2140369, 12973257, 90812799, 211896531]⟩
  ], .split 0 1 (.leaf 0) (.split 0 2 (.leaf 0) (.split 1 1 (.leaf 0) (.split 0 3 (.split 2 1 (.leaf 0) (.split 1 2 (.split 3 1 (.leaf 0) (.split 2 2 (.leaf 0) (.leaf 7))) (.split 3 1 (.split 2 2 (.leaf 0) (.leaf 5)) (.leaf 6)))) (.split 2 1 (.split 0 4 (.split 1 2 (.split 3 1 (.leaf 0) (.leaf 4)) (.leaf 2)) (.leaf 1)) (.leaf 3)))))⟩,
  ⟨23, [
    ⟨[6, 2, 2, 1], [1, 7, 27, 3381, 334719, 2028807, 14201649, 33137181]⟩,
    ⟨[5, 3, 2, 1], [81, 7889, 781011, 4733883, 33137181, 77320089]⟩,
    ⟨[5, 2, 2, 2], [1, 11, 253, 25921, 2566179, 15554187, 108879309, 254051721]⟩,
    ⟨[4, 3, 2, 2], [1, 7, 9, 99, 2541, 58443, 5987751, 36293103, 254051721, 592787349]⟩,
    ⟨[5, 2, 4, 1], [1, 11, 49, 1331, 136367, 13500333, 81828549, 572799843, 1336532967]⟩,
    ⟨[4, 4, 3, 1], [1, 3, 9, 49, 483, 8349, 195657, 20045949, 121502997, 850520979, 1984548951]⟩
  ], .split 0 1 (.leaf 0) (.split 0 2 (.leaf 0) (.split 1 1 (.leaf 0) (.split 0 3 (.leaf 0) (.split 2 1 (.leaf 0) (.split 0 4 (.split 1 2 (.leaf 0) (.split 3 1 (.split 2 2 (.leaf 0) (.split 1 3 (.leaf 0) (.leaf 6))) (.leaf 4))) (.split 1 2 (.split 0 5 (.split 3 1 (.split 2 2 (.leaf 0) (.split 2 3 (.leaf 0) (.leaf 5))) (.leaf 3)) (.leaf 1)) (.leaf 2)))))))⟩
]

set_option maxRecDepth 12000 in
set_option maxHeartbeats 7500000 in
private theorem group3_7_11_0_checked : group3_7_11_0.all (checkBucket [3, 7, 11]) = true := by
  decide +kernel

private def group3_7_11 : List PrimeBucket := group3_7_11_0

private theorem group3_7_11_checked : group3_7_11.all (checkBucket [3, 7, 11]) = true := by
  exact group3_7_11_0_checked

set_option maxRecDepth 12000 in
set_option maxHeartbeats 7500000 in
private theorem group3_7_11_covered : CoversLastPrimes 11 26 group3_7_11 := by
  unfold CoversLastPrimes
  decide +kernel

set_option maxRecDepth 4000 in
private theorem bound3_7_13 :
    checkRanges (checkPrefixLeaf [3, 7, 13] 19) (initialRanges [3, 7, 13])
      (.leaf 0) = true := by decide +kernel

private def group3_7_13_0 : List PrimeBucket := [
  ⟨17, [
    ⟨[5, 3, 2, 1], [9, 153, 833, 17901, 97461, 698139, 4886973, 34208811, 79820559]⟩,
    ⟨[5, 2, 2, 2], [9, 17, 119, 2601, 14161, 304317, 1656837, 11868363, 83078541, 193849929]⟩,
    ⟨[4, 3, 2, 2], [9, 119, 867, 4641, 101439, 552279, 3956121, 27692847, 193849929, 452316501]⟩,
    ⟨[7, 2, 2, 1], [1, 7, 51, 273, 8619, 161109, 877149, 6283251, 43982757, 102626433]⟩,
    ⟨[6, 3, 1, 2], [9, 17, 119, 3757, 70227, 382347, 2738853, 19171971, 134203797, 313142193]⟩,
    ⟨[6, 2, 3, 1], [9, 51, 1377, 37349, 698139, 3800979, 27227421, 190591947, 444714543]⟩,
    ⟨[4, 2, 3, 3], [1, 13, 63, 867, 97461, 1147041, 22418019, 122053659, 874302741, 6120119187, 14280278103]⟩
  ], .split 0 1 (.leaf 0) (.split 0 2 (.leaf 0) (.split 1 1 (.leaf 0) (.split 0 3 (.leaf 0) (.split 2 1 (.split 0 4 (.leaf 0) (.split 3 1 (.leaf 0) (.split 1 2 (.leaf 0) (.split 0 5 (.leaf 0) (.leaf 5))))) (.split 0 4 (.split 3 1 (.leaf 0) (.split 1 2 (.split 2 2 (.leaf 0) (.split 3 2 (.leaf 0) (.leaf 7))) (.leaf 3))) (.split 3 1 (.split 1 2 (.split 0 5 (.leaf 0) (.split 0 6 (.split 2 2 (.leaf 0) (.leaf 6)) (.leaf 4))) (.leaf 1)) (.leaf 2)))))))⟩,
  ⟨19, [
    ⟨[7, 4, 3, 2], [7, 39, 273, 5733, 108927, 2660931, 116588199, 1904273917, 12141828153, 84992797071, 594949579497, 1388215685493]⟩,
    ⟨[6, 4, 3, 3], [1, 3, 63, 1729, 75411, 7889427, 802900917, 12005506611, 76898244969, 538287714783, 3768014003481, 8792032674789]⟩,
    ⟨[8, 4, 2, 3], [1, 3, 7, 63, 1323, 25137, 477603, 11667159, 511194411, 8349508713, 53237246517, 372660725619, 2608625079333, 6086791851777]⟩,
    ⟨[8, 3, 3, 3], [1, 3, 63, 1197, 48013, 886977, 21667581, 949361049, 15506230467, 98869172103, 692084204721, 4844589433047, 11304042010443]⟩,
    ⟨[7, 3, 5, 3], [7, 39, 273, 5733, 108927, 2069613, 50557689, 1220607063, 53480672427, 873517649641, 5569630028469, 38987410199283, 272911871394981, 636794366588289]⟩,
    ⟨[7, 3, 4, 4], [1, 3, 21, 441, 8379, 159201, 3024819, 73892007, 1783964169, 78164059701, 1276679641783, 8140228503147, 56981599522029, 398871196654203, 930699458859807]⟩,
    ⟨[10, 3, 4, 2], [1, 3, 21, 441, 8379, 204687, 5551819, 133426683, 5846065407, 95485734981, 608825954529, 4261781681703, 29832471771921, 69609100801149]⟩
  ], .split 0 1 (.leaf 0) (.split 0 2 (.leaf 0) (.split 1 1 (.leaf 0) (.split 0 3 (.leaf 0) (.split 2 1 (.leaf 0) (.split 0 4 (.leaf 0) (.split 1 2 (.leaf 0) (.split 3 1 (.leaf 0) (.split 0 5 (.leaf 0) (.split 0 6 (.split 2 2 (.leaf 0) (.split 1 3 (.leaf 0) (.split 3 2 (.leaf 0) (.leaf 2)))) (.split 2 2 (.split 1 3 (.leaf 0) (.split 0 7 (.leaf 0) (.split 3 2 (.leaf 0) (.leaf 3)))) (.split 1 3 (.split 0 7 (.split 3 2 (.leaf 0) (.split 2 3 (.leaf 0) (.split 3 3 (.split 2 4 (.leaf 0) (.leaf 5)) (.leaf 6)))) (.split 3 2 (.split 0 8 (.leaf 0) (.split 2 3 (.leaf 0) (.split 0 9 (.leaf 0) (.leaf 7)))) (.leaf 4))) (.leaf 1))))))))))))⟩
]

set_option maxRecDepth 12000 in
set_option maxHeartbeats 7500000 in
private theorem group3_7_13_0_checked : group3_7_13_0.all (checkBucket [3, 7, 13]) = true := by
  decide +kernel

private def group3_7_13 : List PrimeBucket := group3_7_13_0

private theorem group3_7_13_checked : group3_7_13.all (checkBucket [3, 7, 13]) = true := by
  exact group3_7_13_0_checked

set_option maxRecDepth 12000 in
set_option maxHeartbeats 7500000 in
private theorem group3_7_13_covered : CoversLastPrimes 13 19 group3_7_13 := by
  unfold CoversLastPrimes
  decide +kernel

private theorem third_case {p q r a b c : ℕ}
    (sorted : List.Pairwise (· < ·) [p,q,r])
    (valid : ∀ t ∈ [p,q,r], Nat.Prime t)
    (odd : ∀ t ∈ [p,q,r], t % 2 = 1)
    (positive : ∀ e ∈ [a,b,c], 0 < e)
    (abund : Abundant (primeValue [p,q,r] [a,b,c]))
    (prim : ∀ d ∈ (primeValue [p,q,r] [a,b,c]).properDivisors, ¬ Abundant d) :
    HasHalfSum (primeValue [p,q,r] [a,b,c]) := by
  have nodup : ([p,q,r] : List ℕ).Nodup := sorted.imp (fun h => ne_of_lt h)
  have ab := (abundance_ratio_iff nodup valid [a,b,c]).mp abund
  have pOdd := odd p (by simp)
  have qOdd := odd q (by simp)
  have rOdd := odd r (by simp)
  have p2 := (valid p (by simp)).two_le
  have pq : p < q := (List.pairwise_cons.mp sorted).1 _ (by simp)
  have qr : q < r := (List.pairwise_cons.mp (List.pairwise_cons.mp sorted).2).1 _ (by simp)
  obtain ⟨rfl, rfl, high⟩ := three_prime_bounds (by omega) pOdd qOdd rOdd pq qr ab
  exact checkedBucket_of_prime (ps := [3,5]) nodup valid (fits_initial rfl positive) abund prim
    group3_5_checked group3_5_covered qr high

private theorem fourth_case {p q r s a b c d : ℕ}
    (sorted : List.Pairwise (· < ·) [p,q,r,s])
    (valid : ∀ t ∈ [p,q,r,s], Nat.Prime t)
    (odd : ∀ t ∈ [p,q,r,s], t % 2 = 1)
    (positive : ∀ e ∈ [a,b,c,d], 0 < e)
    (abund : Abundant (primeValue [p,q,r,s] [a,b,c,d]))
    (prim : ∀ u ∈ (primeValue [p,q,r,s] [a,b,c,d]).properDivisors, ¬ Abundant u) :
    HasHalfSum (primeValue [p,q,r,s] [a,b,c,d]) := by
  have nodup : ([p,q,r,s] : List ℕ).Nodup := sorted.imp (fun h => ne_of_lt h)
  have ab := (abundance_ratio_iff nodup valid [a,b,c,d]).mp abund
  have pOdd := odd p (by simp)
  have qOdd := odd q (by simp)
  have rOdd := odd r (by simp)
  have sOdd := odd s (by simp)
  have p2 := (valid p (by simp)).two_le
  have qPrime := valid q (by simp)
  have rPrime := valid r (by simp)
  have sPrime := valid s (by simp)
  have tail := (List.pairwise_cons.mp sorted).2
  have tail' := (List.pairwise_cons.mp tail).2
  have pq : p < q := (List.pairwise_cons.mp sorted).1 _ (by simp)
  have qr : q < r := (List.pairwise_cons.mp tail).1 _ (by simp)
  have rs : r < s := (List.pairwise_cons.mp tail').1 _ (by simp)
  obtain ⟨rfl, shapes⟩ := four_prime_bounds (by omega) pOdd qOdd rOdd sOdd pq qr rs qPrime ab
  have baseNodup : ([3,q,r] : List ℕ).Nodup := (List.nodup_append.mp
    (show ([3,q,r] ++ [s]).Nodup from nodup)).1
  have basePrime : ∀ t ∈ [3,q,r], Nat.Prime t := fun t h =>
    valid t (List.mem_append_left _ h)
  have basePos : ∀ e ∈ [a,b,c], 0 < e := fun e h =>
    positive e (List.mem_append_left _ h)
  have finish {bound : ℕ} {tree : RangeTree} {records : List PrimeBucket}
      (boundPositive : 1 ≤ bound)
      (checkedBound : checkRanges (checkPrefixLeaf [3,q,r] bound)
        (initialRanges [3,q,r]) tree = true)
      (checked : records.all (checkBucket [3,q,r]) = true)
      (covers : CoversLastPrimes r bound records) :
      HasHalfSum (primeValue [3,q,r,s] [a,b,c,d]) := by
    have sBound := lastPrime_le (es := [a,b,c]) baseNodup basePrime rfl basePos
      sPrime (positive d (by simp)) boundPositive ab prim checkedBound
    exact checkedBucket_of_prime (ps := [3,q,r]) nodup valid (fits_initial rfl positive)
      abund prim checked covers rs sBound
  rcases shapes with ⟨rfl, high⟩ | ⟨rfl, high⟩
  · have choices : r = 7 ∨ r = 11 ∨ r = 13 ∨ r = 17 ∨ r = 19 ∨ r = 23 ∨ r = 29 := by
      interval_cases r <;> (try norm_num at rPrime) <;> norm_num
    rcases choices with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact finish (by decide) bound3_5_7 group3_5_7_checked group3_5_7_covered
    · exact finish (by decide) bound3_5_11 group3_5_11_checked group3_5_11_covered
    · exact finish (by decide) bound3_5_13 group3_5_13_checked group3_5_13_covered
    · exact finish (by decide) bound3_5_17 group3_5_17_checked group3_5_17_covered
    · exact finish (by decide) bound3_5_19 group3_5_19_checked group3_5_19_covered
    · exact finish (by decide) bound3_5_23 group3_5_23_checked group3_5_23_covered
    · exact finish (by decide) bound3_5_29 group3_5_29_checked group3_5_29_covered
  · have choices : r = 11 ∨ r = 13 := by
      interval_cases r <;> (try norm_num at rPrime) <;> norm_num
    rcases choices with rfl | rfl
    · exact finish (by decide) bound3_7_11 group3_7_11_checked group3_7_11_covered
    · exact finish (by decide) bound3_7_13 group3_7_13_checked group3_7_13_covered

private theorem primeValue_map (ps : List ℕ) (exponents : ℕ → ℕ) :
    primeValue ps (ps.map exponents) = (ps.map (fun p => p ^ exponents p)).prod := by
  induction ps with
  | nil => rfl
  | cons p tail ih =>
    change p ^ exponents p * primeValue tail (tail.map exponents) =
      p ^ exponents p * (tail.map (fun p => p ^ exponents p)).prod
    rw [ih]

private theorem half_small_prime_support {n : ℕ} (nOdd : Odd n)
    (abund : Abundant n) (prim : ∀ d ∈ n.properDivisors, ¬ Abundant d)
    (small : n.primeFactors.card ≤ 4) : HasHalfSum n := by
  let ps := n.primeFactors.sort
  have representation : primeValue ps (ps.map n.factorization) = n := by
    rw [primeValue_map, ← List.prod_toFinset _ (Finset.sort_nodup _ _),
      Finset.sort_toFinset, ← Nat.prod_factorization_eq_prod_primeFactors]
    exact Nat.prod_factorization_pow_eq_self nOdd.pos.ne'
  have valid : ∀ p ∈ ps, Nat.Prime p :=
    fun p h => Nat.prime_of_mem_primeFactors (by simpa [ps] using h)
  have divides : ∀ p ∈ ps, p ∣ n :=
    fun p h => Nat.dvd_of_mem_primeFactors (by simpa [ps] using h)
  have odd : ∀ p ∈ ps, p % 2 = 1 := by
    intro p hp
    have ne : p ≠ 2 := by
      rintro rfl
      have oddRem := Nat.odd_iff.mp nOdd
      have evenRem := Nat.mod_eq_zero_of_dvd (divides 2 hp)
      omega
    obtain ⟨k, hk⟩ := (valid p hp).odd_of_ne_two ne
    omega
  have positive : ∀ e ∈ ps.map n.factorization, 0 < e := by
    intro e he
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp he
    exact (valid p hp).factorization_pos_of_dvd nOdd.pos.ne' (divides p hp)
  have sorted : List.Pairwise (· < ·) ps :=
    List.sortedLT_iff_pairwise.mp (Finset.sortedLT_sort _)
  have length : ps.length ≤ 4 := by simpa [ps] using small
  rw [← representation] at abund prim ⊢
  clear representation divides
  match ps, length, sorted, valid, odd, positive, abund, prim with
  | [], _, _, _, _, _, abund, _ =>
    simp [Abundant, primeValue] at abund
  | [p], _, sorted, valid, odd, _, abund, _ =>
    have hp2 := (valid p (by simp)).two_le
    have pOdd := odd p (by simp)
    exact False.elim (excludes_floors (ps := [p]) (es := [n.factorization p]) rfl
      (.cons (show 3 ≤ p by omega) .nil) (by decide +kernel) (by decide +kernel)
      ((abundance_ratio_iff (sorted.imp (fun h => ne_of_lt h)) valid _).mp abund))
  | [p,q], _, sorted, valid, odd, _, abund, _ =>
    have p2 := (valid p (by simp)).two_le
    have pOdd := odd p (by simp)
    have qOdd := odd q (by simp)
    have pq : p < q := (List.pairwise_cons.mp sorted).1 _ (by simp)
    exact False.elim (excludes_floors (ps := [p,q]) (es := [n.factorization p,n.factorization q]) rfl
      (.cons (show 3 ≤ p by omega) (.cons (show 5 ≤ q by omega) .nil))
      (by decide +kernel) (by decide +kernel)
      ((abundance_ratio_iff (sorted.imp (fun h => ne_of_lt h)) valid _).mp abund))
  | [p,q,r], _, sorted, valid, odd, positive, abund, prim =>
    exact third_case sorted valid odd positive abund prim
  | [p,q,r,s], _, sorted, valid, odd, positive, abund, prim =>
    exact fourth_case sorted valid odd positive abund prim
  | _ :: _ :: _ :: _ :: _ :: _, length, _, _, _, _, _, _ =>
    simp only [List.length_cons] at length
    omega

private theorem excludes_abundant_prefix {ps es : List ℕ} (nodup : ps.Nodup)
    (prime : ∀ p ∈ ps, p.Prime) {bounds : List ExpRange} (fits : Fits es bounds)
    {extra : ℕ} (extraLarge : 1 < extra)
    (prim : ∀ d ∈ (primeValue ps es * extra).properDivisors, ¬ Abundant d)
    (lower : 2 < valueRatio ps (bounds.map Prod.fst)) : False := by
  have pos := primeValue_pos prime es
  have divides := fitDvd (primes := ps) (fits_lower fits)
  have proper : primeValue ps (bounds.map Prod.fst) ∈ (primeValue ps es * extra).properDivisors :=
    Nat.mem_properDivisors.mpr ⟨divides.trans (dvd_mul_right _ _),
      (Nat.le_of_dvd pos divides).trans_lt (lt_mul_of_one_lt_right pos extraLarge)⟩
  exact prim _ proper ((abundance_ratio_iff nodup prime _).mpr lower)

private def checkGrowth (fixed : ℕ) (d : ℕ) :
    List ℕ → List ExpRange → List (List ℕ) → Bool
  | [], [], [] => true
  | p :: ps, b :: bs, terms :: tail =>
      (match b.2 with
       | none => AbundantLayers.checkOffsetDigit (fixed * primeValue ps (bs.map Prod.fst)) p d terms
       | some cap => decide (cap = b.1)) &&
      checkGrowth (fixed * p^b.1) d ps bs tail
  | _, _, _ => false

private theorem checkGrowth_sound {ps es : List ℕ} {bounds : List ExpRange} {terms : List (List ℕ)}
    {fixed d : ℕ} (hpos : 0 < fixed) (nodup : ps.Nodup) (prime : ∀ p ∈ ps, p.Prime)
    (fresh : ∀ p ∈ ps, ¬ p ∣ fixed) (fits : Fits es bounds)
    (base : AbundantLayers.MinusHalf (fixed * primeValue ps (bounds.map Prod.fst)) d)
    (ok : checkGrowth fixed d ps bounds terms = true) :
    AbundantLayers.MinusHalf (fixed * primeValue ps es) d := by
  induction ps generalizing es bounds fixed terms with
  | nil => simpa [primeValue] using base
  | cons p ps ih =>
    cases fits with
    | nil => cases terms <;> simp [checkGrowth] at ok
    | @cons e b es bs he fits =>
      cases terms with
      | nil => simp [checkGrowth] at ok
      | cons terms tail =>
        simp only [checkGrowth, Bool.and_eq_true] at ok
        have diss := List.nodup_cons.mp nodup
        have hp := prime p (by simp)
        have pFresh := fresh p (by simp)
        have psPrime : ∀ q ∈ ps, Nat.Prime q := fun q h => prime q (by simp [h])
        have nextFresh : ∀ q ∈ ps, ¬ q ∣ fixed * p^b.1 := by
          intro q hq dvd
          rcases (psPrime q hq).dvd_mul.mp dvd with h | h
          · exact fresh q (by simp [hq]) h
          · have eq := (Nat.prime_dvd_prime_iff_eq (psPrime q hq) hp).mp ((psPrime q hq).dvd_of_dvd_pow h)
            exact diss.1 (eq ▸ hq)
        have extended : AbundantLayers.MinusHalf ((fixed * p^b.1) * primeValue ps es) d := ih
          (Nat.mul_pos hpos (pow_pos hp.pos _)) diss.2 psPrime nextFresh fits
          (by simpa only [List.map_cons, primeValue, List.zipWith_cons_cons, List.prod_cons,
            mul_assoc] using base) ok.2
        cases ht : b.2 with
        | some cap =>
          have hcap : cap = b.1 := by simpa [ht] using ok.1
          have heq : e = b.1 := le_antisymm ((he.2 cap ht).trans hcap.le) he.1
          simpa only [heq, primeValue, List.zipWith_cons_cons, List.prod_cons, mul_assoc] using extended
        | none =>
          have hm : 0 < fixed * primeValue ps es := Nat.mul_pos hpos (primeValue_pos psPrime es)
          have avoid : ¬ p ∣ fixed * primeValue ps es := by
            rw [hp.dvd_mul]
            exact not_or.mpr ⟨pFresh, not_dvd_primeValue hp psPrime diss.1 es⟩
          have hdvd : fixed * primeValue ps (bs.map Prod.fst) ∣ fixed * primeValue ps es :=
            Nat.mul_dvd_mul (dvd_refl _) (fitDvd (primes := ps) (fits_lower fits))
          have next : AbundantLayers.checkOffsetDigit (fixed * primeValue ps (bs.map Prod.fst))
              p d terms = true := by simpa [ht] using ok.1
          obtain ⟨k, represented, twice⟩ := AbundantLayers.checkOffsetDigit_sound next
          have initial : AbundantLayers.MinusHalf ((fixed * primeValue ps es) * p^b.1) d := by
            simpa only [mul_assoc, mul_left_comm, mul_comm] using extended
          have all := AbundantLayers.same_deficit_from hm hp avoid initial
            (AbundantLayers.rep_of_dvd hdvd hm.ne' represented) twice he.1
          simpa only [primeValue, List.zipWith_cons_cons, List.prod_cons,
            mul_assoc, mul_left_comm, mul_comm] using all

private structure FiveBand where
  cap : ℕ
  offset : ℕ
  seed : AbundantLayers.SeedCoverage
  growth : List ℕ
  half : List ℕ
  digits : List (List ℕ)

/-- Postorder encoding of exponent trees. An even token gives twice a leaf index.
An odd token gives the cut and coordinate of a split. The universal coverage
checker certifies the resulting tree. -/
private def exponentTree (code : List ℕ) : RangeTree :=
  (code.foldl (fun stack item =>
    if item % 2 = 0 then .leaf (item / 2) :: stack
    else match stack with
      | right :: left :: rest => .split ((item / 2) % 4) (item / 8) left right :: rest
      | _ => stack) ([] : List RangeTree)).headD (.leaf 0)

private def checkFiveBand (ps : List ℕ) (floor : ℕ) (bs : List ExpRange) (row : FiveBand) : Bool :=
  let n := primeValue ps (bs.map Prod.fst)
  ((AbundantLayers.checkMinus n row.offset row.half && checkGrowth 1 row.offset ps bs row.digits) &&
    row.seed.checkGrowth n row.growth) &&
  ((decide (row.offset % 2 = 1) && decide (2 * row.seed.lo + row.offset ≤ floor * row.offset)) &&
    decide (row.cap * row.offset + 1 ≤ 2 * (row.seed.hi + row.growth.sum)))

private theorem checkFiveBand_sound {ps es : List ℕ} {bs : List ExpRange} {floor : ℕ} {row : FiveBand}
    (nodup : ps.Nodup) (prime : ∀ p ∈ ps, p.Prime) (fits : Fits es bs)
    {p e : ℕ} (pPrime : p.Prime) (pNew : p ∉ ps) (p3 : 3 ≤ p) (power : 0 < e)
    (pLow : floor ≤ p) (pHigh : p ≤ row.cap) (ok : checkFiveBand ps floor bs row = true) :
    HasHalfSum (primeValue ps es * p^e) := by
  simp only [checkFiveBand, Bool.and_eq_true, decide_eq_true_eq] at ok
  obtain ⟨⟨⟨half, steps⟩, band⟩, ⟨⟨odd, lower⟩, upper⟩⟩ := ok
  have pos := primeValue_pos prime es
  have base := AbundantLayers.checkMinus_sound half
  have grown := checkGrowth_sound (fixed := 1) (by decide) nodup prime
    (fun q h => (prime q h).not_dvd_one) fits (by simpa using base) steps
  have divides := fitDvd (primes := ps) (fits_lower fits)
  have reach k (lo : row.seed.lo ≤ k) (hi : k ≤ row.seed.hi + row.growth.sum) :=
    AbundantLayers.rep_of_dvd divides pos.ne' (AbundantLayers.SeedCoverage.checkGrowth_sound band lo hi)
  exact AbundantLayers.plusHalf_of_offsetBand pos pPrime p3 (Nat.odd_iff.mpr odd)
    (not_dvd_primeValue pPrime prime pNew es) power (by simpa using grown) reach
    (lower.trans (Nat.mul_le_mul_right _ pLow))
    ((Nat.add_le_add_right (Nat.mul_le_mul_right _ pHigh) _).trans upper)

private theorem smallRatio_of_floor {ps es : List ℕ} {bs : List ExpRange}
    (prime : ∀ p ∈ ps, p.Prime) (fits : Fits es bs) {p e floor : ℕ}
    (pPrime : p.Prime) (floor2 : 2 ≤ floor) (lower : floor ≤ p) :
    valueRatio ps es * primeRatio p e ≤ upperRatio ps bs * primeLimit floor := by
  have cap := valueRatio_le (fun p h => (prime p h).two_le) fits
  have pos := (valueRatio_nonneg (fun p h => (prime p h).two_le)).trans cap
  have capP := (primeRatio_lt_limit (e := e) pPrime.two_le).le.trans (primeLimit_antitone floor2 lower)
  exact mul_le_mul cap capP (primeRatio_nonneg pPrime.two_le) pos

private def checkFullFiveLeaf (ps : List ℕ) (floor : ℕ) (bands : List FiveBand)
    (i : ℕ) (bs : List ExpRange) : Bool :=
  match i with
  | 0 => decide (upperRatio ps bs * primeLimit floor ≤ 2)
  | 1 => decide (2 < valueRatio ps (bs.map Prod.fst))
  | j+2 => match bands[j]? with
    | none => false
    | some row => checkFiveBand ps floor bs row && decide (1 ≤ row.cap) &&
      decide (upperRatio ps bs * primeLimit (row.cap+1) ≤ 2)

private theorem checkFullFiveLeaf_sound {ps es : List ℕ} (nodup : ps.Nodup)
    (prime : ∀ p ∈ ps, p.Prime) {p e floor : ℕ}
    (pPrime : p.Prime) (pNew : p ∉ ps) (ePos : 0 < e) (floor3 : 3 ≤ floor)
    (pLow : floor ≤ p) (abund : 2 < valueRatio ps es * primeRatio p e)
    (prim : ∀ d ∈ (primeValue ps es * p^e).properDivisors, ¬ Abundant d)
    {bands : List FiveBand} {bs : List ExpRange} (fits : Fits es bs) {i : ℕ}
    (ok : checkFullFiveLeaf ps floor bands i bs = true) : HasHalfSum (primeValue ps es * p^e) := by
  rcases i with _ | _ | j
  · exact (abund.not_ge ((smallRatio_of_floor prime fits pPrime (by omega) pLow).trans
      (of_decide_eq_true ok))).elim
  · exact (excludes_abundant_prefix nodup prime fits (one_lt_pow₀ pPrime.one_lt ePos.ne') prim
      (of_decide_eq_true ok)).elim
  · cases hit : bands[j]? with
    | none => simp [checkFullFiveLeaf, hit] at ok
    | some row =>
      simp only [checkFullFiveLeaf, hit, Bool.and_eq_true, decide_eq_true_eq] at ok
      have pHigh : p ≤ row.cap := by
        by_contra! h
        exact abund.not_ge ((smallRatio_of_floor prime fits pPrime (by omega) h).trans ok.2)
      exact checkFiveBand_sound nodup prime fits pPrime pNew (floor3.trans pLow) ePos pLow pHigh ok.1.1

private structure FullFiveBucket where
  last : ℕ
  tree : RangeTree
  bands : List FiveBand

private def checkFullFiveBucket (ps : List ℕ) (bucket : FullFiveBucket) : Bool :=
  let four := ps ++ [bucket.last]
  checkRanges (checkFullFiveLeaf four (bucket.last+2) bucket.bands) (initialRanges four) bucket.tree

private def CoversFourthPrimes (lo hi : ℕ) (buckets : List FullFiveBucket) : Prop :=
  ∀ p : Fin (hi+1), lo < p.val → p.val.Prime → p.val ∈ buckets.map FullFiveBucket.last

private def FourthPrimeBlock (lo hi : ℕ) (buckets : List FullFiveBucket) : Prop :=
  ∀ i : Fin (hi-lo+1), (lo+i.val).Prime → lo+i.val ∈ buckets.map FullFiveBucket.last

private theorem fourthBlock_mem {lo hi p : ℕ} {rows : List FullFiveBucket}
    (ok : FourthPrimeBlock lo hi rows) (left : lo ≤ p) (right : p ≤ hi) (prime : p.Prime) :
    p ∈ rows.map FullFiveBucket.last := by
  have eq : lo + (p-lo) = p := by omega
  have valid : p-lo < hi-lo+1 := by omega
  simpa only [eq] using ok ⟨p-lo,valid⟩ (eq.symm ▸ prime)

private theorem checkedFive_of_fourth {ps es : List ℕ} {p q e lo hi : ℕ}
    (nodup : (ps ++ [p]).Nodup) (valid : ∀ q ∈ ps ++ [p], Nat.Prime q)
    (fits : Fits es (initialRanges (ps ++ [p])))
    (qPrime : q.Prime) (newQ : q ∉ ps ++ [p]) (ePos : 0 < e) (qLow : p+2 ≤ q)
    (abund : 2 < valueRatio (ps ++ [p]) es * primeRatio q e)
    (prim : ∀ d ∈ (primeValue (ps ++ [p]) es * q^e).properDivisors, ¬ Abundant d)
    {buckets : List FullFiveBucket} (checked : buckets.all (checkFullFiveBucket ps) = true)
    (cover : CoversFourthPrimes lo hi buckets) (fourth : lo < p) (bounded : p ≤ hi) :
    HasHalfSum (primeValue (ps ++ [p]) es * q^e) := by
  have hp : p.Prime := valid p (by simp)
  obtain ⟨bucket, member, eq⟩ := List.mem_map.mp (cover ⟨p, by omega⟩ fourth hp)
  change bucket.last = p at eq
  subst p
  exact checkRanges_sound (fun i _ atLeaf certificate =>
      checkFullFiveLeaf_sound nodup valid qPrime newQ ePos (by omega) qLow abund prim atLeaf (i := i) certificate)
    fits (List.all_eq_true.mp checked bucket member)

private def checkFourthFullLeaf (ps : List ℕ) (limit : ℕ) (i : ℕ) (bs : List ExpRange) : Bool :=
  if i = 0 then
    decide (upperRatio ps bs * primeLimit (limit+1) * primeLimit (limit+3) ≤ 2)
  else decide (2 < valueRatio ps (bs.map Prod.fst))

private def checkFourthTree (ps : List ℕ) (limit : ℕ) (tree : RangeTree) : Bool :=
  checkRanges (checkFourthFullLeaf ps limit) (initialRanges ps) tree

private theorem twoLastPrimes_le {ps es : List ℕ} (nodup : ps.Nodup)
    (prime : ∀ p ∈ ps, p.Prime) (fits : Fits es (initialRanges ps))
    {p q e f limit : ℕ} (pPrime : p.Prime) (qPrime : q.Prime) (ePos : 0 < e)
    (later : p + 2 ≤ q) (limitPos : 1 ≤ limit)
    (abund : 2 < valueRatio ps es * primeRatio p e * primeRatio q f)
    (primitive : ∀ d ∈ (primeValue ps es * (p^e * q^f)).properDivisors, ¬ Abundant d)
    {tree : RangeTree} (checked : checkFourthTree ps limit tree = true) :
    p ≤ limit := by
  by_contra! high
  refine checkRanges_sound ?_ fits checked
  intro i bounds atLeaf leaf
  by_cases zero : i = 0
  · have tooSmall : upperRatio ps bounds * primeLimit (limit+1) * primeLimit (limit+3) ≤ 2 := by
      simpa [checkFourthFullLeaf, zero] using leaf
    have cap := smallRatio_of_floor prime atLeaf pPrime (show 2 ≤ limit+1 by omega)
      (Nat.succ_le_of_lt high) (e := e)
    have pos : 0 ≤ upperRatio ps bounds := (valueRatio_nonneg (fun p h => (prime p h).two_le)).trans
      (valueRatio_le (fun p h => (prime p h).two_le) atLeaf)
    have capQ := (primeRatio_lt_limit (e := f) qPrime.two_le).le.trans
      (primeLimit_antitone (by omega : 2 ≤ limit+3) (by omega : limit+3 ≤ q))
    exact abund.not_ge ((mul_le_mul cap capQ (primeRatio_nonneg qPrime.two_le)
      (mul_nonneg pos (primeLimit_nonneg (by omega : 2 ≤ limit+1)))).trans tooSmall)
  · have extra : 1 < p^e * q^f := (one_lt_pow₀ pPrime.one_lt ePos.ne').trans_le
      (Nat.le_mul_of_pos_right _ (pow_pos qPrime.pos _))
    exact excludes_abundant_prefix nodup prime atLeaf extra primitive
      (by simpa [checkFourthFullLeaf, zero] using leaf)

private theorem full_five_prime_floors {p q r s t a b c d e : ℕ}
    (p3 : 3 ≤ p) (pOdd : p % 2 = 1) (qOdd : q % 2 = 1)
    (rOdd : r % 2 = 1) (sOdd : s % 2 = 1) (tOdd : t % 2 = 1)
    (pq : p < q) (qr : q < r) (rs : r < s) (st : s < t) (qPrime : q.Prime)
    (ab : 2 < valueRatio [p,q,r,s,t] [a,b,c,d,e]) :
    p = 3 ∧ ((q = 5 ∧ r ≤ 46) ∨ (q = 7 ∧ r ≤ 22) ∨ (q = 11 ∧ r ≤ 14)) := by
  have pEq : p = 3 := by
    by_contra ne
    exact excludes_floors (ps := [p,q,r,s,t]) (es := [a,b,c,d,e]) rfl
      (.cons (show 5 ≤ p by omega) (.cons (show 7 ≤ q by omega)
      (.cons (show 9 ≤ r by omega) (.cons (show 11 ≤ s by omega) (.cons (show 13 ≤ t by omega) .nil)))))
      (by decide +kernel) (by decide +kernel) ab
  have qBound : q ≤ 12 := by
    by_contra! late
    exact excludes_floors (ps := [p,q,r,s,t]) (es := [a,b,c,d,e]) rfl
      (.cons (show 3 ≤ p by omega) (.cons (show 13 ≤ q by omega) (.cons (show 15 ≤ r by omega)
      (.cons (show 17 ≤ s by omega) (.cons (show 19 ≤ t by omega) .nil)))))
      (by decide +kernel) (by decide +kernel) ab
  have qNot9 : q ≠ 9 := by intro eq; subst q; exact (by decide : ¬ Nat.Prime 9) qPrime
  refine ⟨pEq, ?_⟩
  rcases (show q = 5 ∨ q = 7 ∨ q = 11 by omega) with q5 | q7 | q11
  · refine Or.inl ⟨q5, ?_⟩
    by_contra! late
    exact excludes_floors (ps := [p,q,r,s,t]) (es := [a,b,c,d,e]) rfl
      (.cons (show 3 ≤ p by omega) (.cons (show 5 ≤ q by omega) (.cons (show 47 ≤ r by omega)
      (.cons (show 49 ≤ s by omega) (.cons (show 51 ≤ t by omega) .nil)))))
      (by decide +kernel) (by decide +kernel) ab
  · refine Or.inr (Or.inl ⟨q7, ?_⟩)
    by_contra! late
    exact excludes_floors (ps := [p,q,r,s,t]) (es := [a,b,c,d,e]) rfl
      (.cons (show 3 ≤ p by omega) (.cons (show 7 ≤ q by omega) (.cons (show 23 ≤ r by omega)
      (.cons (show 25 ≤ s by omega) (.cons (show 27 ≤ t by omega) .nil)))))
      (by decide +kernel) (by decide +kernel) ab
  · refine Or.inr (Or.inr ⟨q11, ?_⟩)
    by_contra! late
    exact excludes_floors (ps := [p,q,r,s,t]) (es := [a,b,c,d,e]) rfl
      (.cons (show 3 ≤ p by omega) (.cons (show 11 ≤ q by omega) (.cons (show 15 ≤ r by omega)
      (.cons (show 17 ≤ s by omega) (.cons (show 19 ≤ t by omega) .nil)))))
      (by decide +kernel) (by decide +kernel) ab

open AbundantLayers

set_option maxRecDepth 6000 in
private theorem fiveGroup3_5_7_bound :
    checkFourthTree [3, 5, 7] 208 ((exponentTree [0, 0, 2, 13, 2, 11, 2, 17, 9])) = true := by decide +kernel

private def fiveGroup3_5_7_0 : List FullFiveBucket := [
  ⟨11, (exponentTree [4, 2, 15, 2, 13, 2, 11, 2, 9]), [
    ⟨384,1,fiveSeed0,[11, 15, 21, 33, 35, 55, 77],[1, 5, 21, 165, 385],[[],[],[],[]]⟩
  ]⟩,
  ⟨13, (exponentTree [4, 2, 13, 2, 11, 2, 9]), [
    ⟨104,1,fiveSeed1,[15, 21],[1, 3, 7, 21, 195, 455],[[],[],[],[1, 5]]⟩
  ]⟩,
  ⟨17, (exponentTree [4, 2, 11, 2, 9]), [
    ⟨119,3,fiveSeed2,[35, 51, 85],[1, 5, 35, 255, 595],[[],[],[1, 3, 5],[3, 21]]⟩
  ]⟩,
  ⟨19, (exponentTree [4, 6, 2, 19, 2, 13, 11, 2, 9]), [
    ⟨67,3,fiveSeed3,[35, 57],[1, 3, 7, 35, 285, 665],[[],[],[1, 3, 5],[1, 5, 21]]⟩,
    ⟨363,3,fiveSeed4,[25, 35, 57, 75, 95, 105, 133],[1, 3, 57, 175, 1425, 3325],[[],[],[],[1, 5, 21]]⟩
  ]⟩,
  ⟨23, (exponentTree [4, 6, 2, 13, 11, 2, 9]), [
    ⟨41,3,fiveSeed5,[35],[21, 35, 345, 805],[[],[],[1, 3, 5],[5, 7, 21]]⟩,
    ⟨230,5,fiveSeed6,[25, 35, 69, 75, 105, 115, 161],[5, 105, 175, 1725, 4025],[[],[3, 7],[],[5, 15, 35]]⟩
  ]⟩,
  ⟨29, (exponentTree [0, 4, 6, 2, 19, 13, 11, 2, 9]), [
    ⟨73,5,fiveSeed7,[29, 35, 75],[5, 7, 145, 203, 2175, 5075],[[],[3, 7],[],[3, 7, 25, 35]]⟩,
    ⟨899,3,fiveSeed7,[29, 35, 49, 75, 87, 105, 145, 147, 175, 203, 245, 435],[1, 3, 7, 105, 245, 2175, 15225, 35525],[[],[],[1, 3, 5],[7, 35]]⟩
  ]⟩,
  ⟨31, (exponentTree [0, 4, 6, 8, 2, 15, 2, 27, 2, 21, 19, 13, 11, 2, 9]), [
    ⟨62,5,fiveSeed8,[31, 35, 75],[1, 5, 7, 155, 217, 2325, 5425],[[],[3, 7],[],[75]]⟩,
    ⟨293,3,fiveSeed8,[31, 35, 49, 75, 93, 105, 147],[1, 35, 105, 245, 2325, 16275, 37975],[[],[],[1, 3, 5],[3, 7, 35]]⟩,
    ⟨1060,3,fiveSeed8,[31, 35, 49, 75, 93, 105, 125, 147, 155, 175, 217, 245, 375],[7, 35, 375, 1519, 11625, 81375, 189875],[[],[],[],[]]⟩
  ]⟩,
  ⟨37, (exponentTree [0, 4, 11, 2, 9]), [
    ⟨1295,5,fiveSeed9,[35, 37, 75, 105, 111, 175, 185, 259, 525, 555, 777, 925],[1, 15, 185, 259, 2775, 6475],[[],[3, 7],[15],[15, 75]]⟩
  ]⟩
]

set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
private theorem fiveGroup3_5_7_0_ok :
    fiveGroup3_5_7_0.all (checkFullFiveBucket [3, 5, 7]) = true := by decide +kernel

private def fiveGroup3_5_7_1 : List FullFiveBucket := [
  ⟨41, (exponentTree [0, 4, 11, 2, 9]), [
    ⟨287,5,fiveSeed9,[35, 41, 75, 105, 123, 175, 205],[3, 15, 205, 287, 3075, 7175],[[],[3, 7],[15],[25, 75]]⟩
  ]⟩,
  ⟨43, (exponentTree [4, 2, 9]), [
    ⟨215,5,fiveSeed10,[129, 215, 301],[105, 645, 1505],[[],[3, 7],[15],[105]]⟩
  ]⟩,
  ⟨47, (exponentTree [4, 2, 9]), [
    ⟨150,5,fiveSeed11,[141, 235],[3, 7, 105, 705, 1645],[[],[3, 7],[15],[3, 7, 105]]⟩
  ]⟩,
  ⟨53, (exponentTree [4, 2, 9]), [
    ⟨110,5,fiveSeed12,[],[1, 3, 21, 105, 795, 1855],[[],[3, 7],[15],[1, 3, 21, 105]]⟩
  ]⟩,
  ⟨59, (exponentTree [4, 2, 9]), [
    ⟨90,5,fiveSeed13,[],[5, 35, 105, 885, 2065],[[],[3, 7],[15],[5, 35, 105]]⟩
  ]⟩,
  ⟨61, (exponentTree [4, 2, 9]), [
    ⟨86,5,fiveSeed14,[105],[3, 7, 35, 105, 915, 2135],[[],[3, 7],[15],[3, 7, 35, 105]]⟩
  ]⟩,
  ⟨67, (exponentTree [4, 2, 9]), [
    ⟨76,5,fiveSeed15,[105],[1, 3, 21, 35, 105, 1005, 2345],[[],[3, 7],[15],[1, 3, 21, 35, 105]]⟩
  ]⟩,
  ⟨71, (exponentTree [0, 2, 9]), []⟩
]

set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
private theorem fiveGroup3_5_7_1_ok :
    fiveGroup3_5_7_1.all (checkFullFiveBucket [3, 5, 7]) = true := by decide +kernel

private def fiveGroup3_5_7_2 : List FullFiveBucket := [
  ⟨73, (exponentTree [0, 2, 9]), []⟩,
  ⟨79, (exponentTree [0, 2, 9]), []⟩,
  ⟨83, (exponentTree [0, 2, 9]), []⟩,
  ⟨89, (exponentTree [0, 2, 9]), []⟩,
  ⟨97, (exponentTree [0, 2, 9]), []⟩,
  ⟨101, (exponentTree [0, 2, 9]), []⟩,
  ⟨103, (exponentTree [0, 2, 9]), []⟩,
  ⟨107, (exponentTree [0, 4, 2, 13, 2, 11, 2, 17, 9]), [
    ⟨5564,1,fiveSeed16,[9, 15, 21, 35, 45, 63, 105, 107, 315, 321, 535, 749, 963],[1, 7, 45, 749, 4815, 11235],[[],[],[],[1, 7, 45]]⟩
  ]⟩
]

set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
private theorem fiveGroup3_5_7_2_ok :
    fiveGroup3_5_7_2.all (checkFullFiveBucket [3, 5, 7]) = true := by decide +kernel

private def fiveGroup3_5_7_3 : List FullFiveBucket := [
  ⟨109, (exponentTree [0, 4, 2, 13, 2, 11, 2, 17, 9]), [
    ⟨2834,1,fiveSeed16,[9, 15, 21, 35, 45, 63, 105, 109, 315, 327, 545],[9, 45, 763, 4905, 11445],[[],[],[],[9, 45]]⟩
  ]⟩,
  ⟨113, (exponentTree [0, 4, 2, 13, 2, 11, 2, 17, 9]), [
    ⟨1469,1,fiveSeed16,[9, 15, 21, 35, 45, 63, 105, 113, 315, 339],[1, 3, 7, 45, 791, 5085, 11865],[[],[],[],[1, 3, 7, 45]]⟩
  ]⟩,
  ⟨127, (exponentTree [0, 4, 2, 13, 2, 11, 2, 17, 9]), [
    ⟨601,1,fiveSeed16,[9, 15, 21, 35, 45, 63, 105],[63, 889, 5715, 13335],[[],[],[],[63]]⟩
  ]⟩,
  ⟨131, (exponentTree [0, 4, 2, 13, 2, 11, 2, 17, 9]), [
    ⟨524,1,fiveSeed16,[9, 15, 21, 35, 45, 63, 105],[5, 15, 45, 917, 5895, 13755],[[],[],[],[5, 15, 45]]⟩
  ]⟩,
  ⟨137, (exponentTree [0, 4, 2, 13, 2, 11, 2, 17, 9]), [
    ⟨446,1,fiveSeed16,[9, 15, 21, 35, 45, 63, 105],[5, 63, 959, 6165, 14385],[[],[],[],[5, 63]]⟩
  ]⟩,
  ⟨139, (exponentTree [0, 4, 2, 13, 2, 11, 2, 17, 9]), [
    ⟨426,1,fiveSeed16,[9, 15, 21, 35, 45, 63, 105],[1, 5, 63, 973, 6255, 14595],[[],[],[],[1, 5, 63]]⟩
  ]⟩,
  ⟨149, (exponentTree [0, 4, 2, 13, 2, 11, 2, 17, 9]), [
    ⟨353,1,fiveSeed16,[9, 15, 21, 35, 45, 63],[1, 3, 7, 63, 1043, 6705, 15645],[[],[],[],[1, 3, 7, 63]]⟩
  ]⟩,
  ⟨151, (exponentTree [0, 4, 2, 13, 2, 11, 2, 17, 9]), [
    ⟨342,1,fiveSeed16,[9, 15, 21, 35, 45, 63],[3, 9, 63, 1057, 6795, 15855],[[],[],[],[3, 9, 63]]⟩
  ]⟩
]

set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
private theorem fiveGroup3_5_7_3_ok :
    fiveGroup3_5_7_3.all (checkFullFiveBucket [3, 5, 7]) = true := by decide +kernel

private def fiveGroup3_5_7_4 : List FullFiveBucket := [
  ⟨157, (exponentTree [0, 4, 2, 13, 2, 11, 2, 17, 9]), [
    ⟨314,1,fiveSeed16,[9, 15, 21, 35, 45, 63],[15, 63, 1099, 7065, 16485],[[],[],[],[15, 63]]⟩
  ]⟩,
  ⟨163, (exponentTree [0, 4, 2, 13, 2, 11, 2, 17, 9]), [
    ⟨293,1,fiveSeed16,[9, 15, 21, 35, 45, 63],[3, 15, 63, 1141, 7335, 17115],[[],[],[],[3, 15, 63]]⟩
  ]⟩,
  ⟨167, (exponentTree [0, 4, 2, 13, 2, 11, 2, 17, 9]), [
    ⟨281,1,fiveSeed16,[9, 15, 21, 35, 45, 63],[5, 15, 63, 1169, 7515, 17535],[[],[],[],[5, 15, 63]]⟩
  ]⟩,
  ⟨173, (exponentTree [0, 4, 2, 13, 2, 11, 2, 17, 9]), [
    ⟨265,1,fiveSeed16,[9, 15, 21, 35, 45],[1, 7, 15, 63, 1211, 7785, 18165],[[],[],[],[1, 7, 15, 63]]⟩
  ]⟩,
  ⟨179, (exponentTree [0, 4, 2, 13, 2, 11, 2, 17, 9]), [
    ⟨252,1,fiveSeed16,[9, 15, 21, 35, 45],[5, 21, 63, 1253, 8055, 18795],[[],[],[],[5, 21, 63]]⟩
  ]⟩,
  ⟨181, (exponentTree [0, 4, 2, 13, 2, 11, 2, 17, 9]), [
    ⟨248,1,fiveSeed16,[9, 15, 21, 35, 45],[1, 5, 21, 63, 1267, 8145, 19005],[[],[],[],[1, 5, 21, 63]]⟩
  ]⟩,
  ⟨191, (exponentTree [0, 4, 2, 13, 2, 11, 2, 17, 9]), [
    ⟨231,1,fiveSeed16,[9, 15, 21, 35, 45],[1, 3, 7, 21, 63, 955, 1719, 6685, 8595, 12033],[[],[],[],[1, 3, 7, 21, 63]]⟩
  ]⟩,
  ⟨193, (exponentTree [0, 4, 2, 13, 2, 11, 2, 17, 9]), [
    ⟨229,1,fiveSeed16,[9, 15, 21, 35, 45],[3, 9, 21, 63, 965, 1737, 6755, 8685, 12159],[[],[],[],[3, 9, 21, 63]]⟩
  ]⟩
]

set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
private theorem fiveGroup3_5_7_4_ok :
    fiveGroup3_5_7_4.all (checkFullFiveBucket [3, 5, 7]) = true := by decide +kernel

private def fiveGroup3_5_7_5 : List FullFiveBucket := [
  ⟨197, (exponentTree [0, 4, 2, 13, 2, 11, 2, 17, 9]), [
    ⟨223,1,fiveSeed16,[9, 15, 21, 35, 45],[35, 63, 985, 1773, 6895, 8865, 12411],[[],[],[],[35, 63]]⟩
  ]⟩,
  ⟨199, (exponentTree [0, 4, 2, 13, 2, 11, 2, 17, 9]), [
    ⟨221,1,fiveSeed16,[9, 15, 21, 35, 45],[1, 35, 63, 995, 1791, 6965, 8955, 12537],[[],[],[],[1, 35, 63]]⟩
  ]⟩
]

set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
private theorem fiveGroup3_5_7_5_ok :
    fiveGroup3_5_7_5.all (checkFullFiveBucket [3, 5, 7]) = true := by decide +kernel

private def fiveGroup3_5_7 : List FullFiveBucket := fiveGroup3_5_7_0 ++ fiveGroup3_5_7_1 ++ fiveGroup3_5_7_2 ++ fiveGroup3_5_7_3 ++ fiveGroup3_5_7_4 ++ fiveGroup3_5_7_5
private theorem fiveGroup3_5_7_ok : fiveGroup3_5_7.all (checkFullFiveBucket [3, 5, 7]) = true := by
  simp [fiveGroup3_5_7, List.all_append, fiveGroup3_5_7_0_ok, fiveGroup3_5_7_1_ok, fiveGroup3_5_7_2_ok, fiveGroup3_5_7_3_ok, fiveGroup3_5_7_4_ok, fiveGroup3_5_7_5_ok]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
private theorem fiveGroup3_5_7_covers : CoversFourthPrimes 7 208 fiveGroup3_5_7 := by
  unfold CoversFourthPrimes
  decide +kernel

set_option maxRecDepth 6000 in
private theorem fiveGroup3_5_11_bound :
    checkFourthTree [3, 5, 11] 286 ((exponentTree [0, 0, 0, 2, 11, 17, 9])) = true := by decide +kernel

private def fiveGroup3_5_11_0 : List FullFiveBucket := [
  ⟨13, (exponentTree [4, 2, 9]), [
    ⟨143,17,fiveSeed17,[39, 55, 65, 143, 165, 195, 429, 715],[11, 143, 195, 715],[[],[1, 33],[5, 15, 65],[3, 11, 33, 55]]⟩
  ]⟩,
  ⟨17, (exponentTree [4, 2, 9]), [
    ⟨38,7,fiveSeed18,[51, 55],[5, 17, 187, 255, 935],[[],[3, 11],[3, 15, 17],[1, 55]]⟩
  ]⟩,
  ⟨19, (exponentTree [4, 6, 2, 13, 2, 11, 2, 17, 9]), [
    ⟨30,7,fiveSeed19,[55],[1, 5, 19, 209, 285, 1045],[[],[3, 11],[1, 15, 19],[3, 5, 55]]⟩,
    ⟨494,1,fiveSeed20,[33, 45, 55, 57, 95],[3, 5, 19, 495, 1045, 3135],[[],[],[],[9]]⟩
  ]⟩,
  ⟨23, (exponentTree [0, 4, 2, 11, 2, 17, 9]), [
    ⟨299,3,fiveSeed21,[45, 55, 69, 99, 115],[1, 5, 15, 115, 495, 1265, 3795],[[],[],[15],[33]]⟩
  ]⟩,
  ⟨29, (exponentTree [0, 4, 2, 11, 2, 17, 9]), [
    ⟨79,3,fiveSeed22,[45, 55],[11, 29, 261, 495, 1595, 4785],[[],[],[15],[9, 33]]⟩
  ]⟩,
  ⟨31, (exponentTree [0, 4, 2, 11, 2, 17, 9]), [
    ⟨67,3,fiveSeed23,[45],[15, 341, 495, 1705, 5115],[[],[],[15],[45]]⟩
  ]⟩,
  ⟨37, (exponentTree [0, 4, 2, 11, 6, 2, 13, 2, 25, 2, 11, 17, 9]), [
    ⟨49,3,fiveSeed24,[45],[9, 45, 407, 555, 2035, 6105],[[],[],[15],[9, 45]]⟩,
    ⟨296,3,fiveSeed25,[37, 45, 55, 99, 111, 135],[1, 5, 11, 999, 2035, 6105, 18315],[[],[],[],[9, 45]]⟩
  ]⟩,
  ⟨41, (exponentTree [0, 4, 2, 11, 6, 2, 13, 2, 25, 2, 11, 17, 9]), [
    ⟨43,3,fiveSeed26,[],[1, 15, 495, 615, 2255, 6765],[[],[],[15],[5, 55]]⟩,
    ⟨164,3,fiveSeed27,[41, 45, 55, 99],[5, 55, 1845, 4059, 5535, 6765, 12177],[[],[],[],[5, 55]]⟩
  ]⟩
]

set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
private theorem fiveGroup3_5_11_0_ok :
    fiveGroup3_5_11_0.all (checkFullFiveBucket [3, 5, 11]) = true := by decide +kernel

private def fiveGroup3_5_11_1 : List FullFiveBucket := [
  ⟨43, (exponentTree [0, 0, 4, 2, 15, 2, 13, 2, 19, 11, 6, 8, 2, 15, 2, 21, 13, 2, 25, 2, 11, 17, 9]), [
    ⟨3224,3,fiveSeed28,[43, 45, 55, 75, 99, 129, 165, 215, 225, 275, 387, 473, 495, 645, 825, 1075],[1, 9, 225, 1419, 4257, 11825, 35475],[[],[],[],[]]⟩,
    ⟨138,3,fiveSeed29,[43, 45, 55],[3, 5, 55, 1935, 4257, 5805, 7095, 12771],[[],[],[],[3, 5, 55]]⟩,
    ⟨4256,3,fiveSeed29,[43, 45, 55, 99, 121, 129, 135, 165, 215, 297, 363, 387, 473, 495, 605, 645, 1089, 1161],[5, 15, 215, 12771, 26015, 78045, 234135],[[],[],[],[]]⟩
  ]⟩,
  ⟨47, (exponentTree [0, 0, 4, 2, 13, 2, 19, 11, 6, 8, 2, 33, 2, 13, 25, 2, 11, 17, 9]), [
    ⟨558,1,fiveSeed30,[45, 47, 55, 75],[3, 5, 15, 235, 1551, 4653, 12925, 38775],[[],[],[],[3, 5, 15]]⟩,
    ⟨1034,1,fiveSeed31,[45, 47, 55, 99, 135, 141],[15, 55, 2115, 4653, 6345, 7755, 13959],[[],[],[5],[3, 5, 15]]⟩,
    ⟨1034,1,fiveSeed31,[45, 47, 55, 81, 99, 135],[15, 55, 3807, 7755, 23265, 69795],[[],[],[],[3, 5, 15]]⟩
  ]⟩,
  ⟨53, (exponentTree [0, 0, 4, 2, 13, 2, 19, 11, 6, 8, 10, 12, 2, 15, 2, 49, 41, 33, 2, 13, 25, 2, 11, 17, 9]), [
    ⟨235,1,fiveSeed30,[45, 53],[1, 15, 275, 1749, 5247, 14575, 43725],[[],[],[],[1, 25]]⟩,
    ⟨292,1,fiveSeed31,[45, 53],[9, 15, 55, 2385, 5247, 7155, 8745, 15741],[[],[],[5],[11, 15]]⟩,
    ⟨292,1,fiveSeed31,[45, 53],[9, 15, 55, 4293, 8745, 26235, 78705],[[],[],[],[11, 15]]⟩,
    ⟨1484,1,fiveSeed31,[45, 53, 55, 81, 99, 135, 159, 165],[3, 15, 55, 165, 12879, 26235, 78705, 236115],[[],[],[],[11, 15]]⟩,
    ⟨8744,1,fiveSeed31,[45, 53, 55, 81, 99, 135, 159, 165, 243, 265, 297, 405, 477, 495, 583, 729, 795],[33, 99, 583, 38637, 78705, 236115, 708345],[[],[],[],[]]⟩
  ]⟩,
  ⟨59, (exponentTree [0, 0, 4, 2, 13, 6, 2, 15, 2, 27, 2, 13, 19, 11, 8, 10, 2, 13, 25, 2, 11, 17, 9]), [
    ⟨161,1,fiveSeed30,[45],[1, 3, 25, 295, 1947, 5841, 16225, 48675],[[],[],[],[1, 3, 25]]⟩,
    ⟨16224,1,fiveSeed30,[45, 55, 59, 75, 99, 125, 165, 177, 225, 275, 295, 375, 495, 531, 649, 825, 885, 1125, 1375, 1475],[3, 45, 99, 1475, 9735, 29205, 81125, 243375],[[],[],[],[]]⟩,
    ⟨186,1,fiveSeed31,[45],[3, 11, 15, 59, 2655, 5841, 7965, 9735, 17523],[[],[],[5],[3, 11, 15]]⟩,
    ⟨797,1,fiveSeed31,[45, 55, 59, 81, 99],[3, 11, 15, 59, 4779, 9735, 29205, 87615],[[1],[],[],[3, 11, 15]]⟩
  ]⟩,
  ⟨61, (exponentTree [0, 0, 4, 2, 13, 6, 2, 27, 2, 13, 19, 11, 8, 10, 2, 13, 25, 2, 11, 17, 9]), [
    ⟨148,1,fiveSeed30,[45],[5, 25, 305, 2013, 6039, 16775, 50325],[[],[],[],[5, 25]]⟩,
    ⟨2946,1,fiveSeed30,[45, 55, 61, 75, 99, 125, 165, 183, 225, 275, 305],[1, 11, 15, 125, 1525, 10065, 30195, 83875, 251625],[[],[],[],[5, 25]]⟩,
    ⟨168,1,fiveSeed31,[45],[3, 27, 61, 2745, 6039, 8235, 10065, 18117],[[],[],[5],[3, 27]]⟩,
    ⟨549,1,fiveSeed31,[45, 55, 61, 81],[1, 9, 81, 4941, 10065, 30195, 90585],[[1],[],[],[3, 27]]⟩
  ]⟩,
  ⟨67, (exponentTree [0, 0, 4, 6, 8, 10, 2, 29, 15, 21, 13, 12, 2, 13, 19, 11, 14, 16, 18, 2, 15, 2, 21, 2, 33, 13, 25, 2, 11, 17, 9]), [
    ⟨121,1,fiveSeed32,[],[5, 99, 2475, 6633, 18425, 55275],[[],[],[],[33]]⟩,
    ⟨1399,1,fiveSeed30,[45, 55, 67, 75, 99, 121, 165, 201],[5, 55, 1089, 27225, 72963, 202675, 608025],[[],[],[],[33]]⟩,
    ⟨5383,1,fiveSeed30,[45, 55, 67, 75, 99, 121, 165, 201, 225, 275, 335, 363, 495, 603],[5, 55, 605, 11979, 299475, 802593, 2229425, 6688275],[[],[],[5],[]]⟩,
    ⟨31982,1,fiveSeed30,[45, 55, 67, 75, 99, 121, 165, 201, 225, 275, 335, 363, 495, 603, 605, 737, 825, 1005, 1089, 1331, 1675, 1815, 2211, 2475],[5, 55, 3993, 40535, 802593, 20064825, 53773731, 149371475, 448114425],[[],[],[],[33]]⟩,
    ⟨4355,5,fiveSeed30,[45, 55, 67, 75, 99, 125, 165, 201, 225, 275, 335, 375, 495, 603, 737, 825, 1005, 1125, 1375, 1675, 2211],[25, 495, 12375, 33165, 92125, 276375],[[],[1, 9],[],[165]]⟩,
    ⟨134,1,fiveSeed31,[45],[1, 99, 3015, 6633, 9045, 11055, 19899],[[],[],[5],[33]]⟩,
    ⟨302,1,fiveSeed31,[45, 55],[1, 99, 5427, 11055, 33165, 99495],[[1],[],[],[33]]⟩,
    ⟨9044,1,fiveSeed31,[45, 55, 67, 81, 99, 121, 135, 165, 201, 297, 335, 363, 405, 495, 603, 605, 737],[1, 15, 1089, 59697, 121605, 364815, 1094445],[[],[],[],[]]⟩
  ]⟩,
  ⟨71, (exponentTree [0, 0, 4, 6, 2, 13, 19, 11, 8, 10, 12, 14, 16, 2, 29, 15, 21, 2, 33, 13, 25, 2, 11, 17, 9]), [
    ⟨1225,1,fiveSeed30,[45, 55, 71, 75, 99, 165, 213],[33, 225, 2475, 7029, 19525, 58575],[[],[],[5],[1, 9, 25]]⟩,
    ⟨923,5,fiveSeed30,[45, 55, 71, 75, 99, 125, 165, 213, 225, 275, 355, 375, 495],[165, 1125, 12375, 35145, 97625, 292875],[[],[1, 9],[],[1, 9, 165]]⟩,
    ⟨121,1,fiveSeed33,[],[3, 5, 27, 1917, 3905, 11715, 35145],[[],[],[5],[3, 5, 27]]⟩,
    ⟨240,1,fiveSeed31,[45, 55],[1, 9, 15, 81, 5751, 11715, 35145, 105435],[[1],[],[],[3, 5, 27]]⟩,
    ⟨1349,1,fiveSeed31,[45, 55, 71, 81, 99, 121, 135, 165],[1, 81, 1089, 63261, 128865, 386595, 1159785],[[],[],[],[3, 5, 27]]⟩,
    ⟨5324,1,fiveSeed31,[45, 55, 71, 81, 99, 121, 135, 165, 213, 297, 355, 363, 405, 495],[1, 15, 891, 11979, 695871, 1417515, 4252545, 12757635],[[],[],[5],[]]⟩,
    ⟨17324,1,fiveSeed31,[45, 55, 71, 81, 99, 121, 135, 165, 213, 297, 355, 363, 405, 495, 605, 639, 781, 891, 1065, 1089, 1331],[1, 81, 1089, 63261, 850509, 49406841, 100643565, 301930695, 905792085],[[],[],[],[3, 5, 27]]⟩
  ]⟩,
  ⟨73, (exponentTree [0, 0, 4, 6, 2, 13, 19, 11, 8, 10, 12, 2, 33, 13, 25, 2, 11, 17, 9]), [
    ⟨828,1,fiveSeed30,[45, 55, 73, 75, 99, 165],[5, 55, 275, 2475, 7227, 20075, 60225],[[],[],[5],[3, 33]]⟩,
    ⟨678,5,fiveSeed30,[45, 55, 73, 75, 99, 125, 165, 219, 225, 275, 365],[25, 275, 1375, 12375, 36135, 100375, 301125],[[],[1, 9],[],[15, 165]]⟩,
    ⟨115,1,fiveSeed34,[],[3, 33, 1971, 4015, 12045, 36135],[[],[],[5],[3, 33]]⟩,
    ⟨219,1,fiveSeed31,[45],[1, 9, 99, 5913, 12045, 36135, 108405],[[1],[],[],[3, 33]]⟩,
    ⟨2627,1,fiveSeed31,[45, 55, 73, 81, 99, 121, 135, 165, 219, 297],[1, 9, 99, 1095, 65043, 132495, 397485, 1192455],[[],[],[5],[3, 33]]⟩
  ]⟩
]

set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
private theorem fiveGroup3_5_11_1_ok :
    fiveGroup3_5_11_1.all (checkFullFiveBucket [3, 5, 11]) = true := by decide +kernel

private def fiveGroup3_5_11_2 : List FullFiveBucket := [
  ⟨79, (exponentTree [0, 0, 4, 6, 2, 13, 19, 11, 8, 10, 12, 2, 33, 13, 25, 2, 11, 17, 9]), [
    ⟨442,1,fiveSeed30,[45, 55, 75],[1, 5, 33, 395, 2607, 7821, 21725, 65175],[[],[],[5],[1, 5, 33]]⟩,
    ⟨395,5,fiveSeed30,[45, 55, 75, 79, 99, 125, 165, 225, 237],[5, 25, 165, 1975, 13035, 39105, 108625, 325875],[[],[1, 9],[],[5, 25, 165]]⟩,
    ⟨103,1,fiveSeed35,[],[1, 5, 33, 2133, 4345, 13035, 39105],[[],[],[5],[1, 5, 33]]⟩,
    ⟨178,1,fiveSeed31,[45],[1, 3, 15, 99, 6399, 13035, 39105, 117315],[[1],[],[],[1, 5, 33]]⟩,
    ⟨697,1,fiveSeed31,[45, 55, 79, 81, 99],[1, 3, 15, 99, 1185, 70389, 143385, 430155, 1290465],[[],[],[5],[1, 5, 33]]⟩
  ]⟩,
  ⟨83, (exponentTree [0, 0, 4, 6, 2, 13, 19, 11, 8, 10, 12, 14, 2, 21, 2, 41, 33, 13, 25, 2, 11, 17, 9]), [
    ⟨347,1,fiveSeed30,[45, 55, 75],[3, 5, 33, 415, 2739, 8217, 22825, 68475],[[],[],[5],[3, 5, 33]]⟩,
    ⟨318,5,fiveSeed30,[45, 55, 75, 83, 99, 125, 165, 225],[15, 25, 165, 2075, 13695, 41085, 114125, 342375],[[],[1, 9],[],[15, 25, 165]]⟩,
    ⟨97,1,fiveSeed36,[],[3, 5, 33, 2241, 4565, 13695, 41085],[[],[],[5],[3, 5, 33]]⟩,
    ⟨161,1,fiveSeed31,[45],[1, 9, 15, 99, 6723, 13695, 41085, 123255],[[1],[],[],[3, 5, 33]]⟩,
    ⟨487,1,fiveSeed31,[45, 55, 81],[3, 121, 1245, 73953, 150645, 451935, 1355805],[[],[],[5],[3, 5, 33]]⟩,
    ⟨18777,1,fiveSeed31,[45, 55, 81, 83, 99, 121, 135, 165, 243, 249, 297, 363, 405, 415, 495, 605, 747, 891, 913, 1089, 1215, 1245],[1, 9, 363, 3735, 221859, 451935, 1355805, 4067415],[[],[],[],[3, 5, 33]]⟩
  ]⟩,
  ⟨89, (exponentTree [0, 0, 4, 6, 2, 13, 19, 11, 0, 8, 10, 12, 14, 2, 15, 2, 49, 2, 21, 41, 33, 13, 25, 2, 11, 17, 9]), [
    ⟨270,1,fiveSeed30,[45, 55],[11, 33, 445, 2937, 8811, 24475, 73425],[[],[],[5],[11, 33]]⟩,
    ⟨252,5,fiveSeed30,[45, 55, 75, 89, 99, 125, 165],[55, 165, 2225, 14685, 44055, 122375, 367125],[[],[1, 9],[],[55, 165]]⟩,
    ⟨142,1,fiveSeed31,[45],[1, 33, 99, 7209, 14685, 44055, 132165],[[1],[],[],[11, 33]]⟩,
    ⟨348,1,fiveSeed31,[45, 55, 81],[1, 11, 121, 1335, 79299, 161535, 484605, 1453815],[[],[],[5],[11, 33]]⟩,
    ⟨8099,1,fiveSeed31,[45, 55, 81, 89, 99, 121, 135, 165, 243, 267, 297, 363, 405, 445, 495, 605, 801],[1, 3, 33, 363, 4005, 237897, 484605, 1453815, 4361445],[[],[],[5],[11, 33]]⟩,
    ⟨11630,1,fiveSeed31,[45, 55, 81, 89, 99, 121, 135, 165, 243, 267, 297, 363, 405, 445, 495, 605, 729, 801, 891],[1, 3, 9, 99, 1089, 12015, 713691, 1453815, 4361445, 13084335],[[],[],[],[]]⟩
  ]⟩,
  ⟨97, (exponentTree [0, 0, 4, 6, 2, 13, 19, 11, 0, 8, 10, 12, 14, 16, 18, 2, 29, 2, 15, 2, 57, 49, 21, 41, 33, 13, 25, 2, 11, 17, 9]), [
    ⟨216,1,fiveSeed30,[45],[5, 33, 495, 3201, 9603, 26675, 80025],[[],[],[5],[3, 45]]⟩,
    ⟨204,5,fiveSeed30,[45, 55, 75, 97, 99, 125],[25, 165, 2475, 16005, 48015, 133375, 400125],[[],[1, 9],[],[15, 225]]⟩,
    ⟨125,1,fiveSeed27,[],[1, 9, 135, 7857, 16005, 48015, 144045],[[1],[],[],[3, 45]]⟩,
    ⟨262,1,fiveSeed31,[45, 55],[1, 15, 99, 1485, 86427, 176055, 528165, 1584495],[[],[],[5],[3, 45]]⟩,
    ⟨943,1,fiveSeed31,[45, 55, 81, 97, 99, 121],[1, 3, 45, 297, 4455, 259281, 528165, 1584495, 4753485],[[],[],[5],[3, 45]]⟩,
    ⟨2277,1,fiveSeed31,[45, 55, 81, 97, 99, 121, 135, 165, 243, 291],[1, 3, 9, 135, 891, 13365, 777843, 1584495, 4753485, 14260455],[[1],[],[],[3, 45]]⟩,
    ⟨6901,1,fiveSeed31,[45, 55, 81, 97, 99, 121, 135, 165, 243, 291, 297, 363, 405, 485, 495, 605],[1, 3, 9, 135, 1485, 9801, 147015, 8556273, 17429445, 52288335, 156865005],[[],[],[5],[3, 45]]⟩,
    ⟨68649,1,fiveSeed31,[45, 55, 81, 97, 99, 121, 135, 165, 243, 291, 297, 363, 405, 485, 495, 605, 729, 873, 891, 1067, 1089, 1215, 1331, 1455, 1485, 1815, 2187, 2619, 2673, 3201, 3267, 3645, 3993],[1, 3, 9, 27, 405, 4455, 29403, 441045, 25668819, 52288335, 156865005, 470595015],[[],[],[],[]]⟩
  ]⟩,
  ⟨101, (exponentTree [0, 0, 4, 6, 2, 13, 19, 11, 8, 2, 11, 17, 9]), [
    ⟨198,1,fiveSeed30,[45],[5, 45, 505, 3333, 9999, 27775, 83325],[[],[],[5],[5, 45]]⟩,
    ⟨188,5,fiveSeed30,[45, 55, 75, 99, 101, 125],[25, 225, 2525, 16665, 49995, 138875, 416625],[[],[1, 9],[],[25, 225]]⟩,
    ⟨9999,1,fiveSeed31,[45, 55, 99, 101, 135, 165, 297, 303, 495, 505, 909, 1111, 1485],[5, 45, 2727, 5555, 16665, 49995],[[1],[],[5],[5, 45]]⟩
  ]⟩,
  ⟨103, (exponentTree [0, 0, 4, 6, 2, 13, 19, 11, 8, 2, 11, 17, 9]), [
    ⟨191,1,fiveSeed30,[45],[1, 5, 45, 515, 3399, 10197, 28325, 84975],[[],[],[5],[1, 5, 45]]⟩,
    ⟨181,5,fiveSeed30,[45, 55, 75, 99, 103, 125],[5, 25, 225, 2575, 16995, 50985, 141625, 424875],[[],[1, 9],[],[5, 25, 225]]⟩,
    ⟨3399,1,fiveSeed31,[45, 55, 99, 103, 135, 165, 297, 309, 495],[1, 5, 45, 2781, 5665, 16995, 50985],[[1],[],[5],[1, 5, 45]]⟩
  ]⟩,
  ⟨107, (exponentTree [0, 0, 4, 6, 8, 2, 15, 2, 21, 2, 27, 13, 19, 11, 10, 2, 11, 17, 9]), [
    ⟨178,1,fiveSeed30,[45],[3, 5, 45, 535, 3531, 10593, 29425, 88275],[[],[],[5],[3, 5, 45]]⟩,
    ⟨170,5,fiveSeed30,[45, 55, 75, 99, 107],[15, 25, 225, 2675, 17655, 52965, 147125, 441375],[[],[1, 9],[],[15, 25, 225]]⟩,
    ⟨52205,1,fiveSeed30,[45, 55, 75, 99, 107, 121, 125, 165, 225, 275, 321, 363, 375, 495, 535, 605, 825, 963, 1089, 1125, 1177, 1375, 1605, 1815, 2475, 2675, 3025, 3531, 4125],[9, 33, 225, 2675, 29425, 194205, 582615, 1618375, 4855125],[[],[],[],[]]⟩,
    ⟨1514,1,fiveSeed31,[45, 55, 99, 107, 135, 165, 297],[3, 5, 45, 2889, 5885, 17655, 52965],[[1],[],[5],[3, 5, 45]]⟩
  ]⟩,
  ⟨109, (exponentTree [0, 0, 4, 6, 8, 2, 21, 2, 27, 13, 19, 11, 10, 2, 11, 17, 9]), [
    ⟨173,1,fiveSeed30,[45],[9, 45, 545, 3597, 10791, 29975, 89925],[[],[],[5],[9, 45]]⟩,
    ⟨165,5,fiveSeed30,[45, 55, 75, 99, 109],[45, 225, 2725, 17985, 53955, 149875, 449625],[[],[1, 9],[],[45, 225]]⟩,
    ⟨9534,1,fiveSeed30,[45, 55, 75, 99, 109, 121, 125, 165, 225, 275, 327, 363, 375, 495, 545, 605, 825],[3, 11, 33, 225, 2725, 29975, 197835, 593505, 1648625, 4945875],[[],[],[],[9, 45]]⟩,
    ⟨1199,1,fiveSeed31,[45, 55, 99, 109, 135, 165],[9, 45, 2943, 5995, 17985, 53955],[[1],[],[5],[9, 45]]⟩
  ]⟩
]

set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
private theorem fiveGroup3_5_11_2_ok :
    fiveGroup3_5_11_2.all (checkFullFiveBucket [3, 5, 11]) = true := by decide +kernel

private def fiveGroup3_5_11_3 : List FullFiveBucket := [
  ⟨113, (exponentTree [0, 0, 4, 6, 8, 2, 21, 2, 27, 13, 19, 11, 10, 2, 11, 17, 9]), [
    ⟨164,1,fiveSeed30,[45],[1, 55, 565, 3729, 11187, 31075, 93225],[[],[],[5],[1, 55]]⟩,
    ⟨157,5,fiveSeed30,[45, 55, 75, 99, 113],[5, 275, 2825, 18645, 55935, 155375, 466125],[[],[1, 9],[],[5, 275]]⟩,
    ⟨2312,1,fiveSeed30,[45, 55, 75, 99, 113, 121, 125, 165, 225, 275],[1, 11, 15, 55, 3025, 31075, 205095, 615285, 1709125, 5127375],[[],[],[],[1, 55]]⟩,
    ⟨861,1,fiveSeed31,[45, 55, 99, 113, 135],[1, 55, 3051, 6215, 18645, 55935],[[1],[],[5],[1, 55]]⟩
  ]⟩,
  ⟨127, (exponentTree [0, 0, 4, 6, 8, 10, 2, 35, 2, 21, 27, 13, 19, 11, 12, 2, 11, 17, 9]), [
    ⟨141,1,fiveSeed30,[45],[3, 5, 55, 635, 4191, 12573, 34925, 104775],[[],[],[5],[3, 5, 55]]⟩,
    ⟨136,5,fiveSeed30,[45, 55, 75, 99],[15, 25, 275, 3175, 20955, 62865, 174625, 523875],[[],[1, 9],[],[15, 25, 275]]⟩,
    ⟨1504,1,fiveSeed30,[45, 55, 75, 99, 121, 125, 127, 165],[9, 33, 275, 3175, 34925, 230505, 691515, 1920875, 5762625],[[],[],[5],[3, 5, 55]]⟩,
    ⟨7400,1,fiveSeed30,[45, 55, 75, 99, 121, 125, 127, 165, 225, 275, 363, 375, 381, 495, 605, 625],[25, 165, 1397, 15875, 174625, 1152525, 3457575, 9604375, 28813125],[[],[],[],[3, 5, 55]]⟩,
    ⟨466,1,fiveSeed31,[45, 55, 99],[3, 5, 55, 3429, 6985, 20955, 62865],[[1],[],[5],[3, 5, 55]]⟩
  ]⟩,
  ⟨131, (exponentTree [0, 0, 4, 0, 6, 8, 2, 21, 27, 13, 19, 11, 10, 2, 11, 17, 9]), [
    ⟨136,1,fiveSeed30,[45],[1, 9, 55, 655, 4323, 12969, 36025, 108075],[[],[],[5],[1, 9, 55]]⟩,
    ⟨1102,1,fiveSeed30,[45, 55, 75, 99, 121, 125],[1, 3, 15, 33, 275, 3275, 36025, 237765, 713295, 1981375, 5944125],[[],[],[5],[1, 9, 55]]⟩,
    ⟨17423,5,fiveSeed30,[45, 55, 75, 99, 121, 125, 131, 165, 225, 275, 363, 375, 393, 495, 605, 625, 655, 825, 1089, 1125, 1179, 1375, 1441, 1815, 1875, 1965, 2475, 3025, 3275, 4125, 4323, 5445, 5625],[1, 3, 25, 165, 1441, 16375, 180125, 1188825, 3566475, 9906875, 29720625],[[],[1, 9],[],[5, 45, 275]]⟩,
    ⟨419,1,fiveSeed31,[45, 55, 99],[1, 9, 55, 3537, 7205, 21615, 64845],[[1],[],[5],[1, 9, 55]]⟩
  ]⟩,
  ⟨137, (exponentTree [0, 0, 0, 0, 4, 6, 8, 10, 2, 15, 29, 2, 35, 21, 27, 13, 19, 11, 12, 2, 11, 17, 9]), [
    ⟨804,1,fiveSeed30,[45, 55, 75, 99, 121],[1, 11, 55, 275, 3425, 37675, 248655, 745965, 2072125, 6216375],[[],[],[5],[1, 3, 9, 55]]⟩,
    ⟨2537,5,fiveSeed30,[45, 55, 75, 99, 121, 125, 137, 165, 225, 275, 363, 375, 411, 495, 605, 625, 685, 825, 1089],[5, 33, 165, 1507, 17125, 188375, 1243275, 3729825, 10360625, 31081875],[[],[1, 9],[],[1, 9, 55, 275]]⟩,
    ⟨32275,1,fiveSeed30,[45, 55, 75, 99, 121, 125, 137, 165, 225, 275, 363, 375, 411, 495, 605, 625, 685, 825, 1089, 1125, 1233, 1331, 1375, 1507, 1815, 1875],[15, 25, 165, 1507, 17125, 188375, 2072125, 13676025, 41028075, 113966875, 341900625],[[],[],[],[1, 3, 9, 55]]⟩,
    ⟨62652,1,fiveSeed30,[45, 55, 75, 99, 121, 125, 137, 165, 225, 275, 363, 375, 411, 495, 605, 625, 685, 825, 1089, 1125, 1233, 1331, 1375, 1507, 1815, 1875, 2055, 2475, 3025, 3425, 3993],[15, 25, 165, 1507, 17125, 188375, 2072125, 22793375, 150436275, 451308825, 1253635625, 3760906875],[[],[],[5],[]]⟩,
    ⟨367,1,fiveSeed31,[45, 55, 99],[1, 3, 9, 55, 3699, 7535, 22605, 67815],[[1],[],[5],[1, 3, 9, 55]]⟩
  ]⟩,
  ⟨139, (exponentTree [0, 0, 0, 0, 4, 6, 8, 2, 35, 21, 27, 13, 19, 11, 10, 2, 11, 17, 9]), [
    ⟨741,1,fiveSeed30,[45, 55, 75, 99, 121],[1, 5, 11, 55, 275, 3475, 38225, 252285, 756855, 2102375, 6307125],[[],[],[5],[3, 11, 55]]⟩,
    ⟨2000,5,fiveSeed30,[45, 55, 75, 99, 121, 125, 139, 165, 225, 275, 363, 375, 417, 495, 605, 625, 695, 825],[3, 5, 33, 165, 1529, 17375, 191125, 1261425, 3784275, 10511875, 31535625],[[],[1, 9],[],[15, 55, 275]]⟩,
    ⟨14604,1,fiveSeed30,[45, 55, 75, 99, 121, 125, 139, 165, 225, 275, 363, 375, 417, 495, 605, 625, 695, 825, 1089, 1125],[1, 9, 33, 165, 1529, 17375, 191125, 2102375, 13875675, 41627025, 115630625, 346891875],[[],[],[5],[3, 11, 55]]⟩,
    ⟨353,1,fiveSeed31,[45, 55, 99],[3, 11, 55, 3753, 7645, 22935, 68805],[[1],[],[5],[3, 11, 55]]⟩
  ]⟩,
  ⟨149, (exponentTree [0, 4, 6, 2, 11, 17, 9]), [
    ⟨4262,5,fiveSeed37,[55, 99, 149, 165, 447, 495, 745, 1341, 1639, 2235, 4917],[1, 5, 11, 55, 2235, 4917, 6705, 8195, 14751],[[],[1, 9],[1, 9, 15],[1, 5, 45, 55, 99, 165]]⟩,
    ⟨302,1,fiveSeed31,[45, 55],[1, 3, 15, 55, 4023, 8195, 24585, 73755],[[1],[],[5],[1, 3, 15, 55]]⟩
  ]⟩,
  ⟨151, (exponentTree [0, 4, 6, 2, 11, 17, 9]), [
    ⟨3085,5,fiveSeed37,[55, 99, 151, 165, 453, 495, 755, 1359, 1661, 2265, 4983],[3, 15, 55, 2265, 4983, 6795, 8305, 14949],[[],[1, 9],[1, 9, 15],[11, 45, 55, 99, 165]]⟩,
    ⟨294,1,fiveSeed31,[45, 55],[5, 15, 55, 4077, 8305, 24915, 74745],[[1],[],[5],[5, 15, 55]]⟩
  ]⟩,
  ⟨157, (exponentTree [0, 4, 6, 2, 11, 17, 9]), [
    ⟨1727,5,fiveSeed37,[55, 99, 157, 165, 471, 495, 785, 1413, 1727],[1, 5, 15, 55, 2355, 5181, 7065, 8635, 15543],[[],[1, 9],[1, 9, 15],[11, 15, 45, 55, 99, 165]]⟩,
    ⟨273,1,fiveSeed31,[45, 55],[3, 5, 15, 55, 4239, 8635, 25905, 77715],[[1],[],[5],[3, 5, 15, 55]]⟩
  ]⟩
]

set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
private theorem fiveGroup3_5_11_3_ok :
    fiveGroup3_5_11_3.all (checkFullFiveBucket [3, 5, 11]) = true := by decide +kernel

private def fiveGroup3_5_11_4 : List FullFiveBucket := [
  ⟨163, (exponentTree [0, 4, 6, 2, 11, 17, 9]), [
    ⟨1227,5,fiveSeed37,[55, 99, 163, 165, 489, 495, 815, 1467],[9, 15, 55, 2445, 5379, 7335, 8965, 16137],[[],[1, 9],[1, 9, 15],[3, 5, 33, 45, 55, 99, 165]]⟩,
    ⟨257,1,fiveSeed31,[45, 55],[11, 15, 55, 4401, 8965, 26895, 80685],[[1],[],[5],[11, 15, 55]]⟩
  ]⟩,
  ⟨167, (exponentTree [0, 4, 6, 2, 11, 17, 9]), [
    ⟨1039,5,fiveSeed37,[55, 99, 165, 167, 495, 501, 835, 1503],[11, 15, 55, 2505, 5511, 7515, 9185, 16533],[[],[1, 9],[1, 9, 15],[3, 15, 33, 45, 55, 99, 165]]⟩,
    ⟨247,1,fiveSeed31,[45, 55],[1, 27, 55, 4509, 9185, 27555, 82665],[[1],[],[5],[1, 27, 55]]⟩
  ]⟩,
  ⟨173, (exponentTree [0, 4, 6, 2, 11, 17, 9]), [
    ⟨854,5,fiveSeed37,[55, 99, 165, 173, 495, 519, 865],[3, 11, 15, 55, 2595, 5709, 7785, 9515, 17127],[[],[1, 9],[1, 9, 15],[1, 3, 5, 9, 15, 33, 45, 55, 99, 165]]⟩,
    ⟨235,1,fiveSeed31,[45, 55],[1, 3, 27, 55, 4671, 9515, 28545, 85635],[[1],[],[5],[1, 3, 27, 55]]⟩
  ]⟩,
  ⟨179, (exponentTree [0, 0, 4, 11, 6, 2, 11, 17, 9]), [
    ⟨732,5,fiveSeed30,[45, 55, 75, 99, 165, 179, 225, 275, 495, 537],[1, 11, 75, 895, 5907, 17721, 49225, 147675],[[],[1, 9],[25],[5, 165, 275]]⟩,
    ⟨225,1,fiveSeed31,[45, 55],[1, 33, 55, 4833, 9845, 29535, 88605],[[1],[],[5],[1, 33, 55]]⟩
  ]⟩,
  ⟨181, (exponentTree [0, 0, 4, 11, 6, 2, 11, 17, 9]), [
    ⟨700,5,fiveSeed30,[45, 55, 75, 99, 165, 181, 225, 275, 495, 543],[1, 3, 9, 75, 905, 5973, 17919, 49775, 149325],[[],[1, 9],[25],[1, 9, 165, 275]]⟩,
    ⟨222,1,fiveSeed31,[45],[3, 5, 27, 55, 4887, 9955, 29865, 89595],[[1],[],[5],[3, 5, 27, 55]]⟩
  ]⟩,
  ⟨191, (exponentTree [0, 0, 4, 11, 6, 2, 11, 17, 9]), [
    ⟨582,5,fiveSeed30,[45, 55, 75, 99, 165, 191, 225, 275, 495],[3, 15, 75, 955, 6303, 18909, 52525, 157575],[[],[1, 9],[25],[1, 9, 25, 165, 275]]⟩,
    ⟨208,1,fiveSeed31,[45],[1, 3, 9, 27, 55, 5157, 10505, 31515, 94545],[[1],[],[5],[1, 3, 9, 27, 55]]⟩
  ]⟩,
  ⟨193, (exponentTree [0, 0, 4, 11, 6, 2, 11, 17, 9]), [
    ⟨564,5,fiveSeed30,[45, 55, 75, 99, 165, 193, 225, 275, 495],[1, 3, 15, 75, 965, 6369, 19107, 53075, 159225],[[],[1, 9],[25],[15, 25, 165, 275]]⟩,
    ⟨206,1,fiveSeed31,[45],[3, 5, 33, 55, 5211, 10615, 31845, 95535],[[1],[],[5],[3, 5, 33, 55]]⟩
  ]⟩,
  ⟨197, (exponentTree [0, 0, 4, 11, 6, 2, 11, 17, 9]), [
    ⟨532,5,fiveSeed30,[45, 55, 75, 99, 165, 197, 225, 275, 495],[1, 5, 15, 75, 985, 6501, 19503, 54175, 162525],[[],[1, 9],[25],[5, 45, 165, 275]]⟩,
    ⟨202,1,fiveSeed31,[45],[1, 9, 33, 55, 5319, 10835, 32505, 97515],[[1],[],[5],[1, 9, 33, 55]]⟩
  ]⟩
]

set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
private theorem fiveGroup3_5_11_4_ok :
    fiveGroup3_5_11_4.all (checkFullFiveBucket [3, 5, 11]) = true := by decide +kernel

private def fiveGroup3_5_11_5 : List FullFiveBucket := [
  ⟨199, (exponentTree [0, 4, 0, 2, 11, 17, 9]), [
    ⟨518,5,fiveSeed37,[55, 99, 165, 199, 495, 597],[9, 33, 55, 2985, 6567, 8955, 10945, 19701],[[],[1, 9],[1, 9, 15],[495]]⟩
  ]⟩,
  ⟨211, (exponentTree [0, 4, 0, 2, 11, 17, 9]), [
    ⟨451,5,fiveSeed37,[55, 99, 165, 211, 495, 633],[1, 3, 99, 211, 2321, 3165, 11605, 34815],[[],[1, 9],[1, 9, 15],[1, 3, 11, 15, 495]]⟩
  ]⟩,
  ⟨223, (exponentTree [0, 4, 0, 2, 11, 17, 9]), [
    ⟨404,5,fiveSeed37,[55, 99, 165, 223, 495],[1, 9, 99, 223, 2453, 3345, 12265, 36795],[[],[1, 9],[1, 9, 15],[5, 55, 495]]⟩
  ]⟩,
  ⟨227, (exponentTree [0, 4, 0, 2, 11, 17, 9]), [
    ⟨392,5,fiveSeed37,[55, 99, 165, 227, 495],[1, 11, 99, 227, 2497, 3405, 12485, 37455],[[],[1, 9],[1, 9, 15],[15, 55, 495]]⟩
  ]⟩,
  ⟨229, (exponentTree [0, 4, 0, 2, 11, 17, 9]), [
    ⟨386,5,fiveSeed37,[55, 99, 165, 229, 495],[1, 3, 9, 99, 229, 2519, 3435, 12595, 37785],[[],[1, 9],[1, 9, 15],[5, 15, 55, 495]]⟩
  ]⟩,
  ⟨233, (exponentTree [0, 4, 0, 2, 11, 17, 9]), [
    ⟨375,5,fiveSeed37,[55, 99, 165, 233, 495],[15, 99, 233, 2563, 3495, 12815, 38445],[[],[1, 9],[1, 9, 15],[1, 3, 11, 15, 55, 495]]⟩
  ]⟩,
  ⟨239, (exponentTree [0, 4, 0, 2, 11, 17, 9]), [
    ⟨360,5,fiveSeed37,[55, 99, 165, 239, 495],[3, 15, 99, 239, 2629, 3585, 13145, 39435],[[],[1, 9],[1, 9, 15],[1, 99, 495]]⟩
  ]⟩,
  ⟨241, (exponentTree [0, 4, 0, 2, 11, 17, 9]), [
    ⟨356,5,fiveSeed37,[55, 99, 165, 241, 495],[1, 3, 15, 99, 241, 2651, 3615, 13255, 39765],[[],[1, 9],[1, 9, 15],[1, 5, 99, 495]]⟩
  ]⟩
]

set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
private theorem fiveGroup3_5_11_5_ok :
    fiveGroup3_5_11_5.all (checkFullFiveBucket [3, 5, 11]) = true := by decide +kernel

private def fiveGroup3_5_11_6 : List FullFiveBucket := [
  ⟨251, (exponentTree [0, 4, 0, 2, 11, 17, 9]), [
    ⟨336,5,fiveSeed37,[55, 99, 165, 251, 495],[9, 15, 99, 251, 2761, 3765, 13805, 41415],[[],[1, 9],[1, 9, 15],[5, 11, 15, 99, 495]]⟩
  ]⟩,
  ⟨257, (exponentTree [0, 4, 0, 2, 11, 17, 9]), [
    ⟨326,5,fiveSeed37,[55, 99, 165, 257, 495],[1, 11, 15, 99, 257, 2827, 3855, 14135, 42405],[[],[1, 9],[1, 9, 15],[1, 45, 99, 495]]⟩
  ]⟩,
  ⟨263, (exponentTree [0, 4, 0, 2, 11, 17, 9]), [
    ⟨317,5,fiveSeed37,[55, 99, 165, 263, 495],[1, 3, 11, 15, 99, 263, 2893, 3945, 14465, 43395],[[],[1, 9],[1, 9, 15],[1, 5, 55, 99, 495]]⟩
  ]⟩,
  ⟨269, (exponentTree [0, 4, 0, 2, 11, 17, 9]), [
    ⟨308,5,fiveSeed37,[55, 99, 165, 269, 495],[33, 99, 269, 2959, 4035, 14795, 44385],[[],[1, 9],[1, 9, 15],[1, 9, 165, 495]]⟩
  ]⟩,
  ⟨271, (exponentTree [0, 4, 0, 2, 11, 17, 9]), [
    ⟨306,5,fiveSeed37,[55, 99, 165, 271, 495],[1, 33, 99, 271, 2981, 4065, 14905, 44715],[[],[1, 9],[1, 9, 15],[15, 165, 495]]⟩
  ]⟩,
  ⟨277, (exponentTree [0, 4, 0, 2, 11, 17, 9]), [
    ⟨298,5,fiveSeed37,[55, 99, 165, 277, 495],[1, 3, 33, 99, 277, 3047, 4155, 15235, 45705],[[],[1, 9],[1, 9, 15],[1, 3, 11, 15, 165, 495]]⟩
  ]⟩,
  ⟨281, (exponentTree [0, 4, 0, 2, 11, 17, 9]), [
    ⟨294,5,fiveSeed37,[55, 99, 165, 281, 495],[1, 5, 33, 99, 281, 3091, 4215, 15455, 46365],[[],[1, 9],[1, 9, 15],[5, 9, 11, 15, 165, 495]]⟩
  ]⟩,
  ⟨283, (exponentTree [0, 4, 0, 2, 11, 17, 9]), [
    ⟨292,5,fiveSeed37,[55, 99, 165, 283, 495],[5, 9, 11, 15, 99, 283, 3113, 4245, 15565, 46695],[[],[1, 9],[1, 9, 15],[45, 165, 495]]⟩
  ]⟩
]

set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
private theorem fiveGroup3_5_11_6_ok :
    fiveGroup3_5_11_6.all (checkFullFiveBucket [3, 5, 11]) = true := by decide +kernel

private def fiveGroup3_5_11 : List FullFiveBucket := fiveGroup3_5_11_0 ++ fiveGroup3_5_11_1 ++ fiveGroup3_5_11_2 ++ fiveGroup3_5_11_3 ++ fiveGroup3_5_11_4 ++ fiveGroup3_5_11_5 ++ fiveGroup3_5_11_6
private theorem fiveGroup3_5_11_ok : fiveGroup3_5_11.all (checkFullFiveBucket [3, 5, 11]) = true := by
  simp [fiveGroup3_5_11, List.all_append, fiveGroup3_5_11_0_ok, fiveGroup3_5_11_1_ok, fiveGroup3_5_11_2_ok, fiveGroup3_5_11_3_ok, fiveGroup3_5_11_4_ok, fiveGroup3_5_11_5_ok, fiveGroup3_5_11_6_ok]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
private theorem fiveGroup3_5_11_covers : CoversFourthPrimes 11 286 fiveGroup3_5_11 := by
  unfold CoversFourthPrimes
  decide +kernel

set_option maxRecDepth 6000 in
private theorem fiveGroup3_5_13_bound :
    checkFourthTree [3, 5, 13] 772 ((exponentTree [0, 0, 0, 0, 0, 2, 13, 19, 0, 2, 33, 2, 13, 2, 19, 25, 11, 17, 9])) = true := by decide +kernel

private def fiveGroup3_5_13_0 : List FullFiveBucket := [
  ⟨17, (exponentTree [4, 6, 2, 11, 2, 17, 9]), [
    ⟨24,9,fiveSeed38,[65],[1, 3, 17, 51, 221, 255, 1105],[[],[1, 17],[3, 51],[5, 13, 15, 39]]⟩,
    ⟨411,3,fiveSeed39,[17, 39, 45, 51, 65, 85, 117, 153, 195],[1, 9, 65, 221, 255, 1105, 3315],[[],[],[1, 17],[9, 15]]⟩
  ]⟩,
  ⟨19, (exponentTree [4, 6, 2, 11, 2, 17, 9]), [
    ⟨21,7,fiveSeed40,[],[1, 3, 13, 65, 247, 285, 1235],[[],[1, 13],[3, 5, 15, 19],[1, 3, 5, 15, 39]]⟩,
    ⟨111,3,fiveSeed41,[19, 39, 45, 57],[3, 9, 19, 585, 1235, 3705],[[],[],[3, 15],[3, 9, 15]]⟩
  ]⟩,
  ⟨23, (exponentTree [0, 4, 2, 11, 6, 2, 15, 2, 13, 2, 25, 2, 11, 17, 9]), [
    ⟨54,3,fiveSeed42,[23, 39],[5, 39, 117, 585, 1495, 4485],[[],[],[3, 15],[5, 13, 15]]⟩,
    ⟨896,1,fiveSeed42,[23, 27, 39, 45, 65, 69, 115, 117],[1, 135, 351, 1755, 4485, 13455],[[],[],[],[]]⟩
  ]⟩,
  ⟨29, (exponentTree [0, 4, 6, 2, 13, 2, 19, 11, 8, 10, 2, 33, 2, 13, 25, 2, 11, 17, 9]), [
    ⟨36,1,fiveSeed43,[],[9, 87, 261, 585, 1885, 5655],[[],[],[1, 5],[1, 13]]⟩,
    ⟨899,1,fiveSeed44,[29, 39, 45, 65, 75, 87, 117],[1, 13, 435, 3393, 5655, 6525, 9425, 16965],[[],[],[],[1, 13]]⟩,
    ⟨377,1,fiveSeed45,[29, 39, 45, 65],[1, 13, 145, 783, 1885, 5655, 16965],[[],[],[1, 5],[1, 13]]⟩,
    ⟨3509,1,fiveSeed45,[29, 39, 45, 65, 81, 87, 117, 135, 145, 195, 261, 351, 377],[1, 3, 39, 435, 2349, 5655, 16965, 50895],[[],[],[],[1, 13]]⟩
  ]⟩,
  ⟨31, (exponentTree [0, 4, 6, 2, 13, 2, 19, 11, 8, 10, 12, 2, 15, 2, 41, 33, 2, 13, 25, 2, 11, 17, 9]), [
    ⟨33,1,fiveSeed46,[],[1, 3, 15, 403, 585, 2015, 6045],[[],[],[1, 5],[15]]⟩,
    ⟨293,1,fiveSeed47,[31, 39, 45],[15, 465, 3627, 6045, 6975, 10075, 18135],[[],[],[],[15]]⟩,
    ⟨202,1,fiveSeed48,[31, 39],[15, 155, 837, 2015, 6045, 18135],[[],[],[1, 5],[15]]⟩,
    ⟨387,1,fiveSeed48,[31, 39, 45, 65],[1, 45, 465, 2511, 6045, 18135, 54405],[[],[],[],[15]]⟩,
    ⟨1141,1,fiveSeed48,[31, 39, 45, 65, 81, 93, 117, 135],[1, 3, 135, 1395, 7533, 18135, 54405, 163215],[[],[],[],[]]⟩
  ]⟩,
  ⟨37, (exponentTree [0, 0, 4, 6, 2, 13, 19, 11, 8, 10, 12, 14, 2, 15, 2, 41, 33, 13, 25, 2, 11, 17, 9]), [
    ⟨349,1,fiveSeed49,[37, 39, 45, 65],[3, 15, 1665, 4329, 12025, 36075],[[],[],[1, 5],[3, 15]]⟩,
    ⟨1295,5,fiveSeed49,[37, 39, 45, 65, 75, 111, 117, 125, 185, 195, 225, 325, 333, 375, 481, 555],[15, 75, 8325, 21645, 60125, 180375],[[],[1, 9],[],[15, 75]]⟩,
    ⟨97,1,fiveSeed50,[37],[1, 9, 45, 481, 2405, 4329, 4995, 7215, 12987],[[],[],[1, 5],[3, 15]]⟩,
    ⟨259,1,fiveSeed50,[37, 39, 45],[1, 9, 15, 585, 2997, 7215, 21645, 64935],[[1],[],[],[3, 15]]⟩,
    ⟨490,1,fiveSeed50,[37, 39, 45, 65, 81],[1, 135, 195, 7605, 38961, 93795, 281385, 844155],[[],[],[1, 5],[3, 15]]⟩,
    ⟨44954,1,fiveSeed50,[37, 39, 45, 65, 81, 111, 117, 135, 169, 185, 195, 243, 333, 351, 405, 481, 507, 555, 585, 845, 999, 1053, 1215, 1443, 1521, 1665, 1755, 2405, 2535, 2997],[1, 13, 135, 845, 22815, 116883, 281385, 844155, 2532465],[[],[],[1, 5],[]]⟩
  ]⟩,
  ⟨41, (exponentTree [0, 0, 4, 6, 8, 2, 21, 2, 15, 2, 27, 13, 19, 11, 10, 2, 11, 17, 9]), [
    ⟨179,1,fiveSeed51,[39, 41],[5, 15, 1845, 4797, 13325, 39975],[[],[],[1, 5],[5, 15]]⟩,
    ⟨287,5,fiveSeed51,[39, 41, 45, 65, 75, 117, 123, 125, 195],[25, 75, 9225, 23985, 66625, 199875],[[],[1, 9],[],[25, 75]]⟩,
    ⟨5124,1,fiveSeed51,[39, 41, 45, 65, 75, 117, 123, 125, 169, 195, 205, 225, 325, 369, 375, 507],[3, 9, 195, 1125, 119925, 311805, 866125, 2598375],[[],[],[],[]]⟩,
    ⟨1599,1,fiveSeed52,[39, 41, 45, 65, 117, 123, 135, 195],[9, 585, 2665, 4797, 5535, 7995, 14391],[[1],[],[1, 5],[5, 15]]⟩
  ]⟩,
  ⟨43, (exponentTree [0, 0, 4, 6, 8, 10, 2, 35, 2, 21, 2, 15, 27, 13, 19, 11, 12, 2, 11, 17, 9]), [
    ⟨148,1,fiveSeed51,[39],[1, 5, 15, 1935, 5031, 13975, 41925],[[],[],[1, 5],[1, 5, 15]]⟩,
    ⟨215,5,fiveSeed51,[39, 43, 45, 65, 75, 117, 125],[5, 25, 75, 9675, 25155, 69875, 209625],[[],[1, 9],[],[5, 25, 75]]⟩,
    ⟨3258,1,fiveSeed51,[39, 43, 45, 65, 75, 117, 125, 129, 169, 195, 215, 225, 325],[1, 3, 43, 225, 1125, 125775, 327015, 908375, 2725125],[[],[],[1, 5],[1, 5, 15]]⟩,
    ⟨45570,1,fiveSeed51,[39, 43, 45, 65, 75, 117, 125, 129, 169, 195, 215, 225, 325, 375, 387, 507, 559, 585, 625, 645, 845, 975, 1075, 1125, 1521, 1625, 1677, 1875, 1935, 2535, 2795],[3, 9, 225, 1125, 5625, 628875, 1635075, 4541875, 13625625],[[],[],[],[]]⟩,
    ⟨559,1,fiveSeed52,[39, 43, 45, 65, 117],[1, 9, 13, 15, 585, 2795, 5031, 5805, 8385, 15093],[[1],[],[1, 5],[1, 5, 15]]⟩
  ]⟩
]

set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
private theorem fiveGroup3_5_13_0_ok :
    fiveGroup3_5_13_0.all (checkFullFiveBucket [3, 5, 13]) = true := by decide +kernel

private def fiveGroup3_5_13_1 : List FullFiveBucket := [
  ⟨47, (exponentTree [0, 4, 6, 2, 11, 17, 9]), [
    ⟨1370,5,fiveSeed53,[47, 65, 117, 141, 195, 235, 423, 585, 611, 705, 1833],[1, 13, 195, 611, 705, 3055, 9165],[[],[1, 9],[1, 5, 9, 15],[5, 45, 65]]⟩,
    ⟨262,1,fiveSeed52,[39, 45],[5, 65, 611, 3055, 5499, 6345, 9165, 16497],[[1],[],[1, 5],[3, 5, 15]]⟩
  ]⟩,
  ⟨53, (exponentTree [0, 4, 6, 2, 11, 17, 9]), [
    ⟨314,5,fiveSeed54,[53, 65, 117, 159, 195, 265],[1, 3, 9, 13, 15, 195, 689, 795, 3445, 10335],[[],[1, 9],[1, 5, 9, 15],[13, 117]]⟩,
    ⟨159,1,fiveSeed52,[39],[1, 13, 65, 689, 3445, 6201, 7155, 10335, 18603],[[1],[],[1, 5],[1, 3, 9, 13]]⟩
  ]⟩,
  ⟨59, (exponentTree [0, 4, 6, 2, 11, 17, 9]), [
    ⟨194,5,fiveSeed55,[59, 65, 117, 177],[3, 65, 195, 767, 885, 3835, 11505],[[],[1, 9],[1, 5, 9, 15],[13, 15, 117]]⟩,
    ⟨122,1,fiveSeed52,[39],[27, 135, 1755, 3835, 11505, 34515],[[1],[],[1, 5],[1, 13, 15]]⟩
  ]⟩,
  ⟨61, (exponentTree [0, 4, 6, 2, 11, 17, 9]), [
    ⟨175,5,fiveSeed56,[65, 117, 183],[3, 9, 65, 195, 793, 915, 3965, 11895],[[],[1, 9],[1, 5, 9, 15],[5, 13, 15, 117]]⟩,
    ⟨114,1,fiveSeed52,[39],[5, 27, 195, 1755, 3965, 11895, 35685],[[1],[],[1, 5],[3, 27]]⟩
  ]⟩,
  ⟨67, (exponentTree [0, 4, 6, 2, 11, 17, 9]), [
    ⟨139,5,fiveSeed57,[67, 117, 195],[3, 13, 15, 67, 201, 871, 1005, 4355, 13065],[[],[1, 9],[1, 5, 9, 15],[3, 45, 117]]⟩,
    ⟨97,1,fiveSeed58,[],[1, 3, 13, 351, 1809, 4355, 13065, 39195],[[1],[],[1, 5],[1, 5, 27]]⟩
  ]⟩,
  ⟨71, (exponentTree [0, 4, 6, 2, 11, 17, 9]), [
    ⟨124,5,fiveSeed59,[71, 117, 195],[5, 13, 15, 71, 213, 923, 1065, 4615, 13845],[[],[1, 9],[1, 5, 9, 15],[13, 45, 117]]⟩,
    ⟨90,1,fiveSeed60,[],[3, 5, 27, 355, 1917, 4615, 13845, 41535],[[1],[],[1, 5],[3, 5, 27]]⟩
  ]⟩,
  ⟨73, (exponentTree [0, 4, 6, 2, 11, 17, 9]), [
    ⟨118,5,fiveSeed61,[73, 117],[1, 5, 13, 15, 73, 219, 949, 1095, 4745, 14235],[[],[1, 9],[1, 5, 9, 15],[3, 15, 45, 117]]⟩,
    ⟨87,1,fiveSeed62,[],[9, 27, 365, 1971, 4745, 14235, 42705],[[1],[],[1, 5],[9, 27]]⟩
  ]⟩,
  ⟨79, (exponentTree [0, 4, 0, 2, 11, 17, 9]), [
    ⟨105,5,fiveSeed63,[79, 117],[9, 13, 15, 79, 237, 1027, 1185, 5135, 15405],[[],[1, 9],[1, 5, 9, 15],[195]]⟩
  ]⟩
]

set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
private theorem fiveGroup3_5_13_1_ok :
    fiveGroup3_5_13_1.all (checkFullFiveBucket [3, 5, 13]) = true := by decide +kernel

private def fiveGroup3_5_13_2 : List FullFiveBucket := [
  ⟨83, (exponentTree [0, 4, 0, 2, 11, 17, 9]), [
    ⟨99,5,fiveSeed64,[83, 117],[5, 117, 249, 1079, 1245, 5395, 16185],[[],[1, 9],[1, 5, 9, 15],[1, 9, 195]]⟩
  ]⟩,
  ⟨89, (exponentTree [0, 4, 0, 2, 11, 17, 9]), [
    ⟨91,5,fiveSeed65,[89, 117],[1, 13, 117, 267, 1157, 1335, 5785, 17355],[[],[1, 9],[1, 5, 9, 15],[1, 9, 15, 195]]⟩
  ]⟩,
  ⟨97, (exponentTree [0, 0, 0, 4, 2, 13, 2, 19, 2, 25, 11, 17, 9]), [
    ⟨1914,1,fiveSeed66,[27, 39, 45, 65, 75, 97, 117, 135, 195, 225],[1, 9, 135, 13095, 34047, 94575, 283725],[[],[],[],[3, 45]]⟩
  ]⟩,
  ⟨101, (exponentTree [0, 0, 0, 4, 2, 13, 2, 19, 2, 25, 11, 17, 9]), [
    ⟨1070,1,fiveSeed66,[27, 39, 45, 65, 75, 101, 117, 135],[1, 15, 135, 13635, 35451, 98475, 295425],[[],[],[],[5, 45]]⟩
  ]⟩,
  ⟨103, (exponentTree [0, 0, 0, 4, 2, 13, 2, 19, 2, 25, 11, 17, 9]), [
    ⟨886,1,fiveSeed66,[27, 39, 45, 65, 75, 103, 117],[1, 3, 15, 135, 13905, 36153, 100425, 301275],[[],[],[],[1, 5, 45]]⟩
  ]⟩,
  ⟨107, (exponentTree [0, 0, 0, 4, 2, 13, 2, 19, 2, 25, 11, 17, 9]), [
    ⟨669,1,fiveSeed66,[27, 39, 45, 65, 75, 107],[25, 135, 14445, 37557, 104325, 312975],[[],[],[],[3, 5, 45]]⟩
  ]⟩,
  ⟨109, (exponentTree [0, 0, 0, 4, 2, 13, 2, 19, 2, 25, 11, 17, 9]), [
    ⟨599,1,fiveSeed66,[27, 39, 45, 65, 75, 109],[1, 27, 135, 14715, 38259, 106275, 318825],[[],[],[],[9, 45]]⟩
  ]⟩,
  ⟨113, (exponentTree [0, 0, 0, 4, 2, 13, 2, 19, 2, 25, 11, 17, 9]), [
    ⟨501,1,fiveSeed66,[27, 39, 45, 65, 75],[9, 25, 135, 15255, 39663, 110175, 330525],[[],[],[],[1, 3, 13, 39]]⟩
  ]⟩
]

set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
private theorem fiveGroup3_5_13_2_ok :
    fiveGroup3_5_13_2.all (checkFullFiveBucket [3, 5, 13]) = true := by decide +kernel

private def fiveGroup3_5_13_3 : List FullFiveBucket := [
  ⟨127, (exponentTree [0, 0, 0, 4, 2, 13, 2, 19, 2, 25, 11, 17, 9]), [
    ⟨336,1,fiveSeed66,[27, 39, 45, 65],[1, 9, 45, 135, 17145, 44577, 123825, 371475],[[],[],[],[3, 15, 45]]⟩
  ]⟩,
  ⟨131, (exponentTree [0, 0, 0, 4, 2, 13, 2, 19, 2, 25, 11, 17, 9]), [
    ⟨310,1,fiveSeed66,[27, 39, 45, 65],[1, 195, 17685, 45981, 127725, 383175],[[],[],[],[65]]⟩
  ]⟩,
  ⟨137, (exponentTree [0, 0, 0, 4, 2, 13, 2, 19, 2, 25, 11, 17, 9]), [
    ⟨281,1,fiveSeed66,[27, 39, 45],[1, 9, 195, 18495, 48087, 133575, 400725],[[],[],[],[3, 65]]⟩
  ]⟩,
  ⟨139, (exponentTree [0, 0, 0, 4, 2, 13, 2, 19, 2, 25, 11, 17, 9]), [
    ⟨273,1,fiveSeed66,[27, 39, 45],[13, 195, 18765, 48789, 135525, 406575],[[],[],[],[1, 3, 65]]⟩
  ]⟩,
  ⟨149, (exponentTree [0, 0, 0, 4, 2, 13, 2, 19, 2, 25, 11, 17, 9]), [
    ⟨241,1,fiveSeed66,[27, 39, 45],[1, 27, 195, 20115, 52299, 145275, 435825],[[],[],[],[9, 65]]⟩
  ]⟩,
  ⟨151, (exponentTree [0, 0, 0, 4, 2, 13, 2, 19, 2, 25, 11, 17, 9]), [
    ⟨236,1,fiveSeed66,[27, 39, 45],[1, 225, 20385, 53001, 147225, 441675],[[],[],[],[75]]⟩
  ]⟩,
  ⟨157, (exponentTree [0, 0, 0, 4, 2, 13, 2, 19, 2, 25, 11, 17, 9]), [
    ⟨222,1,fiveSeed66,[27, 39, 45],[1, 9, 225, 21195, 55107, 153075, 459225],[[],[],[],[3, 75]]⟩
  ]⟩,
  ⟨163, (exponentTree [0, 0, 0, 4, 2, 13, 2, 19, 2, 25, 11, 17, 9]), [
    ⟨211,1,fiveSeed66,[27, 39, 45],[1, 3, 15, 225, 22005, 57213, 158925, 476775],[[],[],[],[1, 5, 75]]⟩
  ]⟩
]

set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
private theorem fiveGroup3_5_13_3_ok :
    fiveGroup3_5_13_3.all (checkFullFiveBucket [3, 5, 13]) = true := by decide +kernel

private def fiveGroup3_5_13_4 : List FullFiveBucket := [
  ⟨167, (exponentTree [0, 0, 0, 4, 2, 13, 2, 19, 2, 25, 11, 17, 9]), [
    ⟨205,1,fiveSeed66,[27, 39],[25, 225, 22545, 58617, 162825, 488475],[[],[],[],[3, 5, 75]]⟩
  ]⟩,
  ⟨173, (exponentTree [0, 0, 0, 4, 2, 13, 2, 19, 2, 25, 11, 17, 9]), [
    ⟨197,1,fiveSeed66,[27, 39],[9, 25, 225, 23355, 60723, 168675, 506025],[[],[],[],[1, 5, 15, 65]]⟩
  ]⟩,
  ⟨179, (exponentTree [0, 0, 0, 4, 2, 13, 2, 19, 2, 25, 11, 17, 9]), [
    ⟨189,1,fiveSeed66,[27, 39],[1, 3, 39, 225, 24165, 62829, 174525, 523575],[[],[],[],[1, 13, 75]]⟩
  ]⟩,
  ⟨181, (exponentTree [0, 0, 0, 4, 2, 13, 2, 19, 2, 25, 11, 17, 9]), [
    ⟨187,1,fiveSeed66,[27, 39],[1, 45, 225, 24435, 63531, 176475, 529425],[[],[],[],[15, 75]]⟩
  ]⟩,
  ⟨191, (exponentTree [0, 0, 0, 0, 4, 2, 21, 13, 2, 19, 2, 25, 11, 17, 9]), [
    ⟨6393,1,fiveSeed66,[27, 39, 45, 65, 75, 117, 135, 169, 191, 195, 225, 325, 351, 507, 573, 585],[1, 3, 45, 75, 675, 2925, 335205, 871533, 2420925, 7262775],[[],[],[],[5, 15, 75]]⟩
  ]⟩,
  ⟨193, (exponentTree [0, 0, 0, 0, 4, 2, 21, 13, 2, 19, 2, 25, 11, 17, 9]), [
    ⟨4740,1,fiveSeed66,[27, 39, 45, 65, 75, 117, 135, 169, 193, 195, 225, 325, 351, 507],[1, 27, 135, 675, 2925, 338715, 880659, 2446275, 7338825],[[],[],[],[1, 5, 15, 75]]⟩
  ]⟩,
  ⟨197, (exponentTree [0, 0, 0, 0, 4, 2, 21, 13, 2, 19, 2, 25, 11, 17, 9]), [
    ⟨3158,1,fiveSeed66,[27, 39, 45, 65, 75, 117, 135, 169, 195, 197, 225, 325],[1, 13, 27, 845, 2955, 345735, 898911, 2496975, 7490925],[[],[],[],[3, 5, 15, 75]]⟩
  ]⟩,
  ⟨199, (exponentTree [0, 0, 0, 0, 4, 2, 21, 13, 2, 19, 2, 25, 11, 17, 9]), [
    ⟨2718,1,fiveSeed66,[27, 39, 45, 65, 75, 117, 135, 169, 195, 199, 225, 325],[5, 45, 845, 2985, 349245, 908037, 2522325, 7566975],[[],[],[],[9, 15, 75]]⟩
  ]⟩
]

set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
private theorem fiveGroup3_5_13_4_ok :
    fiveGroup3_5_13_4.all (checkFullFiveBucket [3, 5, 13]) = true := by decide +kernel

private def fiveGroup3_5_13_5 : List FullFiveBucket := [
  ⟨211, (exponentTree [0, 0, 0, 4, 2, 19, 2, 25, 11, 17, 9]), [
    ⟨5002,1,fiveSeed66,[27, 39, 45, 65, 75, 117, 135, 195, 211, 225, 325, 351, 585, 633],[1, 15, 75, 225, 28485, 74061, 205725, 617175],[[],[],[1, 5],[3, 27, 75]]⟩
  ]⟩,
  ⟨223, (exponentTree [0, 0, 0, 4, 2, 19, 2, 25, 11, 17, 9]), [
    ⟨2192,1,fiveSeed66,[27, 39, 45, 65, 75, 117, 135, 195, 223, 225],[9, 325, 30105, 78273, 217425, 652275],[[],[],[1, 5],[9, 27, 75]]⟩
  ]⟩,
  ⟨227, (exponentTree [0, 0, 0, 4, 6, 2, 27, 2, 13, 19, 2, 25, 11, 17, 9]), [
    ⟨1867,1,fiveSeed66,[27, 39, 45, 65, 75, 117, 135, 195, 225],[15, 325, 30645, 79677, 221325, 663975],[[],[],[1, 5],[13, 25, 75]]⟩,
    ⟨25424,1,fiveSeed66,[27, 39, 45, 65, 75, 117, 125, 135, 195, 225, 227, 325, 351, 375, 585, 675, 681, 975, 1125, 1135, 1625, 1755, 2043],[3, 9, 65, 1625, 153225, 398385, 1106625, 3319875],[[],[],[],[13, 25, 75]]⟩
  ]⟩,
  ⟨229, (exponentTree [0, 0, 0, 4, 6, 2, 27, 2, 13, 19, 2, 25, 11, 17, 9]), [
    ⟨1742,1,fiveSeed66,[27, 39, 45, 65, 75, 117, 135, 195, 225],[3, 15, 325, 30915, 80379, 223275, 669825],[[],[],[1, 5],[39, 75]]⟩,
    ⟨12824,1,fiveSeed66,[27, 39, 45, 65, 75, 117, 125, 135, 195, 225, 229, 325, 351, 375, 585, 675, 687, 975, 1125],[1, 3, 13, 75, 1625, 154575, 401895, 1116375, 3349125],[[],[],[],[39, 75]]⟩
  ]⟩,
  ⟨233, (exponentTree [0, 0, 0, 4, 6, 2, 27, 2, 13, 19, 2, 25, 11, 17, 9]), [
    ⟨1540,1,fiveSeed66,[27, 39, 45, 65, 75, 117, 135, 195, 225],[9, 15, 325, 31455, 81783, 227175, 681525],[[],[],[1, 5],[1, 13, 27, 75]]⟩,
    ⟨6524,1,fiveSeed66,[27, 39, 45, 65, 75, 117, 125, 135, 195, 225, 233, 325, 351, 375, 585, 675],[5, 117, 1625, 157275, 408915, 1135875, 3407625],[[],[],[],[1, 13, 27, 75]]⟩
  ]⟩,
  ⟨239, (exponentTree [0, 0, 0, 4, 6, 2, 27, 2, 13, 19, 2, 25, 11, 17, 9]), [
    ⟨1320,1,fiveSeed66,[27, 39, 45, 65, 75, 117, 135, 195],[1, 5, 27, 325, 32265, 83889, 233025, 699075],[[],[],[1, 5],[5, 39, 75]]⟩,
    ⟨3824,1,fiveSeed66,[27, 39, 45, 65, 75, 117, 125, 135, 195, 225, 239, 325, 351],[1, 9, 27, 1755, 161325, 419445, 1165125, 3495375],[[],[],[],[5, 39, 75]]⟩
  ]⟩,
  ⟨241, (exponentTree [0, 0, 0, 4, 6, 2, 27, 2, 13, 19, 2, 25, 11, 17, 9]), [
    ⟨1262,1,fiveSeed66,[27, 39, 45, 65, 75, 117, 135, 195],[1, 9, 351, 32535, 84591, 234975, 704925],[[],[],[1, 5],[3, 117]]⟩,
    ⟨3374,1,fiveSeed66,[27, 39, 45, 65, 75, 117, 125, 135, 195, 225, 241, 325, 351],[13, 39, 1755, 162675, 422955, 1174875, 3524625],[[],[],[],[3, 117]]⟩
  ]⟩,
  ⟨251, (exponentTree [0, 0, 0, 4, 6, 2, 27, 2, 13, 19, 2, 25, 11, 17, 9]), [
    ⟨1043,1,fiveSeed66,[27, 39, 45, 65, 75, 117, 135],[25, 351, 33885, 88101, 244725, 734175],[[],[],[1, 5],[3, 5, 117]]⟩,
    ⟨2163,1,fiveSeed66,[27, 39, 45, 65, 75, 117, 125, 135, 195, 225],[1, 9, 117, 1755, 169425, 440505, 1223625, 3670875],[[],[],[],[125]]⟩
  ]⟩
]

set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
private theorem fiveGroup3_5_13_5_ok :
    fiveGroup3_5_13_5.all (checkFullFiveBucket [3, 5, 13]) = true := by decide +kernel

private def fiveGroup3_5_13_6 : List FullFiveBucket := [
  ⟨257, (exponentTree [0, 0, 0, 4, 6, 2, 27, 2, 13, 19, 2, 25, 11, 17, 9]), [
    ⟨951,1,fiveSeed66,[27, 39, 45, 65, 75, 117, 135],[9, 25, 351, 34695, 90207, 250575, 751725],[[],[],[1, 5],[3, 5, 45, 75]]⟩,
    ⟨1799,1,fiveSeed66,[27, 39, 45, 65, 75, 117, 125, 135, 195, 225],[1, 9, 27, 135, 1755, 173475, 451035, 1252875, 3758625],[[],[],[],[3, 125]]⟩
  ]⟩,
  ⟨263, (exponentTree [0, 0, 0, 4, 6, 2, 27, 2, 13, 19, 2, 25, 11, 17, 9]), [
    ⟨876,1,fiveSeed66,[27, 39, 45, 65, 75, 117, 135],[1, 3, 39, 351, 35505, 92313, 256425, 769275],[[],[],[1, 5],[1, 13, 117]]⟩,
    ⟨1551,1,fiveSeed66,[27, 39, 45, 65, 75, 117, 125, 135, 195],[9, 13, 195, 1755, 177525, 461565, 1282125, 3846375],[[],[],[],[1, 5, 125]]⟩
  ]⟩,
  ⟨269, (exponentTree [0, 0, 0, 4, 6, 2, 27, 2, 13, 19, 2, 25, 11, 17, 9]), [
    ⟨816,1,fiveSeed66,[27, 39, 45, 65, 75, 117, 135],[13, 39, 351, 36315, 94419, 262275, 786825],[[],[],[1, 5],[1, 3, 13, 117]]⟩,
    ⟨1370,1,fiveSeed66,[27, 39, 45, 65, 75, 117, 125, 135, 195],[1, 9, 27, 225, 1755, 181575, 472095, 1311375, 3934125],[[],[],[],[9, 125]]⟩
  ]⟩,
  ⟨271, (exponentTree [0, 0, 0, 4, 6, 2, 27, 2, 13, 19, 2, 25, 11, 17, 9]), [
    ⟨798,1,fiveSeed66,[27, 39, 45, 65, 75, 117],[1, 9, 45, 351, 36585, 95121, 264225, 792675],[[],[],[1, 5],[135]]⟩,
    ⟨1320,1,fiveSeed66,[27, 39, 45, 65, 75, 117, 125, 135],[1, 5, 271, 1755, 182925, 475605, 1321125, 3963375],[[],[],[],[135]]⟩
  ]⟩,
  ⟨277, (exponentTree [0, 0, 0, 4, 6, 2, 27, 2, 13, 19, 2, 25, 11, 17, 9]), [
    ⟨750,1,fiveSeed66,[27, 39, 45, 65, 75, 117],[1, 3, 15, 45, 351, 37395, 97227, 270075, 810225],[[],[],[1, 5],[3, 135]]⟩,
    ⟨1194,1,fiveSeed66,[27, 39, 45, 65, 75, 117, 125, 135],[45, 277, 1755, 186975, 486135, 1350375, 4051125],[[],[],[],[3, 135]]⟩
  ]⟩,
  ⟨281, (exponentTree [0, 0, 0, 4, 6, 2, 27, 2, 13, 19, 2, 25, 11, 17, 9]), [
    ⟨722,1,fiveSeed66,[27, 39, 45, 65, 75, 117],[5, 65, 351, 37935, 98631, 273975, 821925],[[],[],[1, 5],[5, 135]]⟩,
    ⟨1124,1,fiveSeed66,[27, 39, 45, 65, 75, 117, 125, 135],[1, 351, 1755, 189675, 493155, 1369875, 4109625],[[],[],[],[5, 135]]⟩
  ]⟩,
  ⟨283, (exponentTree [0, 0, 0, 4, 6, 2, 27, 2, 13, 19, 2, 25, 11, 17, 9]), [
    ⟨709,1,fiveSeed66,[27, 39, 45, 65, 75, 117],[3, 5, 65, 351, 38205, 99333, 275925, 827775],[[],[],[1, 5],[1, 5, 135]]⟩,
    ⟨1093,1,fiveSeed66,[27, 39, 45, 65, 75, 117, 125, 135],[1, 15, 351, 1755, 191025, 496665, 1379625, 4138875],[[],[],[],[1, 5, 135]]⟩
  ]⟩,
  ⟨293, (exponentTree [0, 0, 0, 4, 6, 2, 27, 2, 13, 19, 2, 25, 11, 17, 9]), [
    ⟨653,1,fiveSeed66,[27, 39, 45, 65, 75, 117],[13, 75, 351, 39555, 102843, 285675, 857025],[[],[],[1, 5],[1, 3, 25, 117]]⟩,
    ⟨966,1,fiveSeed66,[27, 39, 45, 65, 75, 117, 125],[9, 13, 45, 375, 1755, 197775, 514215, 1428375, 4285125],[[],[],[],[1, 5, 15, 125]]⟩
  ]⟩
]

set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
private theorem fiveGroup3_5_13_6_ok :
    fiveGroup3_5_13_6.all (checkFullFiveBucket [3, 5, 13]) = true := by decide +kernel

private def fiveGroup3_5_13_7 : List FullFiveBucket := [
  ⟨307, (exponentTree [0, 0, 0, 4, 6, 2, 27, 2, 13, 19, 2, 25, 11, 17, 9]), [
    ⟨592,1,fiveSeed66,[27, 39, 45, 65, 75, 117],[9, 25, 75, 351, 41445, 107757, 299325, 897975],[[],[],[1, 5],[3, 15, 135]]⟩,
    ⟨839,1,fiveSeed66,[27, 39, 45, 65, 75, 117, 125],[1, 9, 27, 135, 375, 1755, 207225, 538785, 1496625, 4489875],[[],[],[],[3, 15, 135]]⟩
  ]⟩,
  ⟨311, (exponentTree [0, 0, 0, 4, 6, 2, 27, 2, 13, 19, 2, 25, 11, 17, 9]), [
    ⟨578,1,fiveSeed66,[27, 39, 45, 65, 75, 117],[1, 39, 75, 351, 41985, 109161, 303225, 909675],[[],[],[1, 5],[5, 15, 135]]⟩,
    ⟨811,1,fiveSeed66,[27, 39, 45, 65, 75, 117],[9, 13, 45, 135, 375, 1755, 209925, 545805, 1516125, 4548375],[[],[],[],[5, 15, 135]]⟩
  ]⟩,
  ⟨313, (exponentTree [0, 0, 0, 4, 6, 2, 27, 2, 13, 19, 2, 25, 11, 17, 9]), [
    ⟨571,1,fiveSeed66,[27, 39, 45, 65, 75],[1, 117, 351, 42255, 109863, 305175, 915525],[[],[],[1, 5],[1, 5, 15, 135]]⟩,
    ⟨797,1,fiveSeed66,[27, 39, 45, 65, 75, 117],[9, 13, 195, 375, 1755, 211275, 549315, 1525875, 4577625],[[],[],[],[1, 5, 15, 135]]⟩
  ]⟩,
  ⟨317, (exponentTree [0, 0, 0, 4, 6, 8, 2, 35, 27, 2, 13, 19, 2, 25, 11, 17, 9]), [
    ⟨558,1,fiveSeed66,[27, 39, 45, 65, 75],[1, 3, 45, 75, 351, 42795, 111267, 309075, 927225],[[],[],[1, 5],[3, 5, 15, 135]]⟩,
    ⟨772,1,fiveSeed66,[27, 39, 45, 65, 75, 117],[1, 9, 27, 585, 1755, 213975, 556335, 1545375, 4636125],[[],[],[],[3, 5, 15, 135]]⟩,
    ⟨73747,1,fiveSeed66,[27, 39, 45, 65, 75, 117, 125, 135, 195, 225, 317, 325, 351, 375, 585, 625, 675, 951, 975, 1125, 1585, 1625, 1755, 1875, 2853, 2925, 3375, 4121, 4755, 4875],[13, 39, 135, 2925, 8775, 1069875, 2781675, 7726875, 23180625],[[],[],[],[3, 5, 15, 135]]⟩
  ]⟩,
  ⟨331, (exponentTree [0, 0, 0, 4, 6, 8, 2, 35, 27, 2, 13, 19, 2, 25, 11, 17, 9]), [
    ⟨520,1,fiveSeed66,[27, 39, 45, 65, 75],[1, 9, 135, 351, 44685, 116181, 322725, 968175],[[],[],[1, 5],[3, 27, 135]]⟩,
    ⟨700,1,fiveSeed66,[27, 39, 45, 65, 75, 117],[13, 39, 675, 1755, 223425, 580905, 1613625, 4840875],[[],[],[],[3, 27, 135]]⟩,
    ⟨6784,1,fiveSeed66,[27, 39, 45, 65, 75, 117, 125, 135, 195, 225, 325, 331, 351, 375, 585, 625],[25, 75, 3375, 8937, 1117125, 2904525, 8068125, 24204375],[[],[],[],[3, 27, 135]]⟩
  ]⟩,
  ⟨337, (exponentTree [0, 0, 0, 4, 6, 8, 2, 35, 27, 2, 13, 19, 2, 25, 11, 17, 9]), [
    ⟨505,1,fiveSeed66,[27, 39, 45, 65, 75],[1, 3, 15, 135, 351, 45495, 118287, 328575, 985725],[[],[],[1, 5],[1, 5, 27, 135]]⟩,
    ⟨674,1,fiveSeed66,[27, 39, 45, 65, 75, 117],[9, 13, 75, 675, 1755, 227475, 591435, 1642875, 4928625],[[],[],[],[1, 5, 27, 135]]⟩,
    ⟨4966,1,fiveSeed66,[27, 39, 45, 65, 75, 117, 125, 135, 195, 225, 325, 337, 351, 375, 585],[1, 27, 135, 3375, 9099, 1137375, 2957175, 8214375, 24643125],[[],[],[],[1, 5, 27, 135]]⟩
  ]⟩,
  ⟨347, (exponentTree [0, 0, 0, 4, 6, 8, 10, 2, 43, 35, 27, 2, 13, 19, 2, 25, 11, 17, 9]), [
    ⟨484,1,fiveSeed66,[27, 39, 45, 65, 75],[9, 25, 135, 351, 46845, 121797, 338325, 1014975],[[],[],[1, 5],[13, 25, 135]]⟩,
    ⟨638,1,fiveSeed66,[27, 39, 45, 65, 75, 117],[1, 9, 27, 135, 675, 1755, 234225, 608985, 1691625, 5074875],[[],[],[],[13, 25, 135]]⟩,
    ⟨3483,1,fiveSeed66,[27, 39, 45, 65, 75, 117, 125, 135, 195, 225, 325, 347],[1, 3, 39, 225, 3375, 9369, 1171125, 3044925, 8458125, 25374375],[[],[],[],[13, 25, 135]]⟩,
    ⟨32189,1,fiveSeed66,[27, 39, 45, 65, 75, 117, 125, 135, 195, 225, 325, 347, 351, 375, 585, 625, 675, 975, 1041, 1125, 1625, 1735, 1755, 1875, 2925],[9, 13, 195, 1125, 16875, 46845, 5855625, 15224625, 42290625, 126871875],[[],[],[],[13, 25, 135]]⟩
  ]⟩,
  ⟨349, (exponentTree [0, 0, 0, 4, 6, 8, 10, 12, 2, 15, 2, 51, 43, 35, 27, 2, 13, 19, 2, 25, 11, 17, 9]), [
    ⟨481,1,fiveSeed66,[27, 39, 45, 65, 75],[1, 9, 27, 135, 351, 47115, 122499, 340275, 1020825],[[],[],[1, 5],[39, 135]]⟩,
    ⟨631,1,fiveSeed66,[27, 39, 45, 65, 75, 117],[13, 39, 135, 675, 1755, 235575, 612495, 1701375, 5104125],[[],[],[],[39, 135]]⟩,
    ⟨3293,1,fiveSeed66,[27, 39, 45, 65, 75, 117, 125, 135, 195, 225, 325, 349],[1, 3, 15, 45, 225, 3375, 9423, 1177875, 3062475, 8506875, 25520625],[[],[],[],[39, 135]]⟩,
    ⟨20996,1,fiveSeed66,[27, 39, 45, 65, 75, 117, 125, 135, 195, 225, 325, 349, 351, 375, 585, 625, 675, 975, 1047, 1125, 1625, 1745],[9, 13, 75, 225, 1125, 16875, 47115, 5889375, 15312375, 42534375, 127603125],[[],[],[],[39, 135]]⟩,
    ⟨215667,1,fiveSeed66,[27, 39, 45, 65, 75, 117, 125, 135, 195, 225, 325, 349, 351, 375, 585, 625, 675, 975, 1047, 1125, 1625, 1745, 1755, 1875, 2925, 3125, 3141, 3375, 4537, 4875, 5235, 5625, 8125, 8725, 8775, 9375, 9423, 13611, 14625],[1, 9, 27, 75, 375, 1125, 5625, 84375, 235575, 29446875, 76561875, 212671875, 638015625],[[],[],[],[]]⟩
  ]⟩
]

set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
private theorem fiveGroup3_5_13_7_ok :
    fiveGroup3_5_13_7.all (checkFullFiveBucket [3, 5, 13]) = true := by decide +kernel

private def fiveGroup3_5_13_8 : List FullFiveBucket := [
  ⟨353, (exponentTree [0, 0, 0, 4, 6, 2, 13, 19, 2, 25, 11, 17, 9]), [
    ⟨473,1,fiveSeed66,[27, 39, 45, 65, 75],[1, 13, 27, 135, 353, 47655, 123903, 344175, 1032525],[[],[],[1, 5],[1, 13, 27, 135]]⟩,
    ⟨61775,5,fiveSeed66,[27, 39, 45, 65, 75, 117, 125, 135, 195, 225, 325, 351, 353, 375, 585, 675, 975, 1059, 1125, 1625, 1755, 1765, 2925, 3177, 3375, 4589, 4875, 5295, 8775, 8825, 9531, 13767, 14625, 15885, 22945, 26475],[1, 9, 195, 675, 1765, 238275, 619515, 1720875, 5162625],[[],[1, 9],[],[1, 9, 195, 675]]⟩
  ]⟩,
  ⟨359, (exponentTree [0, 0, 0, 4, 6, 2, 13, 19, 2, 25, 11, 17, 9]), [
    ⟨463,1,fiveSeed66,[27, 39, 45, 65, 75],[5, 39, 135, 359, 48465, 126009, 350025, 1050075],[[],[],[1, 5],[5, 39, 135]]⟩,
    ⟨15707,5,fiveSeed66,[27, 39, 45, 65, 75, 117, 125, 135, 195, 225, 325, 351, 359, 375, 585, 675, 975, 1077, 1125, 1625, 1755, 1795, 2925, 3231, 3375, 4667, 4875, 5385, 8775],[25, 195, 675, 1795, 242325, 630045, 1750125, 5250375],[[],[1, 9],[],[25, 195, 675]]⟩
  ]⟩,
  ⟨367, (exponentTree [0, 0, 0, 4, 6, 2, 13, 19, 2, 25, 11, 17, 9]), [
    ⟨450,1,fiveSeed66,[27, 39, 45, 65, 75],[3, 45, 135, 367, 49545, 128817, 357825, 1073475],[[],[],[1, 5],[3, 45, 135]]⟩,
    ⟨8029,5,fiveSeed66,[27, 39, 45, 65, 75, 117, 125, 135, 195, 225, 325, 351, 367, 375, 585, 675, 975, 1101, 1125, 1625, 1755, 1835, 2925, 3303, 3375],[15, 225, 675, 1835, 247725, 644085, 1789125, 5367375],[[],[1, 9],[],[15, 225, 675]]⟩
  ]⟩,
  ⟨373, (exponentTree [0, 0, 0, 4, 6, 2, 13, 19, 2, 25, 11, 17, 9]), [
    ⟨441,1,fiveSeed66,[27, 39, 45, 65, 75],[1, 5, 45, 135, 373, 50355, 130923, 363675, 1091025],[[],[],[1, 5],[1, 5, 45, 135]]⟩,
    ⟨5935,5,fiveSeed66,[27, 39, 45, 65, 75, 117, 125, 135, 195, 225, 325, 351, 373, 375, 585, 675, 975, 1119, 1125, 1625, 1755, 1865, 2925],[3, 27, 225, 675, 1865, 251775, 654615, 1818375, 5455125],[[],[1, 9],[],[3, 27, 225, 675]]⟩
  ]⟩,
  ⟨379, (exponentTree [0, 0, 0, 4, 6, 2, 13, 19, 2, 25, 11, 17, 9]), [
    ⟨433,1,fiveSeed66,[27, 39, 45, 65, 75],[9, 45, 135, 379, 51165, 133029, 369525, 1108575],[[],[],[1, 5],[9, 45, 135]]⟩,
    ⟨4738,5,fiveSeed66,[27, 39, 45, 65, 75, 117, 125, 135, 195, 225, 325, 351, 375, 379, 585, 675, 975, 1125, 1137, 1625, 1755, 1895],[45, 225, 675, 1895, 255825, 665145, 1847625, 5542875],[[],[1, 9],[],[45, 225, 675]]⟩
  ]⟩,
  ⟨383, (exponentTree [0, 0, 0, 4, 6, 2, 13, 19, 2, 25, 11, 17, 9]), [
    ⟨428,1,fiveSeed66,[27, 39, 45, 65, 75],[1, 3, 13, 39, 135, 383, 51705, 134433, 373425, 1120275],[[],[],[1, 5],[1, 3, 13, 39, 135]]⟩,
    ⟨4190,5,fiveSeed66,[27, 39, 45, 65, 75, 117, 125, 135, 195, 225, 325, 351, 375, 383, 585, 675, 975, 1125, 1149, 1625, 1755, 1915],[1, 9, 45, 225, 675, 1915, 258525, 672165, 1867125, 5601375],[[],[1, 9],[],[1, 9, 45, 225, 675]]⟩
  ]⟩,
  ⟨389, (exponentTree [0, 0, 0, 4, 6, 2, 13, 19, 8, 2, 33, 2, 13, 2, 19, 25, 11, 17, 9]), [
    ⟨421,1,fiveSeed66,[27, 39, 45, 65],[1, 13, 45, 135, 389, 52515, 136539, 379275, 1137825],[[],[],[1, 5],[1, 13, 45, 135]]⟩,
    ⟨3583,5,fiveSeed66,[27, 39, 45, 65, 75, 117, 125, 135, 195, 225, 325, 351, 375, 389, 585, 675, 975, 1125, 1167, 1625, 1755],[5, 65, 225, 675, 1945, 262575, 682695, 1896375, 5689125],[[],[1, 9],[],[5, 65, 225, 675]]⟩,
    ⟨80425,1,fiveSeed66,[27, 39, 45, 65, 75, 81, 117, 135, 195, 225, 325, 351, 389, 405, 585, 675, 975, 1053, 1167, 1755, 1945, 2025, 2925, 3501, 5057, 5265, 5835, 8775],[1, 3, 39, 135, 405, 1167, 157545, 409617, 1137825, 3413475],[[],[],[],[1, 13, 45, 135]]⟩
  ]⟩,
  ⟨397, (exponentTree [0, 0, 0, 4, 6, 2, 13, 19, 8, 2, 33, 2, 13, 2, 19, 25, 11, 17, 9]), [
    ⟨412,1,fiveSeed66,[27, 39, 45, 65],[1, 9, 585, 53595, 139347, 387075, 1161225],[[],[],[1, 5],[3, 195]]⟩,
    ⟨3021,5,fiveSeed66,[27, 39, 45, 65, 75, 117, 125, 135, 195, 225, 325, 351, 375, 397, 585, 675, 975, 1125, 1191, 1625],[5, 45, 2925, 267975, 696735, 1935375, 5806125],[[],[1, 9],[],[15, 975]]⟩,
    ⟨15536,1,fiveSeed66,[27, 39, 45, 65, 75, 81, 117, 135, 195, 225, 325, 351, 397, 405, 585, 675, 975, 1053, 1191, 1755],[1, 3, 27, 1755, 160785, 418041, 1161225, 3483675],[[],[],[],[3, 195]]⟩
  ]⟩
]

set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
private theorem fiveGroup3_5_13_8_ok :
    fiveGroup3_5_13_8.all (checkFullFiveBucket [3, 5, 13]) = true := by decide +kernel

private def fiveGroup3_5_13_9 : List FullFiveBucket := [
  ⟨401, (exponentTree [0, 0, 0, 4, 6, 2, 13, 19, 8, 2, 33, 2, 13, 2, 19, 25, 11, 17, 9]), [
    ⟨408,1,fiveSeed66,[27, 39, 45, 65],[1, 15, 585, 54135, 140751, 390975, 1172925],[[],[],[1, 5],[5, 195]]⟩,
    ⟨2807,5,fiveSeed66,[27, 39, 45, 65, 75, 117, 125, 135, 195, 225, 325, 351, 375, 401, 585, 675, 975, 1125, 1203],[5, 75, 2925, 270675, 703755, 1954875, 5864625],[[],[1, 9],[],[25, 975]]⟩,
    ⟨11166,1,fiveSeed66,[27, 39, 45, 65, 75, 81, 117, 135, 195, 225, 325, 351, 401, 405, 585, 675, 975, 1053],[1, 3, 45, 1755, 162405, 422253, 1172925, 3518775],[[],[],[],[5, 195]]⟩
  ]⟩,
  ⟨409, (exponentTree [0, 0, 0, 0, 4, 2, 13, 19, 6, 2, 33, 2, 13, 2, 19, 25, 11, 17, 9]), [
    ⟨2469,5,fiveSeed66,[27, 39, 45, 65, 75, 117, 125, 135, 195, 225, 325, 351, 375, 409, 585, 675, 975, 1125, 1227],[5, 135, 2925, 276075, 717795, 1993875, 5981625],[[],[1, 9],[],[45, 975]]⟩,
    ⟨7222,1,fiveSeed66,[27, 39, 45, 65, 75, 81, 117, 135, 195, 225, 325, 351, 405, 409, 585, 675],[1, 3, 81, 1755, 165645, 430677, 1196325, 3588975],[[],[],[],[9, 195]]⟩
  ]⟩,
  ⟨419, (exponentTree [0, 0, 0, 0, 4, 2, 13, 19, 6, 2, 33, 2, 13, 2, 19, 25, 11, 17, 9]), [
    ⟨2157,5,fiveSeed66,[27, 39, 45, 65, 75, 117, 125, 135, 195, 225, 325, 351, 375, 419, 585, 675, 975, 1125],[5, 15, 195, 2925, 282825, 735345, 2042625, 6127875],[[],[1, 9],[],[5, 65, 975]]⟩,
    ⟨5077,1,fiveSeed66,[27, 39, 45, 65, 75, 81, 117, 135, 195, 225, 325, 351, 405, 419],[13, 117, 1755, 169695, 441207, 1225575, 3676725],[[],[],[],[1, 13, 195]]⟩
  ]⟩,
  ⟨421, (exponentTree [0, 0, 0, 0, 4, 2, 13, 19, 6, 2, 33, 2, 13, 2, 19, 25, 11, 17, 9]), [
    ⟨2105,5,fiveSeed66,[27, 39, 45, 65, 75, 117, 125, 135, 195, 225, 325, 351, 375, 421, 585, 675, 975, 1125],[5, 225, 2925, 284175, 738855, 2052375, 6157125],[[],[1, 9],[],[75, 975]]⟩,
    ⟨4800,1,fiveSeed66,[27, 39, 45, 65, 75, 81, 117, 135, 195, 225, 325, 351, 405, 421],[1, 3, 135, 1755, 170505, 443313, 1231425, 3694275],[[],[],[],[15, 195]]⟩
  ]⟩,
  ⟨431, (exponentTree [0, 0, 0, 0, 4, 2, 13, 19, 6, 2, 33, 2, 13, 2, 19, 25, 11, 17, 9]), [
    ⟨1886,5,fiveSeed66,[27, 39, 45, 65, 75, 117, 125, 135, 195, 225, 325, 351, 375, 431, 585, 675, 975],[5, 75, 225, 2925, 290925, 756405, 2101125, 6303375],[[],[1, 9],[],[25, 75, 975]]⟩,
    ⟨3794,1,fiveSeed66,[27, 39, 45, 65, 75, 81, 117, 135, 195, 225, 325, 351, 405],[1, 3, 45, 135, 1755, 174555, 453843, 1260675, 3782025],[[],[],[],[5, 15, 195]]⟩
  ]⟩,
  ⟨433, (exponentTree [0, 0, 0, 0, 4, 2, 13, 19, 6, 2, 33, 2, 13, 2, 19, 25, 11, 17, 9]), [
    ⟨1849,5,fiveSeed66,[27, 39, 45, 65, 75, 117, 125, 135, 195, 225, 325, 351, 375, 433, 585, 675, 975],[5, 15, 75, 225, 2925, 292275, 759915, 2110875, 6332625],[[],[1, 9],[],[3, 27, 75, 975]]⟩,
    ⟨3646,1,fiveSeed66,[27, 39, 45, 65, 75, 81, 117, 135, 195, 225, 325, 351, 405],[13, 45, 135, 1755, 175365, 455949, 1266525, 3799575],[[],[],[],[1, 5, 15, 195]]⟩
  ]⟩,
  ⟨439, (exponentTree [0, 0, 0, 0, 4, 2, 13, 19, 6, 2, 33, 2, 13, 2, 19, 25, 11, 17, 9]), [
    ⟨1747,5,fiveSeed66,[27, 39, 45, 65, 75, 117, 125, 135, 195, 225, 325, 351, 375, 439, 585, 675, 975],[1, 13, 351, 2925, 296325, 770445, 2140125, 6420375],[[],[1, 9],[],[3, 117, 975]]⟩,
    ⟨3269,1,fiveSeed66,[27, 39, 45, 65, 75, 81, 117, 135, 195, 225, 325, 351],[25, 195, 1755, 177795, 462267, 1284075, 3852225],[[],[],[],[9, 15, 195]]⟩
  ]⟩,
  ⟨443, (exponentTree [0, 0, 0, 0, 4, 2, 13, 19, 6, 2, 33, 2, 13, 2, 19, 25, 11, 17, 9]), [
    ⟨1686,5,fiveSeed66,[27, 39, 45, 65, 75, 117, 125, 135, 195, 225, 325, 351, 375, 443, 585, 675, 975],[5, 15, 375, 2925, 299025, 777465, 2159625, 6478875],[[],[1, 9],[],[5, 125, 975]]⟩,
    ⟨3062,1,fiveSeed66,[27, 39, 45, 65, 75, 81, 117, 135, 195, 225, 325, 351],[13, 225, 1755, 179415, 466479, 1295775, 3887325],[[],[],[],[1, 25, 195]]⟩
  ]⟩
]

set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
private theorem fiveGroup3_5_13_9_ok :
    fiveGroup3_5_13_9.all (checkFullFiveBucket [3, 5, 13]) = true := by decide +kernel

private def fiveGroup3_5_13_10 : List FullFiveBucket := [
  ⟨449, (exponentTree [0, 0, 0, 0, 4, 2, 13, 19, 6, 2, 33, 2, 13, 2, 19, 25, 11, 17, 9]), [
    ⟨1604,5,fiveSeed66,[27, 39, 45, 65, 75, 117, 125, 135, 195, 225, 325, 351, 375, 449, 585, 675, 975],[65, 375, 2925, 303075, 787995, 2188875, 6566625],[[],[1, 9],[],[1, 9, 135, 975]]⟩,
    ⟨2803,1,fiveSeed66,[27, 39, 45, 65, 75, 81, 117, 135, 195, 225, 325, 351],[1, 39, 225, 1755, 181845, 472797, 1313325, 3939975],[[],[],[],[1, 3, 25, 195]]⟩
  ]⟩,
  ⟨457, (exponentTree [0, 0, 0, 0, 4, 2, 13, 19, 6, 2, 33, 2, 13, 2, 19, 25, 11, 17, 9]), [
    ⟨1509,5,fiveSeed66,[27, 39, 45, 65, 75, 117, 125, 135, 195, 225, 325, 351, 375, 457, 585, 675],[5, 45, 3375, 308475, 802035, 2227875, 6683625],[[],[1, 9],[],[15, 1125]]⟩,
    ⟨2526,1,fiveSeed66,[27, 39, 45, 65, 75, 81, 117, 135, 195, 225, 325],[1, 3, 27, 2025, 185085, 481221, 1336725, 4010175],[[],[],[],[3, 225]]⟩
  ]⟩,
  ⟨461, (exponentTree [0, 0, 0, 0, 4, 2, 13, 19, 6, 2, 33, 2, 13, 2, 19, 25, 11, 17, 9]), [
    ⟨1467,5,fiveSeed66,[27, 39, 45, 65, 75, 117, 125, 135, 195, 225, 325, 351, 375, 461, 585, 675],[5, 75, 3375, 311175, 809055, 2247375, 6742125],[[],[1, 9],[],[25, 1125]]⟩,
    ⟨2410,1,fiveSeed66,[27, 39, 45, 65, 75, 81, 117, 135, 195, 225, 325],[1, 3, 45, 2025, 186705, 485433, 1348425, 4045275],[[],[],[],[5, 225]]⟩
  ]⟩,
  ⟨463, (exponentTree [0, 0, 0, 0, 4, 2, 13, 19, 6, 2, 33, 2, 13, 2, 19, 25, 11, 17, 9]), [
    ⟨1447,5,fiveSeed66,[27, 39, 45, 65, 75, 117, 125, 135, 195, 225, 325, 351, 375, 463, 585, 675],[5, 15, 75, 3375, 312525, 812565, 2257125, 6771375],[[],[1, 9],[],[3, 27, 1125]]⟩,
    ⟨2357,1,fiveSeed66,[27, 39, 45, 65, 75, 81, 117, 135, 195, 225, 325],[13, 45, 2025, 187515, 487539, 1354275, 4062825],[[],[],[],[1, 5, 225]]⟩
  ]⟩,
  ⟨467, (exponentTree [0, 0, 0, 0, 4, 2, 13, 19, 6, 2, 33, 2, 13, 2, 19, 25, 11, 17, 9]), [
    ⟨1410,5,fiveSeed66,[27, 39, 45, 65, 75, 117, 125, 135, 195, 225, 325, 351, 375, 467, 585, 675],[125, 3375, 315225, 819585, 2276625, 6829875],[[],[1, 9],[],[1, 39, 1125]]⟩,
    ⟨2258,1,fiveSeed66,[27, 39, 45, 65, 75, 81, 117, 135, 195, 225, 325],[1, 75, 2025, 189135, 491751, 1365975, 4097925],[[],[],[],[3, 5, 225]]⟩
  ]⟩,
  ⟨479, (exponentTree [0, 0, 0, 0, 4, 2, 13, 19, 6, 2, 33, 2, 13, 2, 19, 25, 11, 17, 9]), [
    ⟨1310,5,fiveSeed66,[27, 39, 45, 65, 75, 117, 125, 135, 195, 225, 325, 351, 375, 479, 585, 675],[5, 15, 195, 3375, 323325, 840645, 2335125, 7005375],[[],[1, 9],[],[5, 65, 1125]]⟩,
    ⟨2014,1,fiveSeed66,[27, 39, 45, 65, 75, 81, 117, 135, 195, 225],[13, 117, 2025, 193995, 504387, 1401075, 4203225],[[],[],[],[1, 13, 225]]⟩
  ]⟩,
  ⟨487, (exponentTree [0, 0, 0, 0, 4, 2, 13, 19, 6, 2, 33, 2, 13, 2, 19, 25, 11, 17, 9]), [
    ⟨1254,5,fiveSeed66,[27, 39, 45, 65, 75, 117, 125, 135, 195, 225, 325, 351, 375, 487, 585],[5, 45, 225, 3375, 328725, 854685, 2374125, 7122375],[[],[1, 9],[],[15, 75, 1125]]⟩,
    ⟨1883,1,fiveSeed66,[27, 39, 45, 65, 75, 81, 117, 135, 195, 225],[1, 3, 27, 135, 2025, 197235, 512811, 1424475, 4273425],[[],[],[],[3, 15, 225]]⟩
  ]⟩,
  ⟨491, (exponentTree [0, 0, 0, 0, 4, 2, 13, 19, 6, 2, 33, 2, 13, 2, 19, 25, 11, 17, 9]), [
    ⟨1228,5,fiveSeed66,[27, 39, 45, 65, 75, 117, 125, 135, 195, 225, 325, 351, 375, 491, 585],[5, 75, 225, 3375, 331425, 861705, 2393625, 7180875],[[],[1, 9],[],[25, 75, 1125]]⟩,
    ⟨1826,1,fiveSeed66,[27, 39, 45, 65, 75, 81, 117, 135, 195, 225],[1, 3, 45, 135, 2025, 198855, 517023, 1436175, 4308525],[[],[],[],[5, 15, 225]]⟩
  ]⟩
]

set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
private theorem fiveGroup3_5_13_10_ok :
    fiveGroup3_5_13_10.all (checkFullFiveBucket [3, 5, 13]) = true := by decide +kernel

private def fiveGroup3_5_13_11 : List FullFiveBucket := [
  ⟨499, (exponentTree [0, 0, 0, 0, 4, 2, 13, 19, 6, 2, 33, 2, 13, 2, 19, 25, 11, 17, 9]), [
    ⟨1181,5,fiveSeed66,[27, 39, 45, 65, 75, 117, 125, 135, 195, 225, 325, 351, 375, 499, 585],[1, 13, 351, 3375, 336825, 875745, 2432625, 7297875],[[],[1, 9],[],[3, 117, 1125]]⟩,
    ⟨1723,1,fiveSeed66,[27, 39, 45, 65, 75, 81, 117, 135, 195, 225],[25, 195, 2025, 202095, 525447, 1459575, 4378725],[[],[],[],[9, 15, 225]]⟩
  ]⟩,
  ⟨503, (exponentTree [0, 0, 0, 0, 4, 2, 13, 19, 6, 2, 33, 2, 13, 2, 19, 25, 11, 17, 9]), [
    ⟨1159,5,fiveSeed66,[27, 39, 45, 65, 75, 117, 125, 135, 195, 225, 325, 351, 375, 503, 585],[5, 15, 375, 3375, 339525, 882765, 2452125, 7356375],[[],[1, 9],[],[5, 125, 1125]]⟩,
    ⟨1677,1,fiveSeed66,[27, 39, 45, 65, 75, 81, 117, 135, 195, 225],[13, 225, 2025, 203715, 529659, 1471275, 4413825],[[],[],[],[1, 25, 225]]⟩
  ]⟩,
  ⟨509, (exponentTree [0, 0, 0, 0, 4, 2, 13, 19, 6, 2, 33, 2, 13, 2, 19, 25, 11, 17, 9]), [
    ⟨1128,5,fiveSeed66,[27, 39, 45, 65, 75, 117, 125, 135, 195, 225, 325, 351, 375, 509, 585],[65, 375, 3375, 343575, 893295, 2481375, 7444125],[[],[1, 9],[],[1, 9, 135, 1125]]⟩,
    ⟨1613,1,fiveSeed66,[27, 39, 45, 65, 75, 81, 117, 135, 195],[1, 39, 225, 2025, 206145, 535977, 1488825, 4466475],[[],[],[],[1, 3, 25, 225]]⟩
  ]⟩,
  ⟨521, (exponentTree [0, 0, 0, 0, 4, 2, 13, 19, 6, 2, 33, 2, 13, 2, 19, 25, 11, 17, 9]), [
    ⟨1073,5,fiveSeed66,[27, 39, 45, 65, 75, 117, 125, 135, 195, 225, 325, 351, 375, 521, 585],[9, 521, 3375, 351675, 914355, 2539875, 7619625],[[],[1, 9],[],[1, 39, 135, 1125]]⟩,
    ⟨1503,1,fiveSeed66,[27, 39, 45, 65, 75, 81, 117, 135, 195],[13, 81, 225, 2025, 211005, 548613, 1523925, 4571775],[[],[],[],[3, 5, 27, 225]]⟩
  ]⟩,
  ⟨523, (exponentTree [0, 0, 0, 0, 4, 2, 13, 19, 6, 2, 33, 2, 13, 2, 19, 25, 11, 17, 9]), [
    ⟨1065,5,fiveSeed66,[27, 39, 45, 65, 75, 117, 125, 135, 195, 225, 325, 351, 375, 523, 585],[9, 13, 523, 3375, 353025, 917865, 2549625, 7648875],[[],[1, 9],[],[45, 135, 1125]]⟩,
    ⟨1487,1,fiveSeed66,[27, 39, 45, 65, 75, 81, 117, 135, 195],[3, 325, 2025, 211815, 550719, 1529775, 4589325],[[],[],[],[9, 27, 225]]⟩
  ]⟩,
  ⟨541, (exponentTree [0, 0, 0, 0, 4, 2, 13, 19, 6, 2, 33, 2, 13, 2, 19, 25, 11, 17, 9]), [
    ⟨997,5,fiveSeed66,[27, 39, 45, 65, 75, 117, 125, 135, 195, 225, 325, 351, 375, 541],[5, 675, 3375, 365175, 949455, 2637375, 7912125],[[],[1, 9],[],[225, 1125]]⟩,
    ⟨1358,1,fiveSeed66,[27, 39, 45, 65, 75, 81, 117, 135, 195],[1, 3, 405, 2025, 219105, 569673, 1582425, 4747275],[[],[],[],[45, 225]]⟩
  ]⟩,
  ⟨547, (exponentTree [0, 0, 0, 0, 4, 2, 13, 19, 6, 2, 33, 2, 13, 2, 19, 25, 11, 17, 9]), [
    ⟨977,5,fiveSeed66,[27, 39, 45, 65, 75, 117, 125, 135, 195, 225, 325, 351, 375, 547],[5, 45, 675, 3375, 369225, 959985, 2666625, 7999875],[[],[1, 9],[],[15, 225, 1125]]⟩,
    ⟨1322,1,fiveSeed66,[27, 39, 45, 65, 75, 81, 117, 135, 195],[1, 3, 27, 405, 2025, 221535, 575991, 1599975, 4799925],[[],[],[],[3, 45, 225]]⟩
  ]⟩,
  ⟨557, (exponentTree [0, 0, 0, 0, 4, 2, 13, 19, 6, 2, 33, 2, 13, 2, 19, 25, 11, 17, 9]), [
    ⟨947,5,fiveSeed66,[27, 39, 45, 65, 75, 117, 125, 135, 195, 225, 325, 351, 375, 557],[125, 675, 3375, 375975, 977535, 2715375, 8146125],[[],[1, 9],[],[1, 39, 225, 1125]]⟩,
    ⟨1267,1,fiveSeed66,[27, 39, 45, 65, 75, 81, 117, 135, 195],[1, 75, 405, 2025, 225585, 586521, 1629225, 4887675],[[],[],[],[3, 5, 45, 225]]⟩
  ]⟩
]

set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
private theorem fiveGroup3_5_13_11_ok :
    fiveGroup3_5_13_11.all (checkFullFiveBucket [3, 5, 13]) = true := by decide +kernel

private def fiveGroup3_5_13_12 : List FullFiveBucket := [
  ⟨563, (exponentTree [0, 0, 0, 0, 4, 2, 13, 19, 6, 2, 33, 2, 13, 2, 19, 25, 11, 17, 9]), [
    ⟨930,5,fiveSeed66,[27, 39, 45, 65, 75, 117, 125, 135, 195, 225, 325, 351, 375, 563],[3, 5, 27, 135, 675, 3375, 380025, 988065, 2744625, 8233875],[[],[1, 9],[],[1, 9, 45, 225, 1125]]⟩,
    ⟨1237,1,fiveSeed66,[27, 39, 45, 65, 75, 81, 117, 135],[9, 13, 81, 405, 2025, 228015, 592839, 1646775, 4940325],[[],[],[],[1, 3, 13, 39, 225]]⟩
  ]⟩,
  ⟨569, (exponentTree [0, 0, 0, 0, 4, 2, 13, 19, 6, 2, 33, 2, 13, 2, 19, 25, 11, 17, 9]), [
    ⟨914,5,fiveSeed66,[27, 39, 45, 65, 75, 117, 125, 135, 195, 225, 325, 351, 375, 569],[5, 15, 195, 675, 3375, 384075, 998595, 2773875, 8321625],[[],[1, 9],[],[5, 65, 225, 1125]]⟩,
    ⟨1209,1,fiveSeed66,[27, 39, 45, 65, 75, 81, 117, 135],[13, 117, 405, 2025, 230445, 599157, 1664325, 4992975],[[],[],[],[1, 13, 45, 225]]⟩
  ]⟩,
  ⟨571, (exponentTree [0, 0, 0, 0, 4, 2, 13, 19, 6, 2, 33, 2, 13, 2, 19, 25, 11, 17, 9]), [
    ⟨909,5,fiveSeed66,[27, 39, 45, 65, 75, 117, 125, 135, 195, 225, 325, 351, 375, 571],[5, 225, 675, 3375, 385425, 1002105, 2783625, 8350875],[[],[1, 9],[],[75, 225, 1125]]⟩,
    ⟨1200,1,fiveSeed66,[27, 39, 45, 65, 75, 81, 117, 135],[1, 3, 135, 405, 2025, 231255, 601263, 1670175, 5010525],[[],[],[],[15, 45, 225]]⟩
  ]⟩,
  ⟨577, (exponentTree [0, 0, 0, 0, 4, 2, 13, 19, 6, 2, 33, 2, 13, 2, 19, 25, 11, 17, 9]), [
    ⟨894,5,fiveSeed66,[27, 39, 45, 65, 75, 117, 125, 135, 195, 225, 325, 351, 375, 577],[5, 45, 225, 675, 3375, 389475, 1012635, 2812875, 8438625],[[],[1, 9],[],[15, 75, 225, 1125]]⟩,
    ⟨1174,1,fiveSeed66,[27, 39, 45, 65, 75, 81, 117, 135],[1, 3, 27, 135, 405, 2025, 233685, 607581, 1687725, 5063175],[[],[],[],[3, 15, 45, 225]]⟩
  ]⟩,
  ⟨587, (exponentTree [0, 0, 0, 0, 4, 2, 13, 19, 6, 2, 33, 2, 13, 2, 19, 25, 11, 17, 9]), [
    ⟨871,5,fiveSeed66,[27, 39, 45, 65, 75, 117, 125, 135, 195, 225, 325, 351, 375, 585],[5, 45, 975, 3375, 396225, 1030185, 2861625, 8584875],[[],[1, 9],[],[15, 325, 1125]]⟩,
    ⟨1135,1,fiveSeed66,[27, 39, 45, 65, 75, 81, 117, 135],[1, 3, 25, 587, 2025, 237735, 618111, 1716975, 5150925],[[],[],[],[3, 65, 225]]⟩
  ]⟩,
  ⟨593, (exponentTree [0, 0, 0, 0, 4, 2, 13, 19, 6, 2, 33, 2, 13, 2, 19, 25, 11, 17, 9]), [
    ⟨858,5,fiveSeed66,[27, 39, 45, 65, 75, 117, 125, 135, 195, 225, 325, 351, 375, 585],[5, 15, 75, 975, 3375, 400275, 1040715, 2890875, 8672625],[[],[1, 9],[],[1, 3, 351, 1125]]⟩,
    ⟨1113,1,fiveSeed66,[27, 39, 45, 65, 75, 81, 117, 135],[5, 45, 593, 2025, 240165, 624429, 1734525, 5203575],[[],[],[],[1, 5, 65, 225]]⟩
  ]⟩,
  ⟨599, (exponentTree [0, 0, 0, 0, 4, 2, 13, 19, 6, 2, 33, 2, 13, 2, 19, 25, 11, 17, 9]), [
    ⟨846,5,fiveSeed66,[27, 39, 45, 65, 75, 117, 125, 135, 195, 225, 325, 351, 375],[5, 135, 975, 3375, 404325, 1051245, 2920125, 8760375],[[],[1, 9],[],[1, 3, 15, 351, 1125]]⟩,
    ⟨1092,1,fiveSeed66,[27, 39, 45, 65, 75, 81, 117, 135],[1, 5, 65, 599, 2025, 242595, 630747, 1752075, 5256225],[[],[],[],[9, 65, 225]]⟩
  ]⟩,
  ⟨601, (exponentTree [0, 0, 0, 0, 4, 2, 13, 19, 6, 2, 33, 2, 13, 2, 19, 25, 11, 17, 9]), [
    ⟨842,5,fiveSeed66,[27, 39, 45, 65, 75, 117, 125, 135, 195, 225, 325, 351, 375],[5, 1125, 3375, 405675, 1054755, 2929875, 8789625],[[],[1, 9],[],[375, 1125]]⟩,
    ⟨1086,1,fiveSeed66,[27, 39, 45, 65, 75, 81, 117, 135],[1, 3, 675, 2025, 243405, 632853, 1757925, 5273775],[[],[],[],[75, 225]]⟩
  ]⟩
]

set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
private theorem fiveGroup3_5_13_12_ok :
    fiveGroup3_5_13_12.all (checkFullFiveBucket [3, 5, 13]) = true := by decide +kernel

private def fiveGroup3_5_13_13 : List FullFiveBucket := [
  ⟨607, (exponentTree [0, 0, 0, 0, 4, 2, 13, 19, 6, 2, 33, 2, 13, 2, 19, 25, 11, 17, 9]), [
    ⟨830,5,fiveSeed66,[27, 39, 45, 65, 75, 117, 125, 135, 195, 225, 325, 351, 375],[5, 45, 1125, 3375, 409725, 1065285, 2959125, 8877375],[[],[1, 9],[],[15, 375, 1125]]⟩,
    ⟨1067,1,fiveSeed66,[27, 39, 45, 65, 75, 81, 117, 135],[1, 3, 27, 675, 2025, 245835, 639171, 1775475, 5326425],[[],[],[],[3, 75, 225]]⟩
  ]⟩,
  ⟨613, (exponentTree [0, 0, 0, 0, 4, 2, 13, 19, 6, 2, 33, 2, 13, 2, 19, 25, 11, 17, 9]), [
    ⟨819,5,fiveSeed66,[27, 39, 45, 65, 75, 117, 125, 135, 195, 225, 325, 351, 375],[5, 15, 75, 1125, 3375, 413775, 1075815, 2988375, 8965125],[[],[1, 9],[],[3, 27, 375, 1125]]⟩,
    ⟨1048,1,fiveSeed66,[27, 39, 45, 65, 75, 81, 117, 135],[13, 45, 675, 2025, 248265, 645489, 1793025, 5379075],[[],[],[],[81, 225]]⟩
  ]⟩,
  ⟨617, (exponentTree [0, 0, 0, 0, 4, 2, 13, 19, 6, 2, 33, 2, 13, 2, 19, 25, 11, 17, 9]), [
    ⟨812,5,fiveSeed66,[27, 39, 45, 65, 75, 117, 125, 135, 195, 225, 325, 351, 375],[125, 1125, 3375, 416475, 1082835, 3007875, 9023625],[[],[1, 9],[],[1, 39, 375, 1125]]⟩,
    ⟨1037,1,fiveSeed66,[27, 39, 45, 65, 75, 81, 117, 135],[1, 75, 675, 2025, 249885, 649701, 1804725, 5414175],[[],[],[],[3, 5, 75, 225]]⟩
  ]⟩,
  ⟨619, (exponentTree [0, 0, 0, 0, 4, 2, 13, 19, 6, 2, 33, 2, 13, 2, 19, 25, 11, 17, 9]), [
    ⟨809,5,fiveSeed66,[27, 39, 45, 65, 75, 117, 125, 135, 195, 225, 325, 351, 375],[5, 135, 1125, 3375, 417825, 1086345, 3017625, 9052875],[[],[1, 9],[],[45, 375, 1125]]⟩,
    ⟨1031,1,fiveSeed66,[27, 39, 45, 65, 75, 81, 117, 135],[1, 3, 81, 675, 2025, 250695, 651807, 1810575, 5431725],[[],[],[],[3, 81, 225]]⟩
  ]⟩,
  ⟨631, (exponentTree [0, 0, 0, 0, 4, 2, 13, 19, 6, 2, 33, 2, 13, 2, 19, 25, 11, 17, 9]), [
    ⟨789,5,fiveSeed66,[27, 39, 45, 65, 75, 117, 125, 135, 195, 225, 325, 351, 375],[5, 225, 1125, 3375, 425925, 1107405, 3076125, 9228375],[[],[1, 9],[],[75, 375, 1125]]⟩,
    ⟨1000,1,fiveSeed66,[27, 39, 45, 65, 75, 81, 117, 135],[1, 3, 135, 675, 2025, 255555, 664443, 1845675, 5537025],[[],[],[],[9, 81, 225]]⟩
  ]⟩,
  ⟨641, (exponentTree [0, 0, 0, 0, 4, 2, 13, 19, 6, 2, 33, 2, 13, 2, 19, 25, 11, 17, 9]), [
    ⟨774,5,fiveSeed66,[27, 39, 45, 65, 75, 117, 125, 135, 195, 225, 325, 351, 375],[5, 75, 225, 1125, 3375, 432675, 1124955, 3124875, 9374625],[[],[1, 9],[],[25, 75, 375, 1125]]⟩,
    ⟨975,1,fiveSeed66,[27, 39, 45, 65, 75, 81, 117, 135],[1, 3, 45, 135, 675, 2025, 259605, 674973, 1874925, 5624775],[[],[],[],[1, 13, 81, 225]]⟩
  ]⟩,
  ⟨643, (exponentTree [0, 0, 0, 0, 4, 2, 13, 19, 6, 2, 33, 2, 13, 2, 19, 25, 11, 17, 9]), [
    ⟨771,5,fiveSeed66,[27, 39, 45, 65, 75, 117, 125, 135, 195, 225, 325, 351, 375],[5, 15, 75, 225, 1125, 3375, 434025, 1128465, 3134625, 9403875],[[],[1, 9],[],[3, 27, 75, 375, 1125]]⟩,
    ⟨971,1,fiveSeed66,[27, 39, 45, 65, 75, 81, 117],[13, 45, 135, 675, 2025, 260415, 677079, 1880775, 5642325],[[],[],[],[15, 81, 225]]⟩
  ]⟩,
  ⟨647, (exponentTree [0, 0, 0, 0, 4, 2, 13, 19, 6, 2, 33, 2, 13, 2, 19, 25, 11, 17, 9]), [
    ⟨766,5,fiveSeed66,[27, 39, 45, 65, 75, 117, 125, 135, 195, 225, 325, 351, 375],[25, 325, 1125, 3375, 436725, 1135485, 3154125, 9462375],[[],[1, 9],[],[1, 39, 75, 375, 1125]]⟩,
    ⟨962,1,fiveSeed66,[27, 39, 45, 65, 75, 81, 117],[1, 15, 195, 675, 2025, 262035, 681291, 1892475, 5677425],[[],[],[],[1, 3, 13, 81, 225]]⟩
  ]⟩
]

set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
private theorem fiveGroup3_5_13_13_ok :
    fiveGroup3_5_13_13.all (checkFullFiveBucket [3, 5, 13]) = true := by decide +kernel

private def fiveGroup3_5_13_14 : List FullFiveBucket := [
  ⟨653, (exponentTree [0, 0, 0, 0, 4, 2, 13, 19, 6, 2, 33, 2, 13, 2, 19, 25, 11, 17, 9]), [
    ⟨757,5,fiveSeed66,[27, 39, 45, 65, 75, 117, 125, 135, 195, 225, 325, 351, 375],[5, 15, 4875, 440775, 1146015, 3183375, 9550125],[[],[1, 9],[],[5, 1625]]⟩,
    ⟨949,1,fiveSeed66,[27, 39, 45, 65, 75, 81, 117],[13, 2925, 264465, 687609, 1910025, 5730075],[[],[],[],[1, 325]]⟩
  ]⟩,
  ⟨659, (exponentTree [0, 0, 0, 0, 4, 2, 13, 19, 6, 2, 33, 2, 13, 2, 19, 25, 11, 17, 9]), [
    ⟨749,5,fiveSeed66,[27, 39, 45, 65, 75, 117, 125, 135, 195, 225, 325, 351, 375],[65, 4875, 444825, 1156545, 3212625, 9637875],[[],[1, 9],[],[5, 15, 1625]]⟩,
    ⟨936,1,fiveSeed66,[27, 39, 45, 65, 75, 81, 117],[1, 39, 2925, 266895, 693927, 1927575, 5782725],[[],[],[],[1, 3, 325]]⟩
  ]⟩,
  ⟨661, (exponentTree [0, 0, 0, 0, 4, 2, 13, 19, 6, 2, 33, 2, 13, 2, 19, 25, 11, 17, 9]), [
    ⟨747,5,fiveSeed66,[27, 39, 45, 65, 75, 117, 125, 135, 195, 225, 325, 351, 375],[5, 75, 4875, 446175, 1160055, 3222375, 9667125],[[],[1, 9],[],[25, 1625]]⟩,
    ⟨932,1,fiveSeed66,[27, 39, 45, 65, 75, 81, 117],[1, 3, 45, 2925, 267705, 696033, 1933425, 5800275],[[],[],[],[5, 325]]⟩
  ]⟩,
  ⟨673, (exponentTree [0, 0, 0, 0, 4, 2, 13, 19, 6, 2, 33, 2, 13, 2, 19, 25, 11, 17, 9]), [
    ⟨732,5,fiveSeed66,[27, 39, 45, 65, 75, 117, 125, 135, 195, 225, 325, 351, 375],[3, 5, 27, 135, 4875, 454275, 1181115, 3280875, 9842625],[[],[1, 9],[],[1, 9, 45, 1625]]⟩,
    ⟨910,1,fiveSeed66,[27, 39, 45, 65, 75, 81, 117],[9, 13, 81, 2925, 272565, 708669, 1968525, 5905575],[[],[],[],[3, 27, 81, 225]]⟩
  ]⟩,
  ⟨677, (exponentTree [0, 0, 0, 0, 4, 2, 13, 19, 6, 2, 33, 2, 13, 2, 19, 25, 11, 17, 9]), [
    ⟨727,5,fiveSeed66,[27, 39, 45, 65, 75, 117, 125, 135, 195, 225, 325, 351, 375],[5, 195, 4875, 456975, 1188135, 3300375, 9901125],[[],[1, 9],[],[65, 1625]]⟩,
    ⟨902,1,fiveSeed66,[27, 39, 45, 65, 75, 81, 117],[1, 3, 117, 2925, 274185, 712881, 1980225, 5940675],[[],[],[],[13, 325]]⟩
  ]⟩,
  ⟨683, (exponentTree [0, 0, 0, 0, 4, 2, 13, 19, 6, 2, 33, 2, 13, 2, 19, 25, 11, 17, 9]), [
    ⟨721,5,fiveSeed66,[27, 39, 45, 65, 75, 117, 125, 135, 195, 225, 325, 351, 375],[5, 15, 225, 4875, 461025, 1198665, 3329625, 9988875],[[],[1, 9],[],[5, 75, 1625]]⟩,
    ⟨892,1,fiveSeed66,[27, 39, 45, 65, 75, 81, 117],[13, 135, 2925, 276615, 719199, 1997775, 5993325],[[],[],[],[1, 15, 325]]⟩
  ]⟩,
  ⟨691, (exponentTree [0, 0, 0, 0, 4, 2, 13, 19, 6, 2, 33, 2, 13, 2, 19, 25, 11, 17, 9]), [
    ⟨712,5,fiveSeed66,[27, 39, 45, 65, 75, 117, 125, 135, 195, 225, 325, 351, 375],[5, 75, 225, 4875, 466425, 1212705, 3368625, 10105875],[[],[1, 9],[],[25, 75, 1625]]⟩,
    ⟨879,1,fiveSeed66,[27, 39, 45, 65, 75, 81, 117],[1, 3, 45, 135, 2925, 279855, 727623, 2021175, 6063525],[[],[],[],[5, 15, 325]]⟩
  ]⟩,
  ⟨701, (exponentTree [0, 0, 0, 0, 0, 2, 13, 19, 4, 2, 33, 2, 13, 2, 19, 25, 11, 17, 9]), [
    ⟨863,1,fiveSeed66,[27, 39, 45, 65, 75, 81, 117],[1, 3, 225, 2925, 283905, 738153, 2050425, 6151275],[[],[],[],[25, 325]]⟩
  ]⟩
]

set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
private theorem fiveGroup3_5_13_14_ok :
    fiveGroup3_5_13_14.all (checkFullFiveBucket [3, 5, 13]) = true := by decide +kernel

private def fiveGroup3_5_13_15 : List FullFiveBucket := [
  ⟨709, (exponentTree [0, 0, 0, 0, 0, 2, 13, 19, 4, 2, 33, 2, 13, 2, 19, 25, 11, 17, 9]), [
    ⟨851,1,fiveSeed66,[27, 39, 45, 65, 75, 81, 117],[1, 39, 225, 2925, 287145, 746577, 2073825, 6221475],[[],[],[],[3, 351]]⟩
  ]⟩,
  ⟨719, (exponentTree [0, 0, 0, 0, 0, 2, 13, 19, 4, 2, 33, 2, 13, 2, 19, 25, 11, 17, 9]), [
    ⟨837,1,fiveSeed66,[27, 39, 45, 65, 75, 81, 117],[1, 3, 81, 225, 2925, 291195, 757107, 2103075, 6309225],[[],[],[],[3, 5, 351]]⟩
  ]⟩,
  ⟨727, (exponentTree [0, 0, 0, 0, 0, 2, 13, 19, 4, 2, 33, 2, 13, 2, 19, 25, 11, 17, 9]), [
    ⟨826,1,fiveSeed66,[27, 39, 45, 65, 75, 81, 117],[1, 5, 15, 325, 2925, 294435, 765531, 2126475, 6379425],[[],[],[],[3, 9, 351]]⟩
  ]⟩,
  ⟨733, (exponentTree [0, 0, 0, 0, 0, 2, 13, 19, 4, 2, 33, 2, 13, 2, 19, 25, 11, 17, 9]), [
    ⟨819,1,fiveSeed66,[27, 39, 45, 65, 75, 81, 117],[9, 13, 351, 2925, 296865, 771849, 2144025, 6432075],[[],[],[],[15, 351]]⟩
  ]⟩,
  ⟨739, (exponentTree [0, 0, 0, 0, 0, 2, 13, 19, 4, 2, 33, 2, 13, 2, 19, 25, 11, 17, 9]), [
    ⟨811,1,fiveSeed66,[27, 39, 45, 65, 75, 81, 117],[1, 3, 45, 351, 2925, 299295, 778167, 2161575, 6484725],[[],[],[],[3, 15, 351]]⟩
  ]⟩,
  ⟨743, (exponentTree [0, 0, 0, 0, 0, 2, 13, 19, 4, 2, 33, 2, 13, 2, 19, 25, 11, 17, 9]), [
    ⟨807,1,fiveSeed66,[27, 39, 45, 65, 75, 81, 117],[13, 405, 2925, 300915, 782379, 2173275, 6519825],[[],[],[],[5, 15, 351]]⟩
  ]⟩,
  ⟨751, (exponentTree [0, 0, 0, 0, 0, 2, 13, 19, 4, 2, 33, 2, 13, 2, 19, 25, 11, 17, 9]), [
    ⟨797,1,fiveSeed66,[27, 39, 45, 65, 75, 81, 117],[1, 3, 45, 405, 2925, 304155, 790803, 2196675, 6590025],[[],[],[],[9, 15, 351]]⟩
  ]⟩,
  ⟨757, (exponentTree [0, 0, 0, 0, 0, 2, 13, 19, 4, 2, 33, 2, 13, 2, 19, 25, 11, 17, 9]), [
    ⟨791,1,fiveSeed66,[27, 39, 45, 65, 75, 81, 117],[1, 75, 405, 2925, 306585, 797121, 2214225, 6642675],[[],[],[],[27, 351]]⟩
  ]⟩
]

set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
private theorem fiveGroup3_5_13_15_ok :
    fiveGroup3_5_13_15.all (checkFullFiveBucket [3, 5, 13]) = true := by decide +kernel

private def fiveGroup3_5_13_16 : List FullFiveBucket := [
  ⟨761, (exponentTree [0, 0, 0, 0, 0, 2, 13, 19, 4, 2, 33, 2, 13, 2, 19, 25, 11, 17, 9]), [
    ⟨786,1,fiveSeed66,[27, 39, 45, 65, 75, 81, 117],[13, 81, 405, 2925, 308205, 801333, 2225925, 6677775],[[],[],[],[1, 3, 25, 351]]⟩
  ]⟩,
  ⟨769, (exponentTree [0, 0, 0, 0, 0, 2, 13, 19, 4, 2, 33, 2, 13, 2, 19, 25, 11, 17, 9]), [
    ⟨778,1,fiveSeed66,[27, 39, 45, 65, 75, 81, 117],[13, 117, 405, 2925, 311445, 809757, 2249325, 6747975],[[],[],[],[1, 5, 27, 351]]⟩
  ]⟩
]

set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
private theorem fiveGroup3_5_13_16_ok :
    fiveGroup3_5_13_16.all (checkFullFiveBucket [3, 5, 13]) = true := by decide +kernel

private def fiveGroup3_5_13 : List FullFiveBucket := fiveGroup3_5_13_0 ++ fiveGroup3_5_13_1 ++ fiveGroup3_5_13_2 ++ fiveGroup3_5_13_3 ++ fiveGroup3_5_13_4 ++ fiveGroup3_5_13_5 ++ fiveGroup3_5_13_6 ++ fiveGroup3_5_13_7 ++ fiveGroup3_5_13_8 ++ fiveGroup3_5_13_9 ++ fiveGroup3_5_13_10 ++ fiveGroup3_5_13_11 ++ fiveGroup3_5_13_12 ++ fiveGroup3_5_13_13 ++ fiveGroup3_5_13_14 ++ fiveGroup3_5_13_15 ++ fiveGroup3_5_13_16
private theorem fiveGroup3_5_13_ok : fiveGroup3_5_13.all (checkFullFiveBucket [3, 5, 13]) = true := by
  simp [fiveGroup3_5_13, List.all_append, fiveGroup3_5_13_0_ok, fiveGroup3_5_13_1_ok, fiveGroup3_5_13_2_ok, fiveGroup3_5_13_3_ok, fiveGroup3_5_13_4_ok, fiveGroup3_5_13_5_ok, fiveGroup3_5_13_6_ok, fiveGroup3_5_13_7_ok, fiveGroup3_5_13_8_ok, fiveGroup3_5_13_9_ok, fiveGroup3_5_13_10_ok, fiveGroup3_5_13_11_ok, fiveGroup3_5_13_12_ok, fiveGroup3_5_13_13_ok, fiveGroup3_5_13_14_ok, fiveGroup3_5_13_15_ok, fiveGroup3_5_13_16_ok]
set_option maxRecDepth 12000 in
private theorem fiveGroup3_5_13_seg0 : FourthPrimeBlock 14 173 fiveGroup3_5_13 := by
  unfold FourthPrimeBlock
  decide +kernel
set_option maxRecDepth 12000 in
private theorem fiveGroup3_5_13_seg1 : FourthPrimeBlock 174 333 fiveGroup3_5_13 := by
  unfold FourthPrimeBlock
  decide +kernel
set_option maxRecDepth 12000 in
private theorem fiveGroup3_5_13_seg2 : FourthPrimeBlock 334 493 fiveGroup3_5_13 := by
  unfold FourthPrimeBlock
  decide +kernel
set_option maxRecDepth 12000 in
private theorem fiveGroup3_5_13_seg3 : FourthPrimeBlock 494 653 fiveGroup3_5_13 := by
  unfold FourthPrimeBlock
  decide +kernel
set_option maxRecDepth 12000 in
private theorem fiveGroup3_5_13_seg4 : FourthPrimeBlock 654 772 fiveGroup3_5_13 := by
  unfold FourthPrimeBlock
  decide +kernel
private theorem fiveGroup3_5_13_covers : CoversFourthPrimes 13 772 fiveGroup3_5_13 := by
  intro p pLo pPrime
  by_cases here0 : p.val ≤ 173
  · exact fourthBlock_mem fiveGroup3_5_13_seg0 (by omega) here0 pPrime
  by_cases here1 : p.val ≤ 333
  · exact fourthBlock_mem fiveGroup3_5_13_seg1 (by omega) here1 pPrime
  by_cases here2 : p.val ≤ 493
  · exact fourthBlock_mem fiveGroup3_5_13_seg2 (by omega) here2 pPrime
  by_cases here3 : p.val ≤ 653
  · exact fourthBlock_mem fiveGroup3_5_13_seg3 (by omega) here3 pPrime
  exact fourthBlock_mem fiveGroup3_5_13_seg4 (by omega) (by omega) pPrime

set_option maxRecDepth 6000 in
private theorem fiveGroup3_5_17_bound :
    checkFourthTree [3, 5, 17] 510 ((exponentTree [0])) = true := by decide +kernel

private def fiveGroup3_5_17_0 : List FullFiveBucket := [
  ⟨19, (exponentTree [0, 4, 6, 2, 15, 2, 13, 2, 19, 11, 8, 10, 2, 15, 2, 13, 2, 33, 25, 2, 11, 17, 9]), [
    ⟨35,3,fiveSeed67,[19],[5, 17, 19, 765, 1615, 4845],[[],[],[5, 19],[1, 9, 17]]⟩,
    ⟨538,3,fiveSeed68,[19, 25, 45, 51, 57, 75, 85, 95, 153, 171, 225],[1, 15, 765, 3825, 4275, 4845, 8075, 14535],[[],[],[],[]]⟩,
    ⟨323,3,fiveSeed68,[19, 27, 45, 51, 57, 85, 95, 135],[1, 3, 27, 95, 2295, 4845, 14535],[[],[],[5, 19],[27]]⟩,
    ⟨968,3,fiveSeed68,[19, 27, 45, 51, 57, 81, 85, 95, 135, 153, 171, 255, 285],[1, 57, 323, 6885, 14535, 43605],[[],[],[],[]]⟩
  ]⟩,
  ⟨23, (exponentTree [0, 4, 6, 8, 10, 2, 15, 2, 27, 13, 19, 11, 12, 2, 11, 17, 9]), [
    ⟨26,3,fiveSeed67,[23],[1, 3, 207, 765, 1955, 5865],[[],[],[1, 23],[1, 15, 17]]⟩,
    ⟨191,3,fiveSeed67,[23, 25, 45, 51, 69, 75],[1, 25, 1725, 3825, 5175, 5865, 9775, 17595],[[],[],[1, 23],[3, 5, 25]]⟩,
    ⟨1495,5,fiveSeed67,[23, 25, 45, 51, 69, 75, 85, 115, 125, 153, 207, 225, 255, 345, 375, 391, 425, 575, 765],[1, 9, 125, 5175, 19125, 48875, 146625],[[],[1, 9],[],[1, 3, 51]]⟩,
    ⟨1437,1,fiveSeed67,[23, 25, 45, 51, 69, 75, 85, 115, 125, 153],[5, 207, 2125, 87975, 325125, 830875, 2492625],[[],[],[3, 5],[]]⟩,
    ⟨3519,5,fiveSeed67,[23, 27, 45, 51, 69, 85, 115, 135, 153, 207, 255, 345, 391, 459, 621, 765, 1035, 1173, 1955, 2295],[5, 9, 621, 2295, 5865, 17595],[[5],[],[1, 3, 9, 27],[1, 3, 51]]⟩
  ]⟩,
  ⟨29, (exponentTree [0, 4, 6, 2, 11, 17, 9]), [
    ⟨152,9,fiveSeed69,[45, 51, 85, 87, 145, 153, 255],[1, 3, 9, 15, 435, 765, 2465, 7395],[[],[1, 17],[3, 9, 15, 45],[9, 15, 17, 85]]⟩,
    ⟨104,1,fiveSeed70,[27],[5, 9, 261, 1479, 2465, 3915, 4437, 7395, 13311],[[1],[],[3, 5],[5, 9]]⟩
  ]⟩,
  ⟨31, (exponentTree [0, 4, 6, 2, 11, 17, 9]), [
    ⟨113,5,fiveSeed71,[45, 51, 85, 93],[1, 5, 17, 527, 765, 2635, 7905],[[],[1, 9],[9, 31],[9, 15, 51]]⟩,
    ⟨84,1,fiveSeed70,[27],[15, 279, 1581, 2635, 4185, 4743, 7905, 14229],[[1],[],[3, 5],[15]]⟩
  ]⟩,
  ⟨37, (exponentTree [0, 4, 6, 8, 2, 13, 2, 19, 2, 25, 11, 17, 9]), [
    ⟨70,5,fiveSeed72,[51, 85],[1, 5, 17, 153, 629, 765, 3145, 9435],[[],[1, 9],[3, 37],[5, 85]]⟩,
    ⟨58,1,fiveSeed68,[],[1, 17, 333, 1887, 3145, 4995, 5661, 9435, 16983],[[1],[],[3, 5],[1, 17]]⟩,
    ⟨2294,1,fiveSeed73,[25, 27, 37, 45, 51, 75, 85, 111, 135, 153, 185, 225],[1, 17, 925, 5661, 16983, 47175, 141525],[[],[],[],[1, 17]]⟩
  ]⟩,
  ⟨41, (exponentTree [0, 4, 6, 8, 10, 2, 15, 13, 2, 19, 2, 25, 11, 17, 9]), [
    ⟨59,9,fiveSeed74,[85, 123],[1, 3, 17, 255, 697, 765, 3485, 10455],[[],[1, 17],[3, 9, 15, 45],[1, 9, 17, 153]]⟩,
    ⟨50,1,fiveSeed75,[],[5, 27, 153, 2295, 3485, 5535, 6273, 10455, 18819],[[1],[],[3, 5],[3, 17]]⟩,
    ⟨318,1,fiveSeed73,[25, 27, 41, 45],[3, 17, 1025, 6273, 18819, 52275, 156825],[[],[],[],[3, 17]]⟩,
    ⟨3689,1,fiveSeed73,[25, 27, 41, 45, 51, 75, 85, 123, 135, 153, 205, 225, 255, 289, 369],[3, 5, 51, 289, 17425, 106641, 319923, 888675, 2666025],[[],[],[3, 5],[]]⟩
  ]⟩,
  ⟨43, (exponentTree [0, 4, 6, 8, 2, 19, 2, 25, 11, 17, 9]), [
    ⟨55,9,fiveSeed76,[51, 85, 129],[1, 3, 17, 51, 255, 731, 765, 3655, 10965],[[],[1, 17],[3, 9, 15, 45],[1, 3, 15, 17, 153]]⟩,
    ⟨47,1,fiveSeed77,[],[51, 255, 2295, 3655, 5805, 6579, 10965, 19737],[[1],[],[3, 5],[1, 3, 17]]⟩,
    ⟨1193,1,fiveSeed73,[25, 27, 43, 45, 51, 75, 85, 129, 135],[1, 3, 17, 1075, 6579, 19737, 54825, 164475],[[],[],[3, 5],[1, 3, 17]]⟩
  ]⟩,
  ⟨47, (exponentTree [0, 4, 0, 6, 8, 2, 15, 2, 27, 2, 13, 19, 2, 25, 11, 17, 9]), [
    ⟨50,9,fiveSeed78,[51, 85],[1, 5, 423, 765, 799, 3995, 11985],[[],[1, 17],[1, 9, 15, 47],[3, 51, 153]]⟩,
    ⟨349,1,fiveSeed73,[25, 27, 45, 47],[1, 5, 17, 1175, 7191, 21573, 59925, 179775],[[],[],[3, 5],[1, 5, 17]]⟩,
    ⟨2853,1,fiveSeed73,[25, 27, 45, 47, 51, 75, 85, 125, 135, 141, 153, 225, 235, 255],[5, 27, 85, 5875, 35955, 107865, 299625, 898875],[[],[],[],[]]⟩
  ]⟩
]

set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
private theorem fiveGroup3_5_17_0_ok :
    fiveGroup3_5_17_0.all (checkFullFiveBucket [3, 5, 17]) = true := by decide +kernel

private def fiveGroup3_5_17_1 : List FullFiveBucket := [
  ⟨53, (exponentTree [0, 0, 0, 4, 6, 2, 13, 19, 8, 2, 13, 2, 33, 2, 19, 25, 11, 17, 9]), [
    ⟨188,1,fiveSeed73,[25, 27, 45],[1, 25, 1325, 8109, 24327, 67575, 202725],[[],[],[3, 5],[1, 25]]⟩,
    ⟨1325,5,fiveSeed73,[25, 27, 45, 51, 53, 75, 85, 125, 135, 153, 159, 225, 255, 265, 375, 425, 459, 477],[5, 125, 6625, 40545, 121635, 337875, 1013625],[[],[1, 9],[],[5, 125]]⟩,
    ⟨2050,1,fiveSeed73,[25, 27, 45, 51, 53, 75, 81, 85, 135, 153, 159, 225],[1, 3, 75, 3975, 24327, 72981, 202725, 608175],[[],[],[],[1, 25]]⟩
  ]⟩,
  ⟨59, (exponentTree [0, 0, 0, 4, 6, 8, 10, 2, 21, 2, 15, 2, 35, 27, 13, 19, 12, 2, 13, 2, 33, 2, 19, 25, 11, 17, 9]), [
    ⟨137,1,fiveSeed73,[25, 27],[1, 3, 25, 1475, 9027, 27081, 75225, 225675],[[],[],[3, 5],[1, 3, 25]]⟩,
    ⟨369,5,fiveSeed73,[25, 27, 45, 51, 59, 75, 85, 125, 135, 153, 177],[1, 9, 135, 7375, 45135, 135405, 376125, 1128375],[[],[1, 9],[],[1, 9, 135]]⟩,
    ⟨1186,1,fiveSeed73,[25, 27, 45, 51, 59, 75, 85, 125, 135],[3, 5, 27, 177, 2295, 125375, 767295, 2301885, 6394125, 19182375],[[],[],[3, 5],[1, 3, 25]]⟩,
    ⟨18898,1,fiveSeed73,[25, 27, 45, 51, 59, 75, 85, 125, 135, 153, 177, 225, 255, 289, 295, 375, 425, 459, 531, 625, 675, 765, 867, 885, 1003, 1125],[59, 1003, 11475, 626875, 3836475, 11509425, 31970625, 95911875],[[],[],[],[]]⟩,
    ⟨410,1,fiveSeed73,[25, 27, 45, 51, 59],[3, 85, 4425, 27081, 81243, 225675, 677025],[[],[],[],[1, 3, 25]]⟩
  ]⟩,
  ⟨61, (exponentTree [0, 0, 0, 4, 6, 8, 10, 12, 14, 2, 21, 15, 35, 27, 13, 19, 16, 18, 2, 21, 2, 15, 13, 20, 2, 41, 2, 13, 33, 2, 19, 25, 11, 17, 9]), [
    ⟨128,1,fiveSeed73,[25, 27],[3, 27, 1525, 9333, 27999, 77775, 233325],[[],[],[3, 5],[3, 27]]⟩,
    ⟨305,5,fiveSeed73,[25, 27, 45, 51, 61, 75, 85, 125, 135, 153],[15, 135, 7625, 46665, 139995, 388875, 1166625],[[],[1, 9],[],[15, 135]]⟩,
    ⟨710,1,fiveSeed73,[25, 27, 45, 51, 61, 75, 85],[3, 5, 289, 2295, 129625, 793305, 2379915, 6610875, 19832625],[[],[],[3, 5],[3, 27]]⟩,
    ⟨7864,1,fiveSeed73,[25, 27, 45, 51, 61, 75, 85, 125, 135, 153, 183, 225, 255, 289, 305, 375, 425, 459, 549, 625],[15, 27, 1445, 11475, 648125, 3966525, 11899575, 33054375, 99163125],[[],[],[3, 5],[3, 27]]⟩,
    ⟨13175,5,fiveSeed73,[25, 27, 45, 51, 61, 75, 85, 125, 135, 153, 183, 225, 255, 289, 305, 375, 425, 459, 549, 625, 675, 765, 867, 915, 1037, 1125, 1275, 1445, 1525, 1647, 1875, 2125, 2295, 2601, 2745, 3111, 3125],[27, 183, 7225, 57375, 3240625, 19832625, 59497875, 165271875, 495815625],[[],[1, 9],[1, 3, 9, 27],[]]⟩,
    ⟨93635,5,fiveSeed73,[25, 27, 45, 51, 61, 75, 85, 125, 135, 153, 183, 225, 255, 289, 305, 375, 425, 459, 549, 625, 675, 765, 867, 915, 1037, 1125, 1275, 1445, 1525, 1647, 1875, 2125, 2295, 2601, 2745, 3111, 3125, 3375, 3721, 3825, 4335, 4575, 5185, 5625, 6375, 7225, 7625, 7803, 8235, 9333, 9375, 10625, 11163, 11475, 13005, 13725, 15555, 16875, 17629, 18605],[1, 3, 9, 27, 1445, 11475, 440725, 3499875, 197678125, 1209790125, 3629370375, 10081584375, 30244753125],[[],[1, 9],[],[15, 135]]⟩,
    ⟨333,1,fiveSeed73,[25, 27, 45, 51],[1, 5, 85, 4575, 27999, 83997, 233325, 699975],[[],[],[],[3, 27]]⟩,
    ⟨77944,1,fiveSeed73,[25, 27, 45, 51, 61, 75, 81, 85, 135, 153, 183, 225, 255, 289, 305, 405, 425, 459, 549, 675, 765, 867, 915, 1037, 1275, 1377, 1445, 1525, 1647, 2025, 2295, 2601, 2745, 3111, 3825, 4335, 4575],[3, 27, 1525, 77775, 475983, 1427949, 3966525, 11899575],[[],[],[],[]]⟩,
    ⟨3911,1,fiveSeed73,[25, 27, 45, 51, 61, 75, 81, 85, 135, 153, 183, 225, 243, 255, 305],[1, 3, 15, 255, 13725, 83997, 251991, 699975, 2099925],[[],[],[],[3, 27]]⟩
  ]⟩,
  ⟨67, (exponentTree [0, 0, 0, 4, 6, 8, 2, 13, 33, 2, 19, 25, 11, 17, 9]), [
    ⟨770,5,fiveSeed73,[25, 27, 45, 51, 67, 75, 85, 135, 153, 201, 225, 255, 335, 425],[1, 5, 17, 459, 11475, 30753, 85425, 256275],[[],[1, 9],[1, 3, 9, 27],[3, 9, 153]]⟩,
    ⟨969,1,fiveSeed73,[25, 27, 45, 51, 67, 75, 81, 85],[1, 75, 1377, 34425, 92259, 256275, 768825],[[],[],[3, 5],[1, 5, 27]]⟩,
    ⟨2671,1,fiveSeed73,[25, 27, 45, 51, 67, 75, 81, 85, 135, 153, 201, 225, 243],[1, 3, 225, 4131, 103275, 276777, 768825, 2306475],[[1],[],[],[1, 5, 27]]⟩
  ]⟩,
  ⟨71, (exponentTree [0, 0, 0, 4, 6, 8, 2, 13, 33, 2, 19, 25, 11, 17, 9]), [
    ⟨465,5,fiveSeed73,[25, 27, 45, 51, 71, 75, 85, 135, 153, 213, 225, 255],[1, 45, 85, 1065, 11475, 32589, 90525, 271575],[[],[1, 9],[1, 3, 9, 27],[5, 17, 153]]⟩,
    ⟨530,1,fiveSeed73,[25, 27, 45, 51, 71, 75],[45, 355, 3195, 34425, 97767, 271575, 814725],[[],[],[3, 5],[3, 5, 27]]⟩,
    ⟨815,1,fiveSeed73,[25, 27, 45, 51, 71, 75, 81],[1, 135, 1065, 9585, 103275, 293301, 814725, 2444175],[[1],[],[],[3, 5, 27]]⟩
  ]⟩,
  ⟨73, (exponentTree [0, 0, 0, 4, 6, 8, 2, 13, 33, 2, 19, 25, 11, 17, 9]), [
    ⟨393,5,fiveSeed73,[25, 27, 45, 51, 73, 75, 85, 135, 153, 219, 225],[1, 5, 17, 255, 1275, 11475, 33507, 93075, 279225],[[],[1, 9],[1, 3, 9, 27],[27, 153]]⟩,
    ⟨439,1,fiveSeed73,[25, 27, 45, 51, 73],[1, 75, 765, 3825, 34425, 100521, 279225, 837675],[[],[],[3, 5],[9, 27]]⟩,
    ⟨618,1,fiveSeed73,[25, 27, 45, 51, 73, 75],[1, 3, 225, 2295, 11475, 103275, 301563, 837675, 2513025],[[1],[],[],[9, 27]]⟩
  ]⟩,
  ⟨79, (exponentTree [0, 0, 0, 4, 6, 8, 10, 12, 2, 15, 2, 21, 2, 49, 41, 13, 33, 14, 2, 27, 2, 13, 2, 33, 19, 25, 11, 17, 9]), [
    ⟨278,5,fiveSeed73,[25, 27, 45, 51, 75, 79, 85, 135, 153],[1, 9, 27, 1975, 12087, 36261, 100725, 302175],[[],[1, 9],[1, 3, 9, 27],[15, 27, 153]]⟩,
    ⟨300,1,fiveSeed73,[25, 27, 45, 51],[1, 5, 27, 85, 5925, 36261, 108783, 302175, 906525],[[],[],[3, 5],[3, 9, 27]]⟩,
    ⟨374,1,fiveSeed73,[25, 27, 45, 51, 75],[15, 85, 255, 17775, 108783, 326349, 906525, 2719575],[[1],[],[],[3, 9, 27]]⟩,
    ⟨1725,1,fiveSeed73,[25, 27, 45, 51, 75, 79, 81, 85, 135, 153, 225],[1, 5, 27, 85, 5925, 302175, 1849311, 5547933, 15410925, 46232775],[[],[],[3, 5],[3, 9, 27]]⟩,
    ⟨35457,1,fiveSeed73,[25, 27, 45, 51, 75, 79, 81, 85, 135, 153, 225, 237, 243, 255, 289, 395, 405, 425, 459, 675, 711, 729, 765, 867, 1185, 1215, 1275, 1343, 1377, 1445, 1975, 2025],[15, 51, 289, 17775, 906525, 5547933, 16643799, 46232775, 138698325],[[],[],[],[]]⟩,
    ⟨2732,1,fiveSeed73,[25, 27, 45, 51, 75, 79, 81, 85, 125, 135, 153, 225, 237],[3, 5, 125, 459, 29625, 181305, 543915, 1510875, 4532625],[[],[],[],[3, 9, 27]]⟩
  ]⟩,
  ⟨83, (exponentTree [0, 0, 0, 4, 6, 8, 10, 12, 14, 16, 2, 15, 21, 18, 20, 2, 65, 2, 15, 21, 57, 49, 41, 13, 33, 22, 2, 27, 2, 13, 2, 33, 19, 25, 11, 17, 9]), [
    ⟨237,5,fiveSeed73,[25, 27, 45, 51, 75, 83, 85, 135, 153],[3, 9, 27, 2075, 12699, 38097, 105825, 317475],[[],[1, 9],[1, 3, 9, 27],[1, 51, 153]]⟩,
    ⟨253,1,fiveSeed73,[25, 27, 45],[3, 9, 27, 85, 6225, 38097, 114291, 317475, 952425],[[],[],[3, 5],[5, 9, 27]]⟩,
    ⟨304,1,fiveSeed73,[25, 27, 45, 51],[1, 5, 27, 85, 255, 18675, 114291, 342873, 952425, 2857275],[[1],[],[],[5, 9, 27]]⟩,
    ⟨835,1,fiveSeed73,[25, 27, 45, 51, 75, 81, 83],[3, 9, 27, 85, 6225, 317475, 1942947, 5828841, 16191225, 48573675],[[],[],[3, 5],[5, 9, 27]]⟩,
    ⟨3545,1,fiveSeed73,[25, 27, 45, 51, 75, 81, 83, 85, 135, 153, 225, 243, 249, 255, 289],[1, 83, 289, 18675, 952425, 5828841, 17486523, 48573675, 145721025],[[],[],[3, 5],[5, 9, 27]]⟩,
    ⟨5534,1,fiveSeed73,[25, 27, 45, 51, 75, 81, 83, 85, 135, 153, 225, 243, 249, 255, 289, 405, 415],[1, 3, 249, 867, 56025, 2857275, 17486523, 52459569, 145721025, 437163075],[[],[],[],[5, 9, 27]]⟩,
    ⟨8176,1,fiveSeed73,[25, 27, 45, 51, 75, 81, 83, 85, 135, 153, 225, 243, 249, 255, 289, 405, 415, 425, 459, 675],[1, 83, 289, 18675, 952425, 48573675, 297270891, 891812673, 2477257425, 7431772275],[[],[],[3, 5],[]]⟩,
    ⟨35370,1,fiveSeed73,[25, 27, 45, 51, 75, 81, 83, 85, 135, 153, 225, 243, 249, 255, 289, 405, 415, 425, 459, 675, 729, 747, 765, 867, 1215, 1245, 1275, 1377, 1411, 1445, 2025, 2075],[1, 3, 9, 747, 2601, 168075, 8571825, 52459569, 157378707, 437163075, 1311489225],[[1],[],[],[5, 9, 27]]⟩,
    ⟨48341,1,fiveSeed73,[25, 27, 45, 51, 75, 81, 83, 85, 135, 153, 225, 243, 249, 255, 289, 405, 415, 425, 459, 675, 729, 747, 765, 867, 1215, 1245, 1275, 1377, 1411, 1445, 2025, 2075, 2187, 2241, 2295],[1, 3, 249, 867, 56025, 2857275, 145721025, 891812673, 2675438019, 7431772275, 22295316825],[[],[],[3, 5],[]]⟩,
    ⟨1017,1,fiveSeed73,[25, 27, 45, 51, 75, 81, 83, 85, 125],[1, 9, 153, 459, 31125, 190485, 571455, 1587375, 4762125],[[],[],[],[5, 9, 27]]⟩
  ]⟩
]

set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
private theorem fiveGroup3_5_17_1_ok :
    fiveGroup3_5_17_1.all (checkFullFiveBucket [3, 5, 17]) = true := by decide +kernel

private def fiveGroup3_5_17_2 : List FullFiveBucket := [
  ⟨89, (exponentTree [0, 0, 0, 4, 6, 8, 2, 13, 2, 33, 19, 25, 11, 17, 9]), [
    ⟨199,5,fiveSeed73,[25, 27, 45, 51, 75, 85, 89, 135],[15, 27, 2225, 13617, 40851, 113475, 340425],[[],[1, 9],[1, 3, 9, 27],[1, 15, 51, 153]]⟩,
    ⟨1547,1,fiveSeed73,[25, 27, 45, 51, 75, 81, 85, 89, 135, 153],[17, 27, 89, 6675, 40851, 122553, 340425, 1021275],[[1],[],[3, 5],[17, 27]]⟩,
    ⟨4895,5,fiveSeed73,[25, 27, 45, 51, 75, 81, 85, 89, 125, 135, 153, 225, 255, 267, 375, 405, 425, 445, 459, 675, 765, 801, 1125, 1275, 1335, 1377, 1513],[3, 5, 45, 153, 459, 33375, 204255, 612765, 1702125, 5106375],[[],[1, 9],[],[1, 15, 51, 153]]⟩
  ]⟩,
  ⟨97, (exponentTree [0, 0, 0, 4, 6, 8, 2, 13, 10, 2, 15, 2, 27, 2, 41, 2, 13, 33, 19, 25, 11, 17, 9]), [
    ⟨167,5,fiveSeed73,[25, 27, 45, 51, 75, 85, 97],[1, 45, 2425, 14841, 44523, 123675, 371025],[[],[1, 9],[1, 3, 9, 27],[15, 225]]⟩,
    ⟨632,1,fiveSeed73,[25, 27, 45, 51, 75, 81],[1, 9, 135, 7275, 44523, 133569, 371025, 1113075],[[1],[],[3, 5],[3, 45]]⟩,
    ⟨876,5,fiveSeed73,[25, 27, 45, 51, 75, 81, 85, 97, 125, 135, 153, 225, 255, 291, 375, 405],[5, 45, 675, 36375, 222615, 667845, 1855125, 5565375],[[],[1, 9],[],[15, 225]]⟩,
    ⟨10249,1,fiveSeed73,[25, 27, 45, 51, 75, 81, 85, 97, 125, 135, 153, 225, 243, 255, 291, 375, 405, 425, 459, 485, 675, 765],[1, 5, 51, 2125, 109125, 667845, 2003535, 5565375, 16696125],[[],[],[],[]]⟩
  ]⟩,
  ⟨101, (exponentTree [0, 0, 0, 4, 6, 8, 2, 13, 10, 2, 27, 2, 41, 2, 13, 33, 19, 25, 11, 17, 9]), [
    ⟨157,5,fiveSeed73,[25, 27, 45, 51, 75, 85, 101],[3, 45, 2525, 15453, 46359, 128775, 386325],[[],[1, 9],[1, 3, 9, 27],[25, 225]]⟩,
    ⟨501,1,fiveSeed73,[25, 27, 45, 51, 75],[1, 15, 135, 7575, 46359, 139077, 386325, 1158975],[[1],[],[3, 5],[5, 45]]⟩,
    ⟨644,5,fiveSeed73,[25, 27, 45, 51, 75, 81, 85, 101, 125, 135, 153, 225, 255, 303],[5, 75, 675, 37875, 231795, 695385, 1931625, 5794875],[[],[1, 9],[],[25, 225]]⟩,
    ⟨2477,1,fiveSeed73,[25, 27, 45, 51, 75, 81, 85, 101, 125, 135, 153, 225, 243],[3, 9, 135, 2125, 113625, 695385, 2086155, 5794875, 17384625],[[],[],[],[5, 45]]⟩
  ]⟩,
  ⟨103, (exponentTree [0, 0, 0, 4, 6, 8, 10, 2, 21, 2, 27, 13, 12, 2, 27, 2, 41, 2, 13, 33, 19, 25, 11, 17, 9]), [
    ⟨152,5,fiveSeed73,[25, 27, 45, 51, 75, 85, 103],[1, 3, 45, 2575, 15759, 47277, 131325, 393975],[[],[1, 9],[1, 3, 9, 27],[255]]⟩,
    ⟨457,1,fiveSeed73,[25, 27, 45, 51, 75],[1, 153, 7725, 47277, 141831, 393975, 1181925],[[1],[],[3, 5],[51]]⟩,
    ⟨572,5,fiveSeed73,[25, 27, 45, 51, 75, 81, 85, 103, 125, 135, 153, 225, 255, 309],[5, 765, 38625, 236385, 709155, 1969875, 5909625],[[],[1, 9],[],[255]]⟩,
    ⟨11589,1,fiveSeed73,[25, 27, 45, 51, 75, 81, 85, 103, 125, 135, 153, 225, 255, 289, 309, 375, 405, 425, 459, 515, 675, 765, 867],[9, 15, 103, 13005, 656625, 4018545, 12055635, 33487875, 100463625],[[],[],[],[51]]⟩,
    ⟨1673,1,fiveSeed73,[25, 27, 45, 51, 75, 81, 85, 103, 125, 135, 153],[5, 17, 2295, 115875, 709155, 2127465, 5909625, 17728875],[[],[],[],[51]]⟩
  ]⟩,
  ⟨107, (exponentTree [0, 0, 0, 4, 6, 8, 10, 2, 27, 13, 12, 2, 27, 14, 2, 49, 2, 27, 41, 2, 13, 33, 19, 25, 11, 17, 9]), [
    ⟨144,5,fiveSeed73,[25, 27, 45, 51, 75, 85, 107],[51, 2675, 16371, 49113, 136425, 409275],[[],[1, 9],[1, 3, 9, 27],[1, 9, 255]]⟩,
    ⟨391,1,fiveSeed73,[25, 27, 45, 51, 75],[25, 135, 8025, 49113, 147339, 409275, 1227825],[[1],[],[3, 5],[3, 5, 45]]⟩,
    ⟨473,5,fiveSeed73,[25, 27, 45, 51, 75, 81, 85, 107, 125, 135, 153, 225, 255],[3, 5, 27, 765, 40125, 245565, 736695, 2046375, 6139125],[[],[1, 9],[],[1, 9, 255]]⟩,
    ⟨4014,1,fiveSeed73,[25, 27, 45, 51, 75, 81, 85, 107, 125, 135, 153, 225, 255, 289, 321],[3, 9, 255, 13375, 682125, 4174605, 12523815, 34788375, 104365125],[[],[],[3, 5],[3, 5, 45]]⟩,
    ⟨1037,1,fiveSeed73,[25, 27, 45, 51, 75, 81, 85, 107],[5, 107, 2295, 120375, 736695, 2210085, 6139125, 18417375],[[],[],[],[3, 5, 45]]⟩,
    ⟨20408,1,fiveSeed73,[25, 27, 45, 51, 75, 81, 85, 107, 125, 135, 153, 225, 243, 255, 321, 375, 405, 425, 459, 535, 675, 729, 765, 963, 1125, 1215, 1275],[1, 15, 321, 6885, 361125, 2210085, 6630255, 18417375, 55252125],[[],[],[],[3, 5, 45]]⟩
  ]⟩,
  ⟨109, (exponentTree [0, 0, 0, 4, 6, 8, 10, 2, 27, 13, 12, 2, 27, 14, 16, 2, 15, 2, 57, 49, 2, 27, 41, 2, 13, 33, 19, 25, 11, 17, 9]), [
    ⟨140,5,fiveSeed73,[25, 27, 45, 51, 75, 85, 109],[1, 51, 2725, 16677, 50031, 138975, 416925],[[],[1, 9],[1, 3, 9, 27],[15, 255]]⟩,
    ⟨366,1,fiveSeed73,[25, 27, 45, 51],[1, 9, 153, 8175, 50031, 150093, 416925, 1250775],[[1],[],[3, 5],[3, 51]]⟩,
    ⟨437,5,fiveSeed73,[25, 27, 45, 51, 75, 81, 85, 109, 125, 135, 153, 225],[5, 45, 765, 40875, 250155, 750465, 2084625, 6253875],[[],[1, 9],[],[15, 255]]⟩,
    ⟨2368,1,fiveSeed73,[25, 27, 45, 51, 75, 81, 85, 109, 125, 135, 153, 225, 255],[17, 255, 13625, 694875, 4252635, 12757905, 35438625, 106315875],[[],[],[3, 5],[3, 51]]⟩,
    ⟨879,1,fiveSeed73,[25, 27, 45, 51, 75, 81, 85, 109],[1, 3, 153, 2295, 122625, 750465, 2251395, 6253875, 18761625],[[],[],[],[3, 51]]⟩,
    ⟨4503,1,fiveSeed73,[25, 27, 45, 51, 75, 81, 85, 109, 125, 135, 153, 225, 243, 255, 327, 375],[1, 3, 9, 459, 6885, 367875, 2251395, 6754185, 18761625, 56284875],[[],[],[],[3, 51]]⟩,
    ⟨750464,1,fiveSeed73,[25, 27, 45, 51, 75, 81, 85, 109, 125, 135, 153, 225, 243, 255, 327, 375, 405, 425, 459, 545, 675, 729, 765, 981, 1125, 1215, 1275, 1377, 1635, 1853, 2025, 2125, 2187, 2295, 2725, 2943, 3375, 3645, 3825, 4131, 4905, 5559, 6075, 6375, 6885, 8175, 8829, 9265, 10125, 10935, 11475, 12393, 13625, 14715, 16677, 18225, 19125, 20655, 24525, 26487, 27795, 30375, 34425],[1, 3, 9, 27, 1377, 20655, 1103625, 6754185, 20262555, 56284875, 168854625],[[],[],[],[]]⟩
  ]⟩,
  ⟨113, (exponentTree [0, 0, 0, 4, 6, 8, 10, 2, 27, 13, 12, 14, 16, 2, 15, 2, 43, 35, 27, 18, 2, 27, 41, 2, 13, 33, 19, 25, 11, 17, 9]), [
    ⟨134,5,fiveSeed73,[25, 27, 45, 51, 75, 85],[3, 51, 2825, 17289, 51867, 144075, 432225],[[],[1, 9],[1, 3, 9, 27],[25, 255]]⟩,
    ⟨327,1,fiveSeed73,[25, 27, 45, 51],[1, 15, 153, 8475, 51867, 155601, 432225, 1296675],[[1],[],[3, 5],[5, 51]]⟩,
    ⟨382,5,fiveSeed73,[25, 27, 45, 51, 75, 81, 85, 113, 125, 135, 153, 225],[5, 75, 765, 42375, 259335, 778005, 2161125, 6483375],[[],[1, 9],[],[25, 255]]⟩,
    ⟨1333,1,fiveSeed73,[25, 27, 45, 51, 75, 81, 85, 113, 125, 135],[27, 255, 14125, 720375, 4408695, 13226085, 36739125, 110217375],[[],[],[3, 5],[5, 51]]⟩,
    ⟨683,1,fiveSeed73,[25, 27, 45, 51, 75, 81, 85],[1, 3, 243, 2295, 127125, 778005, 2334015, 6483375, 19450125],[[],[],[],[5, 51]]⟩,
    ⟨5438,1,fiveSeed73,[25, 27, 45, 51, 75, 81, 85, 113, 125, 135, 153, 225, 243, 255, 339, 375, 405],[5, 17, 1215, 11475, 635625, 3890025, 11670075, 32416875, 97250625],[[],[],[],[5, 51]]⟩,
    ⟨162246,1,fiveSeed73,[25, 27, 45, 51, 75, 81, 85, 113, 125, 135, 153, 225, 243, 255, 339, 375, 405, 425, 459, 565, 625, 675, 765, 1017, 1125, 1215, 1275, 1377, 1695, 1875, 1921, 2025, 2125, 2295, 2825, 3051, 3125, 3375, 3825, 4131, 5085, 5625, 5763, 6075, 6375, 6885, 8475],[27, 85, 6075, 57375, 3178125, 19450125, 58350375, 162084375, 486253125],[[],[],[],[]]⟩,
    ⟨10818,1,fiveSeed73,[25, 27, 45, 51, 75, 81, 85, 113, 125, 135, 153, 225, 243, 255, 339, 375, 405, 425, 459, 565, 675, 729],[1, 3, 9, 729, 6885, 381375, 2334015, 7002045, 19450125, 58350375],[[1],[],[],[5, 51]]⟩
  ]⟩,
  ⟨127, (exponentTree [0, 0, 0, 0, 4, 6, 8, 10, 12, 14, 2, 15, 16, 2, 51, 2, 15, 43, 35, 18, 2, 15, 2, 57, 2, 35, 49, 27, 41, 2, 13, 33, 19, 25, 11, 17, 9]), [
    ⟨247,1,fiveSeed73,[25, 27, 45],[1, 9, 27, 153, 9525, 58293, 174879, 485775, 1457325],[[1],[],[3, 5],[3, 9, 51]]⟩,
    ⟨7551,5,fiveSeed73,[25, 27, 45, 51, 75, 81, 85, 125, 127, 135, 153, 225, 255, 375, 381, 405, 425, 459, 635, 675, 765, 1125, 1143, 1275, 1377, 1905, 2025, 2125, 2159, 2295],[5, 27, 153, 765, 47625, 291465, 874395, 2428875, 7286625],[[],[1, 9],[1, 3, 9, 27],[9, 51, 255]]⟩,
    ⟨1180,5,fiveSeed73,[25, 27, 45, 51, 75, 81, 85, 125, 127, 135, 153, 225, 243, 255, 375, 381, 405, 425],[1, 15, 85, 459, 2295, 142875, 874395, 2623185, 7286625, 21859875],[[],[1, 9],[],[9, 51, 255]]⟩,
    ⟨929,1,fiveSeed73,[25, 27, 45, 51, 75, 81, 85, 125],[1, 3, 51, 255, 1377, 6885, 428625, 2623185, 7869555, 21859875, 65579625],[[1],[],[],[3, 9, 51]]⟩,
    ⟨3963,1,fiveSeed73,[25, 27, 45, 51, 75, 81, 85, 125, 127, 135, 153, 225, 243, 255, 375],[5, 17, 153, 1377, 6885, 34425, 2143125, 13115925, 39347775, 109299375, 327898125],[[],[],[],[3, 9, 51]]⟩,
    ⟨17157,1,fiveSeed73,[25, 27, 45, 51, 75, 81, 85, 125, 127, 135, 153, 225, 243, 255, 375, 381, 405, 425, 459, 625, 635, 675, 729, 765, 1125, 1143],[27, 85, 765, 4131, 34425, 174879, 10715625, 65579625, 196738875, 546496875, 1639490625],[[],[],[],[]]⟩,
    ⟨141206,1,fiveSeed73,[25, 27, 45, 51, 75, 81, 85, 125, 127, 135, 153, 225, 243, 255, 375, 381, 405, 425, 459, 625, 635, 675, 729, 765, 1125, 1143, 1215, 1275, 1377, 1875, 1905, 2025, 2125, 2159, 2295, 3125, 3175, 3375, 3429, 3645, 3825, 4131, 5625, 5715, 6075, 6375],[1, 255, 1377, 20655, 174879, 874395, 53578125, 327898125, 983694375, 2732484375, 8197453125],[[],[],[],[]]⟩,
    ⟨106287,1,fiveSeed73,[25, 27, 45, 51, 75, 81, 85, 125, 127, 135, 153, 225, 243, 255, 375, 381, 405, 425, 459, 625, 635, 675, 729, 765, 1125, 1143, 1215, 1275, 1377, 1875, 1905, 2025, 2125, 2159, 2187, 2295, 3175, 3375, 3429, 3645, 3825, 4131, 5625],[1, 15, 51, 459, 4131, 20655, 103275, 6429375, 39347775, 118043325, 327898125, 983694375],[[],[],[],[]]⟩
  ]⟩
]

set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
private theorem fiveGroup3_5_17_2_ok :
    fiveGroup3_5_17_2.all (checkFullFiveBucket [3, 5, 17]) = true := by decide +kernel

private def fiveGroup3_5_17_3 : List FullFiveBucket := [
  ⟨131, (exponentTree [0, 0, 0, 0, 4, 6, 8, 10, 12, 14, 2, 35, 49, 27, 41, 2, 13, 33, 19, 25, 11, 17, 9]), [
    ⟨233,1,fiveSeed73,[25, 27, 45],[1, 15, 27, 153, 9825, 60129, 180387, 501075, 1503225],[[1],[],[3, 5],[5, 9, 51]]⟩,
    ⟨2668,5,fiveSeed73,[25, 27, 45, 51, 75, 81, 85, 125, 131, 135, 153, 225, 255, 375, 393, 405, 425, 459, 655, 675, 765, 1125],[17, 45, 153, 765, 49125, 300645, 901935, 2505375, 7516125],[[],[1, 9],[1, 3, 9, 27],[1, 3, 15, 51, 255]]⟩,
    ⟨917,5,fiveSeed73,[25, 27, 45, 51, 75, 81, 85, 125, 131, 135, 153, 225, 243, 255, 375, 393],[1, 3, 9, 25, 153, 459, 2295, 147375, 901935, 2705805, 7516125, 22548375],[[],[1, 9],[],[1, 3, 15, 51, 255]]⟩,
    ⟨758,1,fiveSeed73,[25, 27, 45, 51, 75, 81, 85],[9, 27, 85, 459, 1377, 6885, 442125, 2705805, 8117415, 22548375, 67645125],[[1],[],[],[5, 9, 51]]⟩,
    ⟨5728,5,fiveSeed73,[25, 27, 45, 51, 75, 81, 85, 125, 131, 135, 153, 225, 243, 255, 375, 393, 405, 425, 459, 625, 655, 675, 729, 765, 1125, 1179, 1215, 1275, 1377, 1875],[15, 131, 459, 2295, 6885, 34425, 2210625, 13529025, 40587075, 112741875, 338225625],[[],[1, 9],[],[1, 3, 15, 51, 255]]⟩,
    ⟨26820,1,fiveSeed73,[25, 27, 45, 51, 75, 81, 85, 125, 131, 135, 153, 225, 243, 255, 375, 393, 405, 425, 459, 625, 655, 675, 729, 765, 1125, 1179, 1215, 1275, 1377, 1875],[3, 17, 425, 1377, 6885, 20655, 103275, 6631875, 40587075, 121761225, 338225625, 1014676875],[[1],[],[],[5, 9, 51]]⟩
  ]⟩,
  ⟨137, (exponentTree [0, 0, 0, 0, 4, 6, 8, 2, 13, 33, 19, 25, 11, 17, 9]), [
    ⟨216,1,fiveSeed73,[25, 27, 45],[1, 51, 153, 10275, 62883, 188649, 524025, 1572075],[[1],[],[3, 5],[17, 51]]⟩,
    ⟨1405,5,fiveSeed73,[25, 27, 45, 51, 75, 81, 85, 125, 135, 137, 153, 225, 255, 375, 405, 411, 425, 459],[5, 255, 765, 51375, 314415, 943245, 2620125, 7860375],[[],[1, 9],[1, 3, 9, 27],[85, 255]]⟩,
    ⟨18495,5,fiveSeed73,[25, 27, 45, 51, 75, 81, 85, 125, 135, 137, 153, 225, 243, 255, 375, 405, 411, 425, 459, 675, 685, 765, 1125, 1215, 1233, 1275, 1377, 2025, 2055, 2125, 2295, 2329, 3375, 3425, 3699, 3825, 4131, 6075],[15, 51, 685, 2329, 154125, 943245, 2829735, 7860375, 23581125],[[5],[1, 9],[],[85, 255]]⟩
  ]⟩,
  ⟨139, (exponentTree [0, 0, 0, 0, 4, 6, 8, 2, 13, 33, 19, 25, 11, 17, 9]), [
    ⟨212,1,fiveSeed73,[25, 27, 45],[1, 3, 51, 153, 10425, 63801, 191403, 531675, 1595025],[[1],[],[3, 5],[1, 17, 51]]⟩,
    ⟨1223,5,fiveSeed73,[25, 27, 45, 51, 75, 81, 85, 125, 135, 139, 153, 225, 255, 375, 405, 417, 425],[3, 17, 255, 765, 52125, 319005, 957015, 2658375, 7975125],[[],[1, 9],[1, 3, 9, 27],[5, 85, 255]]⟩,
    ⟨6255,5,fiveSeed73,[25, 27, 45, 51, 75, 81, 85, 125, 135, 139, 153, 225, 243, 255, 375, 405, 417, 425, 459, 675, 695, 765, 1125, 1215, 1251, 1275, 1377, 2025, 2085],[1, 15, 51, 695, 2363, 156375, 957015, 2871045, 7975125, 23925375],[[5],[1, 9],[],[5, 85, 255]]⟩
  ]⟩,
  ⟨149, (exponentTree [0, 0, 0, 0, 4, 6, 8, 10, 2, 27, 2, 41, 13, 33, 19, 25, 11, 17, 9]), [
    ⟨192,1,fiveSeed73,[25, 27, 45],[1, 3, 15, 51, 153, 11175, 68391, 205173, 569925, 1709775],[[1],[],[3, 5],[1, 5, 17, 51]]⟩,
    ⟨767,5,fiveSeed73,[25, 27, 45, 51, 75, 81, 85, 125, 135, 149, 153, 225, 255, 375, 405],[1, 9, 85, 255, 765, 55875, 341955, 1025865, 2849625, 8548875],[[],[1, 9],[1, 3, 9, 27],[3, 27, 85, 255]]⟩,
    ⟨1548,5,fiveSeed73,[25, 27, 45, 51, 75, 81, 85, 125, 135, 149, 153, 225, 243, 255, 375, 405, 425, 447, 459, 675],[1, 51, 765, 2533, 167625, 1025865, 3077595, 8548875, 25646625],[[5],[1, 9],[],[3, 27, 85, 255]]⟩,
    ⟨6501,1,fiveSeed73,[25, 27, 45, 51, 75, 81, 85, 125, 135, 149, 153, 225, 243, 255, 289, 375, 405, 425, 447],[25, 225, 867, 55875, 2849625, 17439705, 52319115, 145330875, 435992625],[[],[],[3, 5],[1, 5, 17, 51]]⟩
  ]⟩,
  ⟨151, (exponentTree [0, 0, 0, 0, 4, 6, 8, 10, 2, 27, 2, 41, 13, 33, 19, 25, 11, 17, 9]), [
    ⟨189,1,fiveSeed73,[25, 27, 45],[1, 75, 11475, 69309, 207927, 577575, 1732725],[[1],[],[3, 5],[75]]⟩,
    ⟨718,5,fiveSeed73,[25, 27, 45, 51, 75, 81, 85, 125, 135, 151, 153, 225, 255, 375],[5, 375, 57375, 346545, 1039635, 2887875, 8663625],[[],[1, 9],[1, 3, 9, 27],[375]]⟩,
    ⟨1359,5,fiveSeed73,[25, 27, 45, 51, 75, 81, 85, 125, 135, 151, 153, 225, 243, 255, 375, 405, 425, 453, 459],[3, 17, 1125, 172125, 1039635, 3118905, 8663625, 25990875],[[5],[1, 9],[],[375]]⟩,
    ⟨4110,1,fiveSeed73,[25, 27, 45, 51, 75, 81, 85, 125, 135, 151, 153, 225, 243, 255, 289, 375],[3, 5, 85, 289, 19125, 2926125, 17673795, 53021385, 147281625, 441844875],[[],[],[3, 5],[75]]⟩
  ]⟩,
  ⟨157, (exponentTree [0, 0, 0, 0, 4, 6, 8, 10, 2, 27, 2, 41, 13, 33, 19, 25, 11, 17, 9]), [
    ⟨180,1,fiveSeed73,[25, 27, 45],[1, 9, 225, 11775, 72063, 216189, 600525, 1801575],[[1],[],[3, 5],[3, 75]]⟩,
    ⟨607,5,fiveSeed73,[25, 27, 45, 51, 75, 81, 85, 125, 135, 153, 157, 225, 255, 375],[5, 45, 1125, 58875, 360315, 1080945, 3002625, 9007875],[[],[1, 9],[1, 3, 9, 27],[15, 375]]⟩,
    ⟨1010,5,fiveSeed73,[25, 27, 45, 51, 75, 81, 85, 125, 135, 153, 157, 225, 243, 255, 375, 405, 425],[3, 17, 135, 3375, 176625, 1080945, 3242835, 9007875, 27023625],[[5],[1, 9],[],[15, 375]]⟩,
    ⟨2008,1,fiveSeed73,[25, 27, 45, 51, 75, 81, 85, 125, 135, 153, 157, 225],[1, 51, 1125, 58875, 3002625, 18376065, 55128195, 153133875, 459401625],[[],[],[3, 5],[3, 75]]⟩
  ]⟩,
  ⟨163, (exponentTree [0, 0, 0, 0, 4, 6, 8, 10, 2, 27, 12, 2, 21, 2, 49, 2, 27, 41, 13, 33, 19, 25, 11, 17, 9]), [
    ⟨173,1,fiveSeed73,[25, 27],[1, 3, 15, 225, 12225, 74817, 224451, 623475, 1870425],[[1],[],[3, 5],[81]]⟩,
    ⟨531,5,fiveSeed73,[25, 27, 45, 51, 75, 81, 85, 125, 135, 153, 163, 225, 255],[1, 9, 85, 1125, 61125, 374085, 1122255, 3117375, 9352125],[[],[1, 9],[1, 3, 9, 27],[405]]⟩,
    ⟨815,5,fiveSeed73,[25, 27, 45, 51, 75, 81, 85, 125, 135, 153, 163, 225, 243, 255, 375],[3, 5, 27, 255, 3375, 183375, 1122255, 3366765, 9352125, 28056375],[[5],[1, 9],[],[405]]⟩,
    ⟨1362,1,fiveSeed73,[25, 27, 45, 51, 75, 81, 85, 125, 135],[3, 9, 85, 1125, 61125, 3117375, 19078335, 57235005, 158986125, 476958375],[[],[],[3, 5],[81]]⟩,
    ⟨44985,1,fiveSeed73,[25, 27, 45, 51, 75, 81, 85, 125, 135, 153, 163, 225, 243, 255, 289, 375, 405, 425, 459, 489, 675, 729, 765, 815, 867, 1125, 1215, 1275, 1377, 1445, 1467, 2025, 2125, 2295, 2445],[5, 17, 3645, 183375, 9352125, 57235005, 171705015, 476958375, 1430875125],[[],[],[],[81]]⟩
  ]⟩,
  ⟨167, (exponentTree [0, 0, 0, 0, 0, 4, 6, 8, 2, 27, 10, 12, 2, 15, 21, 2, 49, 2, 27, 41, 13, 33, 19, 25, 11, 17, 9]), [
    ⟨492,5,fiveSeed73,[25, 27, 45, 51, 75, 81, 85, 125, 135, 153, 167, 225, 255],[125, 1125, 62625, 383265, 1149795, 3193875, 9581625],[[],[1, 9],[1, 3, 9, 27],[1, 9, 405]]⟩,
    ⟨728,5,fiveSeed73,[25, 27, 45, 51, 75, 81, 85, 125, 135, 153, 167, 225, 243, 255, 375],[5, 375, 3375, 187875, 1149795, 3449385, 9581625, 28744875],[[5],[1, 9],[],[1, 9, 405]]⟩,
    ⟨1134,1,fiveSeed73,[25, 27, 45, 51, 75, 81, 85, 125, 135],[1, 9, 27, 1215, 62625, 3193875, 19546515, 58639545, 162887625, 488662875],[[],[],[3, 5],[3, 5, 75]]⟩,
    ⟨5880,1,fiveSeed73,[25, 27, 45, 51, 75, 81, 85, 125, 135, 153, 167, 225, 243, 255, 289, 375, 405, 425],[27, 85, 3645, 187875, 9581625, 58639545, 175918635, 488662875, 1465988625],[[],[],[],[3, 5, 75]]⟩,
    ⟨422718,1,fiveSeed73,[25, 27, 45, 51, 75, 81, 85, 125, 135, 153, 167, 225, 243, 255, 289, 375, 405, 425, 459, 501, 675, 729, 765, 835, 867, 1125, 1215, 1275, 1377, 1445, 1503, 2025, 2125, 2295, 2505, 2601, 2839, 3375, 3645, 3825, 4131, 4175, 4335, 4509, 4913, 6075, 6375, 6885, 7225, 7515, 7803, 8517, 10125, 11475, 12393, 12525, 13005, 13527, 14195, 14739],[1, 9, 27, 1215, 62625, 3193875, 162887625, 996872265, 2990616795, 8307268875, 24921806625],[[],[],[3, 5],[]]⟩
  ]⟩
]

set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
private theorem fiveGroup3_5_17_3_ok :
    fiveGroup3_5_17_3.all (checkFullFiveBucket [3, 5, 17]) = true := by decide +kernel

private def fiveGroup3_5_17_4 : List FullFiveBucket := [
  ⟨173, (exponentTree [0, 0, 0, 0, 0, 4, 6, 8, 10, 2, 21, 2, 35, 27, 12, 14, 2, 21, 16, 2, 15, 2, 65, 2, 21, 57, 49, 2, 27, 41, 13, 33, 19, 25, 11, 17, 9]), [
    ⟨446,5,fiveSeed73,[25, 27, 45, 51, 75, 81, 85, 125, 135, 153, 173, 225],[3, 17, 1275, 64875, 397035, 1191105, 3308625, 9925875],[[],[1, 9],[1, 3, 9, 27],[5, 425]]⟩,
    ⟨632,5,fiveSeed73,[25, 27, 45, 51, 75, 81, 85, 125, 135, 153, 173, 225, 243, 255],[5, 9, 51, 3825, 194625, 1191105, 3573315, 9925875, 29777625],[[5],[1, 9],[],[5, 425]]⟩,
    ⟨917,1,fiveSeed73,[25, 27, 45, 51, 75, 81, 85, 125],[5, 17, 1125, 65025, 3308625, 20248785, 60746355, 168739875, 506219625],[[],[],[3, 5],[1, 85]]⟩,
    ⟨76458,1,fiveSeed73,[25, 27, 45, 51, 75, 81, 85, 125, 135, 153, 173, 225, 243, 255, 289, 375, 405, 425, 459, 519, 625, 675, 765, 865, 867, 1125, 1215, 1275, 1377, 1445, 1557, 1875, 2025, 2125, 2295, 2595, 2601, 2941, 3375, 3825],[27, 85, 5625, 325125, 16543125, 101243925, 303731775, 843699375, 2531098125],[[],[],[],[1, 85]]⟩,
    ⟨5701,1,fiveSeed73,[25, 27, 45, 51, 75, 81, 85, 125, 135, 153, 173, 225, 243, 255, 289, 375, 405, 425],[1, 15, 51, 3375, 195075, 9925875, 60746355, 182239065, 506219625, 1518658875],[[],[],[3, 5],[1, 85]]⟩,
    ⟨13504,1,fiveSeed73,[25, 27, 45, 51, 75, 81, 85, 125, 135, 153, 173, 225, 243, 255, 289, 375, 405, 425, 459, 519, 675, 729, 765, 865],[1, 3, 25, 173, 10125, 585225, 29777625, 182239065, 546717195, 1518658875, 4555976625],[[],[],[],[1, 85]]⟩,
    ⟨171090,1,fiveSeed73,[25, 27, 45, 51, 75, 81, 85, 125, 135, 153, 173, 225, 243, 255, 289, 375, 405, 425, 459, 519, 675, 729, 765, 865, 867, 1125, 1215, 1275, 1377, 1445, 1557, 2025, 2125, 2187, 2295, 2595, 2601, 2941, 3375, 3645, 3825, 4131, 4325, 4335, 4671, 6075, 6375, 6561, 6885],[3, 85, 519, 30375, 1755675, 89332875, 546717195, 1640151585, 4555976625, 13667929875],[[],[],[],[]]⟩
  ]⟩,
  ⟨179, (exponentTree [0, 0, 0, 0, 0, 4, 6, 8, 10, 2, 35, 27, 12, 14, 16, 18, 2, 29, 2, 15, 2, 65, 21, 57, 49, 2, 27, 41, 13, 33, 19, 25, 11, 17, 9]), [
    ⟨411,5,fiveSeed73,[25, 27, 45, 51, 75, 81, 85, 125, 135, 153, 179, 225],[5, 9, 51, 1275, 67125, 410805, 1232415, 3423375, 10270125],[[],[1, 9],[1, 3, 9, 27],[3, 17, 425]]⟩,
    ⟨562,5,fiveSeed73,[25, 27, 45, 51, 75, 81, 85, 125, 135, 153, 179, 225, 243],[1, 3, 17, 179, 3825, 201375, 1232415, 3697245, 10270125, 30810375],[[5],[1, 9],[],[3, 17, 425]]⟩,
    ⟨778,1,fiveSeed73,[25, 27, 45, 51, 75, 81, 85],[1, 15, 51, 1275, 67125, 3423375, 20951055, 62853165, 174592125, 523776375],[[],[],[3, 5],[1, 3, 85]]⟩,
    ⟨228373,1,fiveSeed73,[25, 27, 45, 51, 75, 81, 85, 125, 135, 153, 179, 225, 243, 255, 289, 375, 405, 425, 459, 537, 625, 675, 765, 867, 895, 1125, 1215, 1275, 1377, 1445, 1611, 1875, 2025, 2125, 2295, 2601, 2685, 3043, 3375, 3825, 4131, 4335, 4475, 4833, 5625, 6075, 6375, 6885, 7225, 7803, 8055, 9129],[3, 45, 289, 6375, 335625, 17116875, 104755275, 314265825, 872960625, 2618881875],[[],[],[3, 5],[1, 3, 85]]⟩,
    ⟨2701,1,fiveSeed73,[25, 27, 45, 51, 75, 81, 85, 125, 135, 153, 179, 225, 243],[1, 5, 17, 179, 3825, 201375, 10270125, 62853165, 188559495, 523776375, 1571329125],[[],[],[3, 5],[1, 3, 85]]⟩,
    ⟨15302,1,fiveSeed73,[25, 27, 45, 51, 75, 81, 85, 125, 135, 153, 179, 225, 243, 255, 289, 375, 405, 425, 459, 537, 675, 729, 765, 867, 895],[1, 3, 15, 51, 537, 11475, 604125, 30810375, 188559495, 565678485, 1571329125, 4713987375],[[],[],[3, 5],[1, 3, 85]]⟩,
    ⟨8585,1,fiveSeed73,[25, 27, 45, 51, 75, 81, 85, 125, 135, 153, 179, 225, 243, 255, 289, 375, 405, 425, 459, 537, 675],[1, 9, 27, 85, 36125, 1812375, 92431125, 565678485, 1697035455, 4713987375, 14141962125],[[1],[],[],[1, 3, 85]]⟩,
    ⟨144607,1,fiveSeed73,[25, 27, 45, 51, 75, 81, 85, 125, 135, 153, 179, 225, 243, 255, 289, 375, 405, 425, 459, 537, 675, 729, 765, 867, 895, 1125, 1215, 1275, 1377, 1445, 1611, 2025, 2125, 2187, 2295, 2601, 2685, 3043, 3375, 3645, 3825, 4131, 4335, 4475, 4833, 4913, 6075],[1, 5, 51, 2025, 614125, 30810375, 1571329125, 9616534245, 28849602735, 80137785375, 240413356125],[[],[],[],[]]⟩
  ]⟩,
  ⟨181, (exponentTree [0, 0, 0, 0, 0, 4, 6, 8, 10, 12, 2, 43, 2, 21, 35, 27, 14, 16, 18, 20, 22, 24, 2, 29, 2, 73, 15, 65, 21, 57, 49, 2, 27, 41, 13, 33, 19, 25, 11, 17, 9]), [
    ⟨400,5,fiveSeed73,[25, 27, 45, 51, 75, 81, 85, 125, 135, 153, 181],[5, 75, 1275, 67875, 415395, 1246185, 3461625, 10384875],[[],[1, 9],[1, 3, 9, 27],[25, 425]]⟩,
    ⟨543,5,fiveSeed73,[25, 27, 45, 51, 75, 81, 85, 125, 135, 153, 181, 225, 243],[3, 17, 225, 3825, 203625, 1246185, 3738555, 10384875, 31154625],[[5],[1, 9],[],[25, 425]]⟩,
    ⟨742,1,fiveSeed73,[25, 27, 45, 51, 75, 81, 85],[1, 81, 1275, 67875, 3461625, 21185145, 63555435, 176542875, 529628625],[[],[],[3, 5],[5, 85]]⟩,
    ⟨15048,1,fiveSeed73,[25, 27, 45, 51, 75, 81, 85, 125, 135, 153, 181, 225, 243, 255, 289, 375, 405, 425, 459, 543, 625, 675, 765, 867, 905],[1, 9, 27, 375, 6375, 339375, 17308125, 105925725, 317777175, 882714375, 2648143125],[[],[],[3, 5],[5, 85]]⟩,
    ⟨71597,1,fiveSeed73,[25, 27, 45, 51, 75, 81, 85, 125, 135, 153, 181, 225, 243, 255, 289, 375, 405, 425, 459, 543, 625, 675, 765, 867, 905, 1125, 1215, 1275, 1377, 1445, 1629, 1875, 2025, 2125, 2295, 2601, 2715, 3077, 3125],[1, 9, 27, 2025, 31875, 1696875, 86540625, 529628625, 1588885875, 4413571875, 13240715625],[[],[],[],[5, 85]]⟩,
    ⟨2313,1,fiveSeed73,[25, 27, 45, 51, 75, 81, 85, 125, 135, 153, 181, 225],[1, 3, 243, 3825, 203625, 10384875, 63555435, 190666305, 529628625, 1588885875],[[],[],[3, 5],[5, 85]]⟩,
    ⟨7848,1,fiveSeed73,[25, 27, 45, 51, 75, 81, 85, 125, 135, 153, 181, 225, 243, 255, 289, 375, 405, 425, 459, 543],[1, 3, 9, 729, 11475, 610875, 31154625, 190666305, 571998915, 1588885875, 4766657625],[[],[],[3, 5],[5, 85]]⟩,
    ⟨5600,1,fiveSeed73,[25, 27, 45, 51, 75, 81, 85, 125, 135, 153, 181, 225, 243, 255, 289, 375, 405],[17, 51, 459, 36125, 1832625, 93463875, 571998915, 1715996745, 4766657625, 14299972875],[[1],[],[],[5, 85]]⟩,
    ⟨38749,1,fiveSeed73,[25, 27, 45, 51, 75, 81, 85, 125, 135, 153, 181, 225, 243, 255, 289, 375, 405, 425, 459, 543, 675, 729, 765, 867, 905, 1125, 1215, 1275, 1377, 1445, 1629, 2025, 2125],[1, 5, 51, 765, 8145, 614125, 31154625, 1588885875, 9723981555, 29171944665, 81033179625, 243099538875],[[],[],[3, 5],[5, 85]]⟩,
    ⟨180999,1,fiveSeed73,[25, 27, 45, 51, 75, 81, 85, 125, 135, 153, 181, 225, 243, 255, 289, 375, 405, 425, 459, 543, 675, 729, 765, 867, 905, 1125, 1215, 1275, 1377, 1445, 1629, 2025, 2125, 2187, 2295, 2601, 2715, 3077, 3375, 3645, 3825, 4131, 4335, 4525, 4887, 4913, 6075, 6375, 6561, 6885],[15, 27, 2295, 24565, 1842375, 93463875, 4766657625, 29171944665, 87515833995, 243099538875, 729298616625],[[1],[],[3, 5],[]]⟩,
    ⟨255843,1,fiveSeed73,[25, 27, 45, 51, 75, 81, 85, 125, 135, 153, 181, 225, 243, 255, 289, 375, 405, 425, 459, 543, 675, 729, 765, 867, 905, 1125, 1215, 1275, 1377, 1445, 1629, 2025, 2125, 2187, 2295, 2601, 2715, 3077, 3375, 3645, 3825, 4131, 4335, 4525, 4887, 4913, 6075, 6375, 6561, 6885, 7225, 7803, 8145, 9231, 10125],[25, 867, 221085, 4647375, 333469875, 16916961375, 862765030125, 5280121984365, 15840365953095, 44001016536375, 132003049609125],[[],[],[],[5, 85]]⟩
  ]⟩,
  ⟨191, (exponentTree [0, 0, 0, 0, 0, 4, 6, 8, 10, 2, 27, 41, 13, 33, 19, 25, 11, 17, 9]), [
    ⟨359,5,fiveSeed73,[25, 27, 45, 51, 75, 81, 85, 125, 135, 153, 191],[3, 5, 45, 1377, 71625, 438345, 1315035, 3652875, 10958625],[[],[1, 9],[1, 3, 9, 27],[1, 15, 459]]⟩,
    ⟨469,5,fiveSeed73,[25, 27, 45, 51, 75, 81, 85, 125, 135, 153, 191, 225],[1, 3, 25, 135, 4131, 214875, 1315035, 3945105, 10958625, 32875875],[[5],[1, 9],[],[1, 15, 459]]⟩,
    ⟨26862,5,fiveSeed73,[25, 27, 45, 51, 75, 81, 85, 125, 135, 153, 191, 225, 243, 255, 289, 375, 405, 425, 459, 573, 675, 765, 867, 955, 1125, 1215, 1275, 1377, 1445, 1719, 2025, 2125, 2295, 2601, 2865, 3247, 3375, 3825, 4131, 4335, 4775, 5157, 6075, 6375],[3, 5, 45, 1377, 71625, 3652875, 22355595, 67066785, 186296625, 558889875],[[],[1, 9],[1, 3, 9, 27],[1, 15, 459]]⟩,
    ⟨3762,1,fiveSeed73,[25, 27, 45, 51, 75, 81, 85, 125, 135, 153, 191, 225, 243, 255, 289],[1, 3, 9, 153, 4131, 214875, 10958625, 67066785, 201200355, 558889875, 1676669625],[[1],[],[3, 5],[1, 9, 85]]⟩
  ]⟩,
  ⟨193, (exponentTree [0, 0, 0, 0, 0, 4, 6, 8, 10, 2, 27, 41, 13, 33, 19, 25, 11, 17, 9]), [
    ⟨352,5,fiveSeed73,[25, 27, 45, 51, 75, 81, 85, 125, 135, 153, 193],[17, 51, 1377, 72375, 442935, 1328805, 3691125, 11073375],[[],[1, 9],[1, 3, 9, 27],[1, 3, 17, 459]]⟩,
    ⟨458,5,fiveSeed73,[25, 27, 45, 51, 75, 81, 85, 125, 135, 153, 193, 225],[1, 15, 193, 4131, 217125, 1328805, 3986415, 11073375, 33220125],[[5],[1, 9],[],[1, 3, 17, 459]]⟩,
    ⟨10897,5,fiveSeed73,[25, 27, 45, 51, 75, 81, 85, 125, 135, 153, 193, 225, 243, 255, 289, 375, 405, 425, 459, 579, 675, 765, 867, 965, 1125, 1215, 1275, 1377, 1445, 1737, 2025, 2125, 2295, 2601, 2895],[1445, 72375, 3691125, 22589685, 67769055, 188247375, 564742125],[[],[1, 9],[1, 3, 9, 27],[1, 3, 17, 459]]⟩,
    ⟨3121,1,fiveSeed73,[25, 27, 45, 51, 75, 81, 85, 125, 135, 153, 193, 225, 243, 255],[1, 17, 193, 4131, 217125, 11073375, 67769055, 203307165, 564742125, 1694226375],[[1],[],[3, 5],[15, 81]]⟩
  ]⟩,
  ⟨197, (exponentTree [0, 0, 0, 0, 0, 4, 6, 8, 10, 2, 27, 41, 13, 33, 19, 25, 11, 17, 9]), [
    ⟨339,5,fiveSeed73,[25, 27, 45, 51, 75, 81, 85, 125, 135, 153, 197],[1, 3, 9, 85, 1377, 73875, 452115, 1356345, 3767625, 11302875],[[],[1, 9],[1, 3, 9, 27],[1, 3, 27, 459]]⟩,
    ⟨436,5,fiveSeed73,[25, 27, 45, 51, 75, 81, 85, 125, 135, 153, 197, 225],[17, 27, 255, 4131, 221625, 1356345, 4069035, 11302875, 33908625],[[5],[1, 9],[],[1, 3, 27, 459]]⟩,
    ⟨5063,5,fiveSeed73,[25, 27, 45, 51, 75, 81, 85, 125, 135, 153, 197, 225, 243, 255, 289, 375, 405, 425, 459, 591, 675, 765, 867, 985, 1125, 1215, 1275, 1377, 1445],[3, 27, 1445, 73875, 3767625, 23057865, 69173595, 192148875, 576446625],[[],[1, 9],[1, 3, 9, 27],[1, 3, 27, 459]]⟩,
    ⟨2347,1,fiveSeed73,[25, 27, 45, 51, 75, 81, 85, 125, 135, 153, 197, 225],[3, 9, 85, 4335, 221625, 11302875, 69173595, 207520785, 576446625, 1729339875],[[1],[],[3, 5],[1, 3, 9, 85]]⟩
  ]⟩,
  ⟨199, (exponentTree [0, 0, 0, 0, 0, 4, 6, 8, 10, 2, 27, 41, 13, 33, 19, 25, 11, 17, 9]), [
    ⟨333,5,fiveSeed73,[25, 27, 45, 51, 75, 81, 85, 125, 135, 153],[1, 27, 85, 1377, 74625, 456705, 1370115, 3805875, 11417625],[[],[1, 9],[1, 3, 9, 27],[9, 27, 459]]⟩,
    ⟨427,5,fiveSeed73,[25, 27, 45, 51, 75, 81, 85, 125, 135, 153, 199, 225],[1, 3, 85, 255, 4131, 223875, 1370115, 4110345, 11417625, 34252875],[[5],[1, 9],[],[9, 27, 459]]⟩,
    ⟨4019,5,fiveSeed73,[25, 27, 45, 51, 75, 81, 85, 125, 135, 153, 199, 225, 243, 255, 289, 375, 405, 425, 459, 597, 675, 765, 867, 995, 1125, 1215, 1275],[45, 1445, 74625, 3805875, 23291955, 69875865, 194099625, 582298875],[[],[1, 9],[1, 3, 9, 27],[9, 27, 459]]⟩,
    ⟨2095,1,fiveSeed73,[25, 27, 45, 51, 75, 81, 85, 125, 135, 153, 199, 225],[17, 125, 4335, 223875, 11417625, 69875865, 209627595, 582298875, 1746896625],[[1],[],[3, 5],[5, 9, 85]]⟩
  ]⟩,
  ⟨211, (exponentTree [0, 0, 0, 0, 0, 4, 6, 8, 10, 12, 2, 21, 2, 35, 2, 49, 27, 41, 13, 33, 19, 25, 11, 17, 9]), [
    ⟨304,5,fiveSeed73,[25, 27, 45, 51, 75, 81, 85, 125, 135, 153],[5, 45, 153, 1377, 79125, 484245, 1452735, 4035375, 12106125],[[],[1, 9],[1, 3, 9, 27],[15, 51, 459]]⟩,
    ⟨380,5,fiveSeed73,[25, 27, 45, 51, 75, 81, 85, 125, 135, 153, 211],[3, 17, 135, 459, 4131, 237375, 1452735, 4358205, 12106125, 36318375],[[5],[1, 9],[],[15, 51, 459]]⟩,
    ⟨1866,5,fiveSeed73,[25, 27, 45, 51, 75, 81, 85, 125, 135, 153, 211, 225, 243, 255, 289, 375, 405, 425, 459, 633, 675],[135, 1445, 79125, 4035375, 24696495, 74089485, 205804125, 617412375],[[],[1, 9],[1, 3, 9, 27],[15, 51, 459]]⟩,
    ⟨1308,1,fiveSeed73,[25, 27, 45, 51, 75, 81, 85, 125, 135],[1, 9, 27, 375, 4335, 237375, 12106125, 74089485, 222268455, 617412375, 1852237125],[[1],[],[3, 5],[3, 17, 85]]⟩,
    ⟨6932,1,fiveSeed73,[25, 27, 45, 51, 75, 81, 85, 125, 135, 153, 211, 225, 243, 255, 289, 375, 405, 425, 459],[3, 9, 27, 289, 23409, 1186875, 60530625, 370447425, 1111342275, 3087061875, 9261185625],[[],[],[],[3, 17, 85]]⟩
  ]⟩
]

set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
private theorem fiveGroup3_5_17_4_ok :
    fiveGroup3_5_17_4.all (checkFullFiveBucket [3, 5, 17]) = true := by decide +kernel

private def fiveGroup3_5_17_5 : List FullFiveBucket := [
  ⟨223, (exponentTree [0, 0, 0, 0, 0, 4, 6, 8, 10, 12, 14, 2, 21, 35, 16, 2, 21, 18, 2, 15, 2, 65, 2, 21, 57, 2, 35, 49, 27, 41, 13, 33, 19, 25, 11, 17, 9]), [
    ⟨282,5,fiveSeed73,[25, 27, 45, 51, 75, 81, 85, 125, 135, 153],[1, 3, 9, 25, 255, 1377, 83625, 511785, 1535355, 4264875, 12794625],[[],[1, 9],[1, 3, 9, 27],[15, 81, 459]]⟩,
    ⟨347,5,fiveSeed73,[25, 27, 45, 51, 75, 81, 85, 125, 135, 153, 223],[9, 25, 85, 765, 4131, 250875, 1535355, 4606065, 12794625, 38383875],[[5],[1, 9],[],[15, 81, 459]]⟩,
    ⟨1262,5,fiveSeed73,[25, 27, 45, 51, 75, 81, 85, 125, 135, 153, 223, 225, 243, 255, 289, 375, 405, 425],[225, 1445, 83625, 4264875, 26101035, 78303105, 217508625, 652525875],[[],[1, 9],[1, 3, 9, 27],[15, 81, 459]]⟩,
    ⟨980,1,fiveSeed73,[25, 27, 45, 51, 75, 81, 85, 125],[1, 3, 9, 669, 4335, 250875, 12794625, 78303105, 234909315, 652525875, 1957577625],[[1],[],[3, 5],[1, 25, 85]]⟩,
    ⟨5078,1,fiveSeed73,[25, 27, 45, 51, 75, 81, 85, 125, 135, 153, 223, 225, 243, 255, 289, 375, 405],[3, 5, 225, 1445, 23409, 1254375, 63973125, 391515525, 1174546575, 3262629375, 9787888125],[[],[],[3, 5],[1, 25, 85]]⟩,
    ⟨12434,5,fiveSeed73,[25, 27, 45, 51, 75, 81, 85, 125, 135, 153, 223, 225, 243, 255, 289, 375, 405, 425, 459, 625, 669, 675, 729, 765, 867, 1115, 1125, 1215, 1275, 1377, 1445, 1875, 2007, 2025, 2125, 2295, 2601, 3125],[3, 125, 459, 7803, 117045, 6271875, 319865625, 1957577625, 5872732875, 16313146875, 48939440625],[[],[1, 9],[],[15, 81, 459]]⟩,
    ⟨10466,1,fiveSeed73,[25, 27, 45, 51, 75, 81, 85, 125, 135, 153, 223, 225, 243, 255, 289, 375, 405, 425, 459, 625, 669, 675],[25, 675, 4335, 70227, 3763125, 191919375, 1174546575, 3523639725, 9787888125, 29363664375],[[],[],[],[1, 25, 85]]⟩,
    ⟨71230,1,fiveSeed73,[25, 27, 45, 51, 75, 81, 85, 125, 135, 153, 223, 225, 243, 255, 289, 375, 405, 425, 459, 625, 669, 675, 729, 765, 867, 1115, 1125, 1215, 1275, 1377, 1445, 1875, 2007, 2025, 2125, 2187, 2295, 2601, 3345, 3375],[1, 75, 2025, 13005, 210681, 11289375, 575758125, 3523639725, 10570919175, 29363664375, 88090993125],[[],[],[],[]]⟩
  ]⟩,
  ⟨227, (exponentTree [0, 0, 0, 0, 0, 4, 6, 8, 10, 12, 14, 16, 18, 2, 29, 2, 51, 2, 15, 43, 21, 35, 20, 22, 2, 29, 2, 15, 21, 24, 2, 21, 57, 2, 35, 49, 27, 41, 13, 33, 19, 25, 11, 17, 9]), [
    ⟨276,5,fiveSeed73,[25, 27, 45, 51, 75, 81, 85, 125, 135, 153],[17, 51, 255, 1377, 85125, 520965, 1562895, 4341375, 13024125],[[],[1, 9],[1, 3, 9, 27],[1, 3, 17, 85, 459]]⟩,
    ⟨337,5,fiveSeed73,[25, 27, 45, 51, 75, 81, 85, 125, 135, 153, 225],[5, 51, 153, 765, 4131, 255375, 1562895, 4688685, 13024125, 39072375],[[5],[1, 9],[],[1, 3, 17, 85, 459]]⟩,
    ⟨1147,5,fiveSeed73,[25, 27, 45, 51, 75, 81, 85, 125, 135, 153, 225, 227, 243, 255, 289, 375, 405, 425],[255, 1445, 85125, 4341375, 26569215, 79707645, 221410125, 664230375],[[],[1, 9],[1, 3, 9, 27],[1, 3, 17, 85, 459]]⟩,
    ⟨909,1,fiveSeed73,[25, 27, 45, 51, 75, 81, 85, 125],[1, 15, 27, 729, 4335, 255375, 13024125, 79707645, 239122935, 664230375, 1992691125],[[1],[],[3, 5],[1, 27, 85]]⟩,
    ⟨3619,1,fiveSeed73,[25, 27, 45, 51, 75, 81, 85, 125, 135, 153, 225, 227, 243, 255, 289],[3, 2125, 23409, 1276875, 65120625, 398538225, 1195614675, 3321151875, 9963455625],[[],[],[3, 5],[1, 27, 85]]⟩,
    ⟨6258,5,fiveSeed73,[25, 27, 45, 51, 75, 81, 85, 125, 135, 153, 225, 227, 243, 255, 289, 375, 405, 425, 459, 625, 675, 681, 729, 765, 867, 1125, 1135, 1215, 1275, 1377, 1445],[15, 10625, 117045, 6384375, 325603125, 1992691125, 5978073375, 16605759375, 49817278125],[[],[1, 9],[],[1, 3, 17, 85, 459]]⟩,
    ⟨49419,1,fiveSeed73,[25, 27, 45, 51, 75, 81, 85, 125, 135, 153, 225, 227, 243, 255, 289, 375, 405, 425, 459, 625, 675, 681, 729, 765, 867, 1125, 1135, 1215, 1275, 1377, 1445, 1875, 2025, 2043, 2125, 2295],[17, 125, 3405, 39015, 2128125, 108534375, 5535253125, 33875749125, 101627247375, 282297909375, 846893728125],[[],[],[3, 5],[1, 27, 85]]⟩,
    ⟨2421432,1,fiveSeed73,[25, 27, 45, 51, 75, 81, 85, 125, 135, 153, 225, 227, 243, 255, 289, 375, 405, 425, 459, 625, 675, 681, 729, 765, 867, 1125, 1135, 1215, 1275, 1377, 1445, 1875, 2025, 2043, 2125, 2295, 2601, 3125, 3375, 3405, 3645, 3825, 3859, 4131, 4335, 4913, 5625, 5675, 6075, 6129, 6375, 6885, 7225, 7803, 9375, 10125, 10215, 10625, 11475, 11577, 12393, 13005, 14739, 15625, 16875, 17025, 18225, 18387, 19125, 19295, 20655, 21675, 23409, 24565, 28125, 28375, 30375, 30645, 31875, 34425, 34731, 36125, 39015, 44217, 46875, 50625, 51075, 53125, 55161, 57375, 57885, 61965, 65025],[1, 5, 2125, 210681, 10640625, 542671875, 27676265625, 169378745625, 508136236875, 1411489546875, 4234468640625],[[],[],[],[]]⟩,
    ⟨5717,1,fiveSeed73,[25, 27, 45, 51, 75, 81, 85, 125, 135, 153, 225, 227, 243, 255, 289, 375, 405, 425],[1, 9, 6375, 70227, 3830625, 195361875, 1195614675, 3586844025, 9963455625, 29890366875],[[],[],[],[1, 27, 85]]⟩,
    ⟨365020,1,fiveSeed73,[25, 27, 45, 51, 75, 81, 85, 125, 135, 153, 225, 227, 243, 255, 289, 375, 405, 425, 459, 625, 675, 681, 729, 765, 867, 1125, 1135, 1215, 1275, 1377, 1445, 1875, 2025, 2043, 2125, 2187, 2295, 2601, 3375, 3405, 3645, 3825, 3859, 4131, 4335, 4913, 5625, 5675, 6075, 6129, 6375, 6885, 7225, 7803, 10125, 10215, 10625, 10935, 11475, 11577, 12393],[3, 17, 85, 867, 24565, 1276875, 65120625, 3321151875, 20325449475, 60976348425, 169378745625, 508136236875],[[],[],[],[]]⟩,
    ⟨44455,1,fiveSeed73,[25, 27, 45, 51, 75, 81, 85, 125, 135, 153, 225, 227, 243, 255, 289, 375, 405, 425, 459, 625, 675, 681, 729, 765, 867, 1125, 1135, 1215, 1275, 1377, 1445, 1875, 2025, 2043, 2125],[1, 3, 27, 19125, 210681, 11491875, 586085625, 3586844025, 10760532075, 29890366875, 89671100625],[[1],[],[],[1, 27, 85]]⟩
  ]⟩,
  ⟨229, (exponentTree [0, 0, 0, 0, 0, 4, 6, 8, 10, 12, 14, 16, 18, 20, 22, 2, 29, 51, 15, 43, 21, 35, 24, 26, 2, 21, 57, 2, 35, 49, 27, 41, 13, 33, 19, 25, 11, 17, 9]), [
    ⟨273,5,fiveSeed73,[25, 27, 45, 51, 75, 81, 85, 125, 135],[3, 5, 75, 255, 1377, 85875, 525555, 1576665, 4379625, 13138875],[[],[1, 9],[1, 3, 9, 27],[1, 25, 85, 459]]⟩,
    ⟨333,5,fiveSeed73,[25, 27, 45, 51, 75, 81, 85, 125, 135, 153],[25, 229, 765, 4131, 257625, 1576665, 4729995, 13138875, 39416625],[[5],[1, 9],[],[1, 25, 85, 459]]⟩,
    ⟨1099,5,fiveSeed73,[25, 27, 45, 51, 75, 81, 85, 125, 135, 153, 225, 229, 243, 255, 289, 375, 405],[15, 255, 1445, 85875, 4379625, 26803305, 80409915, 223360875, 670082625],[[],[1, 9],[1, 3, 9, 27],[1, 25, 85, 459]]⟩,
    ⟨878,1,fiveSeed73,[25, 27, 45, 51, 75, 81, 85, 125],[1, 51, 765, 4335, 257625, 13138875, 80409915, 241229745, 670082625, 2010247875],[[1],[],[3, 5],[1, 3, 25, 85]]⟩,
    ⟨3175,1,fiveSeed73,[25, 27, 45, 51, 75, 81, 85, 125, 135, 153, 225, 229, 243, 255],[1, 3, 9, 45, 2295, 23409, 1288125, 65694375, 402049575, 1206148725, 3350413125, 10051239375],[[],[],[3, 5],[1, 3, 25, 85]]⟩,
    ⟨5039,5,fiveSeed73,[25, 27, 45, 51, 75, 81, 85, 125, 135, 153, 225, 229, 243, 255, 289, 375, 405, 425, 459, 625, 675, 687, 729, 765, 867, 1125, 1145, 1215, 1275],[1, 85, 11679, 117045, 6440625, 328471875, 2010247875, 6030743625, 16752065625, 50256196875],[[],[1, 9],[],[1, 25, 85, 459]]⟩,
    ⟨16984,1,fiveSeed73,[25, 27, 45, 51, 75, 81, 85, 125, 135, 153, 225, 229, 243, 255, 289, 375, 405, 425, 459, 625, 675, 687, 729, 765, 867, 1125],[1, 3, 25, 3893, 39015, 2146875, 109490625, 5584021875, 34174213875, 102522641625, 284785115625, 854355346875],[[],[],[3, 5],[1, 3, 25, 85]]⟩,
    ⟨71706,5,fiveSeed73,[25, 27, 45, 51, 75, 81, 85, 125, 135, 153, 225, 229, 243, 255, 289, 375, 405, 425, 459, 625, 675, 687, 729, 765, 867, 1125, 1145, 1215, 1275, 1377, 1445, 1875, 2025, 2061, 2125, 2295, 2601, 3125, 3375, 3435, 3645, 3825, 3893, 4131, 4335, 4913, 5625, 5725, 6075, 6183, 6375, 6885, 7225, 7803, 9375, 10125, 10305, 10625, 11475, 11679, 12393],[1, 25, 85, 3893, 210681, 10734375, 547453125, 27920109375, 170871069375, 512613208125, 1423925578125, 4271776734375],[[],[1, 9],[1, 3, 9, 27],[]]⟩,
    ⟨130264,1,fiveSeed73,[25, 27, 45, 51, 75, 81, 85, 125, 135, 153, 225, 229, 243, 255, 289, 375, 405, 425, 459, 625, 675, 687, 729, 765, 867, 1125, 1145, 1215, 1275, 1377, 1445, 1875, 2025, 2061, 2125, 2295, 2601, 3125, 3375, 3435, 3645, 3825, 3893, 4131, 4335, 4913, 5625],[3, 5, 75, 1275, 13005, 903125, 48245949, 2458171875, 125366765625, 6393705046875, 39129474886875, 117388424660625, 326078957390625, 978236872171875],[[],[],[3, 5],[1, 3, 25, 85]]⟩,
    ⟨145990,5,fiveSeed73,[25, 27, 45, 51, 75, 81, 85, 125, 135, 153, 225, 229, 243, 255, 289, 375, 405, 425, 459, 625, 675, 687, 729, 765, 867, 1125, 1145, 1215, 1275, 1377, 1445, 1875, 2025, 2061, 2125, 2295, 2601, 3125, 3375, 3435, 3645, 3825, 3893, 4131, 4335, 4913, 5625, 5725, 6075, 6183, 6375, 6885, 7225, 7803, 9375, 10125, 10305, 10625, 11475, 11679, 12393, 13005, 14739, 15625, 16875, 17175, 18225, 18549, 19125, 19465, 20655, 21675],[3, 5, 135, 1445, 70227, 4515625, 241229745, 12290859375, 626833828125, 31968525234375, 195647374434375, 586942123303125, 1630394786953125, 4891184360859375],[[],[1, 9],[],[1, 25, 85, 459]]⟩,
    ⟨99967,1,fiveSeed73,[25, 27, 45, 51, 75, 81, 85, 125, 135, 153, 225, 229, 243, 255, 289, 375, 405, 425, 459, 625, 675, 687, 729, 765, 867, 1125, 1145, 1215, 1275, 1377, 1445, 1875, 2025, 2061, 2125, 2187, 2295, 2601, 3375, 3435, 3645, 3825, 3893, 4131],[5, 17, 153, 6885, 70227, 3864375, 197083125, 1206148725, 3618446175, 10051239375, 30153718125],[[],[],[3, 5],[1, 3, 25, 85]]⟩,
    ⟨16356,1,fiveSeed73,[25, 27, 45, 51, 75, 81, 85, 125, 135, 153, 225, 229, 243, 255, 289, 375, 405, 425, 459, 625, 675, 687, 729, 765, 867, 1125],[1, 15, 51, 459, 20655, 210681, 11593125, 591249375, 3618446175, 10855338525, 30153718125, 90461154375],[[1],[],[],[1, 3, 25, 85]]⟩
  ]⟩,
  ⟨233, (exponentTree [0, 0, 0, 0, 0, 4, 6, 8, 10, 12, 14, 16, 18, 2, 15, 2, 65, 21, 57, 20, 22, 2, 51, 2, 15, 43, 2, 21, 2, 57, 35, 49, 27, 41, 13, 33, 19, 25, 11, 17, 9]), [
    ⟨268,5,fiveSeed73,[25, 27, 45, 51, 75, 81, 85, 125, 135],[1, 27, 85, 255, 1377, 87375, 534735, 1604205, 4456125, 13368375],[[],[1, 9],[1, 3, 9, 27],[9, 27, 85, 459]]⟩,
    ⟨325,5,fiveSeed73,[25, 27, 45, 51, 75, 81, 85, 125, 135, 153],[1, 3, 85, 255, 765, 4131, 262125, 1604205, 4812615, 13368375, 40105125],[[5],[1, 9],[],[9, 27, 85, 459]]⟩,
    ⟨1015,5,fiveSeed73,[25, 27, 45, 51, 75, 81, 85, 125, 135, 153, 225, 233, 243, 255, 289, 375, 405],[45, 255, 1445, 87375, 4456125, 27271485, 81814455, 227262375, 681787125],[[],[1, 9],[1, 3, 9, 27],[9, 27, 85, 459]]⟩,
    ⟨824,1,fiveSeed73,[25, 27, 45, 51, 75, 81, 85],[1, 3, 9, 27, 867, 4335, 262125, 13368375, 81814455, 245443365, 681787125, 2045361375],[[1],[],[3, 5],[1, 3, 27, 85]]⟩,
    ⟨14251,5,fiveSeed73,[25, 27, 45, 51, 75, 81, 85, 125, 135, 153, 225, 233, 243, 255, 289, 375, 405, 425, 459, 625, 675, 699, 729, 765, 867, 1125, 1165, 1215, 1275, 1377, 1445, 1875, 2025, 2097, 2125, 2295, 2601, 3375, 3495, 3645],[3, 17, 27, 153, 2601, 23409, 1310625, 66841875, 409072275, 1227216825, 3408935625, 10226806875],[[],[1, 9],[1, 3, 9, 27],[9, 27, 85, 459]]⟩,
    ⟨11724,1,fiveSeed73,[25, 27, 45, 51, 75, 81, 85, 125, 135, 153, 225, 233, 243, 255, 289, 375, 405, 425, 459, 625, 675, 699, 729],[1, 3, 9, 135, 459, 7803, 70227, 3931875, 200525625, 1227216825, 3681650475, 10226806875, 30680420625],[[],[],[3, 5],[1, 3, 27, 85]]⟩,
    ⟨7330,1,fiveSeed73,[25, 27, 45, 51, 75, 81, 85, 125, 135, 153, 225, 233, 243, 255, 289, 375, 405, 425, 459],[3, 85, 289, 1445, 23409, 210681, 11795625, 601576875, 3681650475, 11044951425, 30680420625, 92041261875],[[1],[],[],[1, 3, 27, 85]]⟩,
    ⟨477260,1,fiveSeed73,[25, 27, 45, 51, 75, 81, 85, 125, 135, 153, 225, 233, 243, 255, 289, 375, 405, 425, 459, 625, 675, 699, 729, 765, 867, 1125, 1165, 1215, 1275, 1377, 1445, 1875, 2025, 2097, 2125, 2187, 2295, 2601, 3375, 3495, 3645, 3825, 3961, 4131, 4335, 4913, 5625, 5825, 6075, 6291, 6375, 6561, 6885, 7225, 7803, 10125, 10485, 10625, 10935, 11475, 11883, 12393, 13005, 14739, 16875],[1, 3, 25, 4913, 73695, 3931875, 200525625, 10226806875, 62588058075, 187764174225, 521567150625, 1564701451875],[[],[],[3, 5],[]]⟩,
    ⟨30479,1,fiveSeed73,[25, 27, 45, 51, 75, 81, 85, 125, 135, 153, 225, 233, 243, 255, 289, 375, 405, 425, 459, 625, 675, 699, 729, 765, 867, 1125, 1165, 1215, 1275, 1377, 1445],[1, 3, 27, 405, 2601, 39015, 351135, 19659375, 1002628125, 6136084125, 18408252375, 51134034375, 153402103125],[[],[],[],[1, 3, 27, 85]]⟩,
    ⟨36550417,1,fiveSeed73,[25, 27, 45, 51, 75, 81, 85, 125, 135, 153, 225, 233, 243, 255, 289, 375, 405, 425, 459, 625, 675, 699, 729, 765, 867, 1125, 1165, 1215, 1275, 1377, 1445, 1875, 2025, 2097, 2125, 2187, 2295, 2601, 3125, 3375, 3495, 3645, 3825, 3961, 4131, 4335, 5625, 5825, 6075, 6291, 6375, 6885, 7225, 7803, 9375, 10125, 10485, 10625, 10935, 11475, 11883, 12393, 13005, 15625, 16875, 17475, 18225, 18873, 19125, 19805, 20655, 21675, 23409, 28125, 29125, 30375, 31455, 31875, 34425, 35649, 36125, 37179, 39015, 46875, 50625, 52425, 53125, 54675, 56619, 57375, 59415, 61965, 65025, 67337, 70227, 84375, 87375, 91125, 94365, 95625, 99025, 103275, 106947, 108375, 117045, 140625, 145625, 151875, 157275, 159375, 169857, 172125, 178245, 180625, 185895, 195075, 202011, 210681, 253125, 262125, 265625, 273375, 283095, 286875, 297075, 309825, 320841, 325125, 336685, 351135, 421875, 436875, 455625, 471825, 478125, 495125, 509571, 516375, 534735, 541875, 585225, 606033, 632043, 728125, 759375, 786375, 796875, 849285],[1, 25, 2187, 145625, 1818099, 98296875, 5013140625, 30680420625, 92041261875, 255670171875, 767010515625],[[],[],[],[]]⟩
  ]⟩,
  ⟨239, (exponentTree [0, 0, 0, 0, 0, 4, 6, 8, 10, 12, 14, 16, 2, 21, 18, 20, 22, 2, 15, 73, 65, 24, 2, 51, 2, 15, 2, 65, 43, 2, 21, 57, 35, 49, 27, 41, 13, 33, 19, 25, 11, 17, 9]), [
    ⟨260,5,fiveSeed73,[25, 27, 45, 51, 75, 81, 85, 125, 135],[3, 5, 405, 1377, 89625, 548505, 1645515, 4570875, 13712625],[[],[1, 9],[1, 3, 9, 27],[1, 135, 459]]⟩,
    ⟨314,5,fiveSeed73,[25, 27, 45, 51, 75, 81, 85, 125, 135, 153],[1, 3, 25, 1215, 4131, 268875, 1645515, 4936545, 13712625, 41137875],[[5],[1, 9],[],[1, 135, 459]]⟩,
    ⟨914,5,fiveSeed73,[25, 27, 45, 51, 75, 81, 85, 125, 135, 153, 225, 239, 243, 255, 289, 375],[5, 51, 289, 1445, 89625, 4570875, 27973755, 83921265, 233114625, 699343875],[[],[1, 9],[1, 3, 9, 27],[1, 135, 459]]⟩,
    ⟨756,1,fiveSeed73,[25, 27, 45, 51, 75, 81, 85],[5, 17, 153, 867, 4335, 268875, 13712625, 83921265, 251763795, 699343875, 2098031625],[[1],[],[3, 5],[9, 25, 85]]⟩,
    ⟨5606,5,fiveSeed73,[25, 27, 45, 51, 75, 81, 85, 125, 135, 153, 225, 239, 243, 255, 289, 375, 405, 425, 459, 625, 675, 717, 729, 765, 867, 1125, 1195, 1215, 1275, 1377],[1, 15, 85, 3375, 23409, 1344375, 68563125, 419606325, 1258818975, 3496719375, 10490158125],[[],[1, 9],[1, 3, 9, 27],[1, 135, 459]]⟩,
    ⟨24347,1,fiveSeed73,[25, 27, 45, 51, 75, 81, 85, 125, 135, 153, 225, 239, 243, 255, 289, 375, 405, 425, 459, 625, 675, 717, 729, 765, 867, 1125, 1195, 1215, 1275],[1, 3, 17, 289, 10125, 70227, 4033125, 205689375, 1258818975, 3776456925, 10490158125, 31470474375],[[1],[],[3, 5],[9, 25, 85]]⟩,
    ⟨12985,5,fiveSeed73,[25, 27, 45, 51, 75, 81, 85, 125, 135, 153, 225, 239, 243, 255, 289, 375, 405, 425, 459, 625, 675, 717, 729, 765, 867, 1125, 1195, 1215, 1275, 1377, 1445, 1875, 2025, 2125, 2151, 2187, 2295, 2601, 3125],[3, 17, 85, 1445, 50625, 351135, 20165625, 1028446875, 6294094875, 18882284625, 52450790625, 157352371875],[[],[1, 9],[],[1, 135, 459]]⟩,
    ⟨25386,1,fiveSeed73,[25, 27, 45, 51, 75, 81, 85, 125, 135, 153, 225, 239, 243, 255, 289, 375, 405, 425, 459, 625, 675, 717, 729, 765, 867, 1125, 1195, 1215, 1275],[1, 5, 27, 289, 4335, 151875, 1053405, 60496875, 3085340625, 18882284625, 56646853875, 157352371875, 472057115625],[[],[],[],[9, 25, 85]]⟩,
    ⟨181137,1,fiveSeed73,[25, 27, 45, 51, 75, 81, 85, 125, 135, 153, 225, 239, 243, 255, 289, 375, 405, 425, 459, 625, 675, 717, 729, 765, 867, 1125, 1195, 1215, 1275, 1377, 1445, 1875, 2025, 2125, 2151, 2187, 2295, 2601, 3125, 3375, 3585, 3645, 3825, 4063, 4131, 4335, 5625, 5975, 6075, 6375, 6453],[15, 85, 867, 13005, 455625, 3160215, 181490625, 9256021875, 56646853875, 169940561625, 472057115625, 1416171346875],[[],[],[],[9, 25, 85]]⟩,
    ⟨164142,1,fiveSeed73,[25, 27, 45, 51, 75, 81, 85, 125, 135, 153, 225, 239, 243, 255, 289, 375, 405, 425, 459, 625, 675, 717, 729, 765, 867, 1125, 1195, 1215, 1275, 1377, 1445, 1875, 2025, 2125, 2151, 2187, 2295, 2601, 3125, 3375, 3585, 3645, 3825, 4063, 4131, 4335, 5625, 5975, 6075, 6375],[3, 9, 289, 2601, 39015, 1366875, 9480645, 544471875, 27768065625, 169940561625, 509821684875, 1416171346875, 4248514040625],[[1],[],[],[]]⟩,
    ⟨175534,1,fiveSeed73,[25, 27, 45, 51, 75, 81, 85, 125, 135, 153, 225, 239, 243, 255, 289, 375, 405, 425, 459, 625, 675, 717, 729, 765, 867, 1125, 1195, 1215, 1275, 1377, 1445, 1875, 2025, 2125, 2151, 2187, 2295, 2601, 3125, 3375, 3585, 3645, 3825, 4063, 4131, 4335, 5625, 5975, 6075, 6375, 6453],[25, 225, 6561, 448125, 5594751, 302484375, 15426703125, 94411423125, 283234269375, 786761859375, 2360285578125],[[],[],[],[]]⟩
  ]⟩,
  ⟨241, (exponentTree [0, 0, 0, 0, 0, 4, 6, 8, 10, 12, 14, 16, 18, 2, 29, 2, 15, 2, 43, 21, 20, 22, 24, 2, 51, 2, 15, 2, 73, 65, 43, 2, 21, 57, 35, 49, 27, 41, 13, 33, 19, 25, 11, 17, 9]), [
    ⟨258,5,fiveSeed73,[25, 27, 45, 51, 75, 81, 85, 125, 135],[3, 425, 1377, 90375, 553095, 1659285, 4609125, 13827375],[[],[1, 9],[1, 3, 9, 27],[1, 5, 135, 459]]⟩,
    ⟨310,5,fiveSeed73,[25, 27, 45, 51, 75, 81, 85, 125, 135, 153],[5, 9, 1275, 4131, 271125, 1659285, 4977855, 13827375, 41482125],[[5],[1, 9],[],[1, 5, 135, 459]]⟩,
    ⟨886,5,fiveSeed73,[25, 27, 45, 51, 75, 81, 85, 125, 135, 153, 225, 241, 243, 255, 289, 375],[3, 17, 51, 289, 1445, 90375, 4609125, 28207845, 84623535, 235065375, 705196125],[[],[1, 9],[1, 3, 9, 27],[1, 5, 135, 459]]⟩,
    ⟨737,1,fiveSeed73,[25, 27, 45, 51, 75, 81, 85],[1, 15, 51, 153, 867, 4335, 271125, 13827375, 84623535, 253870605, 705196125, 2115588375],[[1],[],[3, 5],[3, 5, 27, 85]]⟩,
    ⟨4690,5,fiveSeed73,[25, 27, 45, 51, 75, 81, 85, 125, 135, 153, 225, 241, 243, 255, 289, 375, 405, 425, 459, 625, 675, 723, 729, 765, 867, 1125, 1205, 1215, 1275],[5, 51, 3645, 23409, 1355625, 69136875, 423117675, 1269353025, 3525980625, 10577941875],[[],[1, 9],[1, 3, 9, 27],[1, 5, 135, 459]]⟩,
    ⟨13168,1,fiveSeed73,[25, 27, 45, 51, 75, 81, 85, 125, 135, 153, 225, 241, 243, 255, 289, 375, 405, 425, 459, 625, 675, 723, 729, 765],[5, 17, 153, 10935, 70227, 4066875, 207410625, 1269353025, 3808059075, 10577941875, 31733825625],[[1],[],[3, 5],[3, 5, 27, 85]]⟩,
    ⟨8938,5,fiveSeed73,[25, 27, 45, 51, 75, 81, 85, 125, 135, 153, 225, 241, 243, 255, 289, 375, 405, 425, 459, 625, 675, 723, 729, 765, 867, 1125, 1205, 1215, 1275, 1377, 1445, 1875, 2025, 2125, 2169],[3, 5, 867, 54675, 351135, 20334375, 1037053125, 6346765125, 19040295375, 52889709375, 158669128125],[[],[1, 9],[],[1, 5, 135, 459]]⟩,
    ⟨662595,1,fiveSeed73,[25, 27, 45, 51, 75, 81, 85, 125, 135, 153, 225, 241, 243, 255, 289, 375, 405, 425, 459, 625, 675, 723, 729, 765, 867, 1125, 1205, 1215, 1275, 1377, 1445, 1875, 2025, 2125, 2169, 2187, 2295, 2601, 3125, 3375, 3615, 3645, 3825, 4097, 4131, 4335, 4913, 5625, 6025, 6075, 6375, 6507, 6885, 7225, 7803, 9375, 10125, 10625, 10845, 10935, 11475, 12291, 12393, 13005, 14739, 16875, 18075, 18225, 19125, 19521, 20485],[1, 3, 25, 675, 4913, 73695, 6834375, 345684375, 17629903125, 107895007125, 323685021375, 899125059375, 2697375178125],[[],[],[],[]]⟩,
    ⟨42637,1,fiveSeed73,[25, 27, 45, 51, 75, 81, 85, 125, 135, 153, 225, 241, 243, 255, 289, 375, 405, 425, 459, 625, 675, 723, 729, 765, 867, 1125, 1205, 1215, 1275, 1377, 1445, 1875, 2025, 2125],[1, 3, 27, 2601, 164025, 1053405, 61003125, 3111159375, 19040295375, 57120886125, 158669128125, 476007384375],[[1],[],[],[3, 5, 27, 85]]⟩,
    ⟨97484,5,fiveSeed73,[25, 27, 45, 51, 75, 81, 85, 125, 135, 153, 225, 241, 243, 255, 289, 375, 405, 425, 459, 625, 675, 723, 729, 765, 867, 1125, 1205, 1215, 1275, 1377, 1445, 1875, 2025, 2125, 2169, 2187, 2295, 2601, 3125, 3375, 3615, 3645, 3825, 4097, 4131, 4335, 5625, 6025, 6075, 6375, 6507, 6561, 6885, 7225, 7803, 9375, 10125, 10625, 10845, 10935, 11475, 12291, 12393, 13005, 15625, 16875],[5, 51, 459, 2601, 455625, 5641569, 305015625, 15555796875, 95201476875, 285604430625, 793345640625, 2380036921875],[[],[1, 9],[],[1, 5, 135, 459]]⟩,
    ⟨156145,1,fiveSeed73,[25, 27, 45, 51, 75, 81, 85, 125, 135, 153, 225, 241, 243, 255, 289, 375, 405, 425, 459, 625, 675, 723, 729, 765, 867, 1125, 1205, 1215, 1275, 1377, 1445, 1875, 2025, 2125, 2169, 2187, 2295, 2601, 3125, 3375, 3615, 3645, 3825, 4097, 4131, 4335, 5625, 6025, 6075],[5, 17, 85, 1445, 7803, 1366875, 16924707, 915046875, 46667390625, 285604430625, 856813291875, 2380036921875, 7140110765625],[[],[],[],[]]⟩
  ]⟩,
  ⟨251, (exponentTree [0, 0, 0, 0, 0, 0, 4, 6, 8, 10, 12, 14, 16, 18, 20, 22, 24, 2, 81, 2, 29, 15, 73, 65, 26, 2, 15, 28, 2, 29, 2, 15, 51, 2, 65, 43, 21, 57, 35, 49, 27, 41, 13, 33, 19, 25, 11, 17, 9]), [
    ⟨295,5,fiveSeed73,[25, 27, 45, 51, 75, 81, 85, 125, 135, 153],[1, 1377, 4267, 282375, 1728135, 5184405, 14401125, 43203375],[[5],[1, 9],[],[1, 3, 9, 153, 459]]⟩,
    ⟨772,5,fiveSeed73,[25, 27, 45, 51, 75, 81, 85, 125, 135, 153, 225, 243, 251, 255, 289],[1, 9, 425, 1445, 94125, 4800375, 29378295, 88134885, 244819125, 734457375],[[],[1, 9],[1, 3, 9, 27],[1, 3, 9, 153, 459]]⟩,
    ⟨657,1,fiveSeed73,[25, 27, 45, 51, 75, 81],[1, 9, 27, 1275, 4335, 282375, 14401125, 88134885, 264404655, 734457375, 2203372125],[[1],[],[3, 5],[125]]⟩,
    ⟨2637,5,fiveSeed73,[25, 27, 45, 51, 75, 81, 85, 125, 135, 153, 225, 243, 251, 255, 289, 375, 405, 425, 459, 625, 675, 729, 753, 765],[5, 27, 459, 4335, 23409, 1411875, 72005625, 440674425, 1322023275, 3672286875, 11016860625],[[],[1, 9],[1, 3, 9, 27],[625]]⟩,
    ⟨4133,1,fiveSeed73,[25, 27, 45, 51, 75, 81, 85, 125, 135, 153, 225, 243, 251, 255, 289],[1, 5, 17, 675, 11475, 72539, 4235625, 216016875, 1322023275, 3966069825, 11016860625, 33050581875],[[1],[],[3, 5],[125]]⟩,
    ⟨13458,5,fiveSeed73,[25, 27, 45, 51, 75, 81, 85, 125, 135, 153, 225, 243, 251, 255, 289, 375, 405, 425, 459, 625, 675, 729, 753, 765, 867, 1125, 1215, 1255, 1275, 1377, 1445, 1875, 2025, 2125, 2187, 2259, 2295, 2601, 3125],[3, 27, 85, 3375, 57375, 362695, 21178125, 1080084375, 6610116375, 19830349125, 55084303125, 165252909375],[[],[1, 9],[1, 3, 9, 27],[625]]⟩,
    ⟨7972,5,fiveSeed73,[25, 27, 45, 51, 75, 81, 85, 125, 135, 153, 225, 243, 251, 255, 289, 375, 405, 425, 459, 625, 675, 729, 753, 765, 867, 1125, 1215, 1255, 1275, 1377, 1445, 1875, 2025, 2125],[15, 85, 1875, 180625, 1088085, 63534375, 3240253125, 19830349125, 59491047375, 165252909375, 495758728125],[[5],[1, 9],[],[625]]⟩,
    ⟨27258,1,fiveSeed73,[25, 27, 45, 51, 75, 81, 85, 125, 135, 153, 225, 243, 251, 255, 289, 375, 405, 425, 459, 625, 675, 729, 753, 765, 867, 1125, 1215, 1255, 1275, 1377],[9, 15, 153, 867, 24565, 397953, 21178125, 1080084375, 55084303125, 337115935125, 1011347805375, 2809299459375, 8427898378125],[[],[],[3, 5],[125]]⟩,
    ⟨355198,1,fiveSeed73,[25, 27, 45, 51, 75, 81, 85, 125, 135, 153, 225, 243, 251, 255, 289, 375, 405, 425, 459, 625, 675, 729, 753, 765, 867, 1125, 1215, 1255, 1275, 1377, 1445, 1875, 2025, 2125, 2187, 2259, 2295, 2601, 3125, 3375, 3645, 3765, 3825, 4131, 4267, 4335, 4913, 5625, 6075, 6275, 6375, 6561, 6777, 6885, 7225, 7803, 9375, 10125, 10625, 10935, 11295],[5, 51, 289, 37179, 1233163, 63534375, 3240253125, 165252909375, 1011347805375, 3034043416125, 8427898378125, 25283695134375],[[],[],[3, 5],[125]]⟩,
    ⟨570454,1,fiveSeed73,[25, 27, 45, 51, 75, 81, 85, 125, 135, 153, 225, 243, 251, 255, 289, 375, 405, 425, 459, 625, 675, 729, 753, 765, 867, 1125, 1215, 1255, 1275, 1377, 1445, 1875, 2025, 2125, 2187, 2259, 2295, 2601, 3125, 3375, 3645, 3765, 3825, 4131, 4267, 4335, 4913, 5625, 6075, 6275, 6375, 6561, 6777, 6885, 7225, 7803, 9375, 10125, 10625, 10935, 11295, 11475, 12393, 12801, 13005, 14739, 16875, 18225, 18825],[1, 15, 153, 867, 111537, 3699489, 190603125, 9720759375, 495758728125, 3034043416125, 9102130248375, 25283695134375, 75851085403125],[[1],[],[3, 5],[]]⟩,
    ⟨285857,1,fiveSeed73,[25, 27, 45, 51, 75, 81, 85, 125, 135, 153, 225, 243, 251, 255, 289, 375, 405, 425, 459, 625, 675, 729, 753, 765, 867, 1125, 1215, 1255, 1275, 1377, 1445, 1875, 2025, 2125, 2187, 2259, 2295, 2601, 3125, 3375, 3645, 3765, 3825, 4131, 4267, 4335, 4913, 5625, 6075, 6275, 6375, 6561, 6777, 6885, 7225, 7803, 9375, 10125],[1, 15, 135, 6885, 253125, 27995787, 928571739, 47841384375, 2439910603125, 124435440759375, 761544897447375, 2284634692342125, 6346207478728125, 19038622436184375],[[],[],[],[125]]⟩,
    ⟨736606,1,fiveSeed73,[25, 27, 45, 51, 75, 81, 85, 125, 135, 153, 225, 243, 251, 255, 289, 375, 405, 425, 459, 625, 675, 729, 753, 765, 867, 1125, 1215, 1255, 1275, 1377, 1445, 1875, 2025, 2125, 2187, 2259, 2295, 2601, 3125, 3375, 3645, 3765, 3825, 4131, 4267, 4335, 4913, 5625, 6075, 6275, 6375, 6561, 6777, 6885, 7225, 7803, 9375, 10125, 10625, 10935, 11295, 11475, 12393, 12801, 13005, 14739, 15625, 16875, 18225, 18825, 19125, 20331, 20655],[3, 17, 289, 4913, 122825, 1989765, 105890625, 5400421875, 275421515625, 1685579675625, 5056739026875, 14046497296875, 42139491890625],[[],[],[3, 5],[]]⟩,
    ⟨1884645,5,fiveSeed73,[25, 27, 45, 51, 75, 81, 85, 125, 135, 153, 225, 243, 251, 255, 289, 375, 405, 425, 459, 625, 675, 729, 753, 765, 867, 1125, 1215, 1255, 1275, 1377, 1445, 1875, 2025, 2125, 2187, 2259, 2295, 2601, 3125, 3375, 3645, 3765, 3825, 4131, 4267, 4335, 4913, 5625, 6075, 6275, 6375, 6561, 6777, 6885, 7225, 7803, 9375, 10125, 10625, 10935, 11295, 11475, 12393, 12801, 13005, 14739, 15625, 16875, 18225, 18825, 19125, 20331, 20655, 21335, 21675, 23409, 24565, 28125, 30375, 31375, 31875, 32805, 33885, 34425, 36125, 37179, 38403, 39015, 44217, 46875, 50625, 53125, 54675, 56475, 57375, 60993, 61965, 64005, 65025, 70227, 72539, 73695, 78125, 84375, 91125, 94125, 95625, 101655, 103275, 106675, 108375, 111537, 115209, 117045, 122825, 132651, 140625, 151875, 156875, 159375, 164025, 169425, 172125, 180625, 182979, 185895],[5, 9, 375, 7803, 632043, 9948825, 529453125, 27002109375, 1377107578125, 8427898378125, 25283695134375, 70232486484375, 210697459453125],[[],[1, 9],[],[]]⟩
  ]⟩,
  ⟨257, (exponentTree [0, 0, 4, 17, 9]), [
    ⟨65535,5,fiveSeed70,[27, 45, 51, 85, 135, 153, 255, 257, 459, 765, 771, 1285, 2295, 2313, 3855, 4369, 6939, 11565, 13107, 21845, 34695, 39321, 65535],[5, 9, 27, 85, 3855, 6939, 21845, 65535, 196605],[[5],[1, 9],[1, 3, 9, 27],[1, 27, 153, 459]]⟩
  ]⟩
]

set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
private theorem fiveGroup3_5_17_5_ok :
    fiveGroup3_5_17_5.all (checkFullFiveBucket [3, 5, 17]) = true := by decide +kernel

private def fiveGroup3_5_17_6 : List FullFiveBucket := [
  ⟨263, (exponentTree [0, 0, 4, 17, 9]), [
    ⟨9581,5,fiveSeed70,[27, 45, 51, 85, 135, 153, 255, 263, 459, 765, 789, 1315, 2295, 2367, 3945, 4471, 7101],[17, 27, 85, 3945, 7101, 22355, 67065, 201195],[[5],[1, 9],[1, 3, 9, 27],[1, 15, 27, 153, 459]]⟩
  ]⟩,
  ⟨269, (exponentTree [0, 0, 4, 17, 9]), [
    ⟨5277,5,fiveSeed70,[27, 45, 51, 85, 135, 153, 255, 269, 459, 765, 807, 1345, 2295, 2421, 4035, 4573],[3, 17, 27, 85, 4035, 7263, 22865, 68595, 205785],[[5],[1, 9],[1, 3, 9, 27],[1, 3, 9, 45, 153, 459]]⟩
  ]⟩,
  ⟨271, (exponentTree [0, 0, 4, 17, 9]), [
    ⟨4607,5,fiveSeed70,[27, 45, 51, 85, 135, 153, 255, 271, 459, 765, 813, 1355, 2295, 2439, 4065],[3, 45, 85, 4065, 7317, 23035, 69105, 207315],[[5],[1, 9],[1, 3, 9, 27],[3, 9, 51, 153, 459]]⟩
  ]⟩,
  ⟨277, (exponentTree [0, 0, 4, 17, 9]), [
    ⟨3364,5,fiveSeed70,[27, 45, 51, 85, 135, 153, 255, 277, 459, 765, 831, 1385, 2295, 2493],[1, 135, 4155, 7479, 23545, 70635, 211905],[[5],[1, 9],[1, 3, 9, 27],[27, 51, 153, 459]]⟩
  ]⟩,
  ⟨281, (exponentTree [0, 0, 4, 17, 9]), [
    ⟨2867,5,fiveSeed70,[27, 45, 51, 85, 135, 153, 255, 281, 459, 765, 843, 1405, 2295, 2529],[3, 135, 4215, 7587, 23885, 71655, 214965],[[5],[1, 9],[1, 3, 9, 27],[3, 85, 153, 459]]⟩
  ]⟩,
  ⟨283, (exponentTree [0, 0, 4, 17, 9]), [
    ⟨2673,5,fiveSeed70,[27, 45, 51, 85, 135, 153, 255, 283, 459, 765, 849, 1415, 2295],[1, 3, 135, 4245, 7641, 24055, 72165, 216495],[[5],[1, 9],[1, 3, 9, 27],[3, 5, 85, 153, 459]]⟩
  ]⟩,
  ⟨293, (exponentTree [0, 0, 4, 17, 9]), [
    ⟨2020,5,fiveSeed70,[27, 45, 51, 85, 135, 153, 255, 293, 459, 765, 879, 1465, 2295],[9, 135, 4395, 7911, 24905, 74715, 224145],[[5],[1, 9],[1, 3, 9, 27],[1, 15, 255, 459]]⟩
  ]⟩,
  ⟨307, (exponentTree [0, 0, 4, 17, 9]), [
    ⟨1535,5,fiveSeed70,[27, 45, 51, 85, 135, 153, 255, 307, 459, 765, 921, 1535],[1, 15, 135, 4605, 8289, 26095, 78285, 234855],[[5],[1, 9],[1, 3, 9, 27],[765]]⟩
  ]⟩
]

set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
private theorem fiveGroup3_5_17_6_ok :
    fiveGroup3_5_17_6.all (checkFullFiveBucket [3, 5, 17]) = true := by decide +kernel

private def fiveGroup3_5_17_7 : List FullFiveBucket := [
  ⟨311, (exponentTree [0, 0, 4, 17, 9]), [
    ⟨1442,5,fiveSeed70,[27, 45, 51, 85, 135, 153, 255, 311, 459, 765, 933, 1555],[153, 4665, 8397, 26435, 79305, 237915],[[5],[1, 9],[1, 3, 9, 27],[1, 9, 765]]⟩
  ]⟩,
  ⟨313, (exponentTree [0, 0, 4, 17, 9]), [
    ⟨1401,5,fiveSeed70,[27, 45, 51, 85, 135, 153, 255, 313, 459, 765, 939, 1565],[1, 153, 4695, 8451, 26605, 79815, 239445],[[5],[1, 9],[1, 3, 9, 27],[15, 765]]⟩
  ]⟩,
  ⟨317, (exponentTree [0, 0, 4, 17, 9]), [
    ⟨1326,5,fiveSeed70,[27, 45, 51, 85, 135, 153, 255, 317, 459, 765, 951, 1585],[3, 153, 4755, 8559, 26945, 80835, 242505],[[5],[1, 9],[1, 3, 9, 27],[3, 5, 17, 765]]⟩
  ]⟩,
  ⟨331, (exponentTree [0, 0, 4, 17, 9]), [
    ⟨1126,5,fiveSeed70,[27, 45, 51, 85, 135, 153, 255, 331, 459, 765, 993],[1, 9, 153, 4965, 8937, 28135, 84405, 253215],[[5],[1, 9],[1, 3, 9, 27],[9, 51, 765]]⟩
  ]⟩,
  ⟨337, (exponentTree [0, 0, 4, 17, 9]), [
    ⟨1061,5,fiveSeed70,[27, 45, 51, 85, 135, 153, 255, 337, 459, 765, 1011],[1, 3, 9, 153, 5055, 9099, 28645, 85935, 257805],[[5],[1, 9],[1, 3, 9, 27],[9, 15, 51, 765]]⟩
  ]⟩,
  ⟨347, (exponentTree [0, 0, 4, 17, 9]), [
    ⟨973,5,fiveSeed70,[27, 45, 51, 85, 135, 153, 255, 347, 459, 765, 1041],[1, 17, 153, 5205, 9369, 29495, 88485, 265455],[[5],[1, 9],[1, 3, 9, 27],[15, 85, 765]]⟩
  ]⟩,
  ⟨349, (exponentTree [0, 0, 4, 17, 9]), [
    ⟨957,5,fiveSeed70,[27, 45, 51, 85, 135, 153, 255, 349, 459, 765, 1047],[1, 3, 15, 153, 5235, 9423, 29665, 88995, 266985],[[5],[1, 9],[1, 3, 9, 27],[3, 17, 85, 765]]⟩
  ]⟩,
  ⟨353, (exponentTree [0, 0, 4, 17, 9]), [
    ⟨928,5,fiveSeed70,[27, 45, 51, 85, 135, 153, 255, 353, 459, 765],[1, 3, 17, 153, 5295, 9531, 30005, 90015, 270045],[[5],[1, 9],[1, 3, 9, 27],[3, 27, 85, 765]]⟩
  ]⟩
]

set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
private theorem fiveGroup3_5_17_7_ok :
    fiveGroup3_5_17_7.all (checkFullFiveBucket [3, 5, 17]) = true := by decide +kernel

private def fiveGroup3_5_17_8 : List FullFiveBucket := [
  ⟨359, (exponentTree [0, 0, 4, 17, 9]), [
    ⟨889,5,fiveSeed70,[27, 45, 51, 85, 135, 153, 255, 359, 459, 765],[9, 15, 153, 5385, 9693, 30515, 91545, 274635],[[5],[1, 9],[1, 3, 9, 27],[45, 85, 765]]⟩
  ]⟩,
  ⟨367, (exponentTree [0, 0, 4, 17, 9]), [
    ⟨844,5,fiveSeed70,[27, 45, 51, 85, 135, 153, 255, 367, 459, 765],[1, 27, 153, 5505, 9909, 31195, 93585, 280755],[[5],[1, 9],[1, 3, 9, 27],[15, 135, 765]]⟩
  ]⟩,
  ⟨373, (exponentTree [0, 0, 4, 17, 9]), [
    ⟨813,5,fiveSeed70,[27, 45, 51, 85, 135, 153, 255, 373, 459, 765],[1, 3, 27, 153, 5595, 10071, 31705, 95115, 285345],[[5],[1, 9],[1, 3, 9, 27],[3, 9, 153, 765]]⟩
  ]⟩,
  ⟨379, (exponentTree [0, 0, 4, 17, 9]), [
    ⟨786,5,fiveSeed70,[27, 45, 51, 85, 135, 153, 255, 379, 459, 765],[3, 5, 9, 17, 153, 5685, 10233, 32215, 96645, 289935],[[5],[1, 9],[1, 3, 9, 27],[27, 153, 765]]⟩
  ]⟩,
  ⟨383, (exponentTree [0, 0, 4, 17, 9]), [
    ⟨770,5,fiveSeed70,[27, 45, 51, 85, 135, 153, 255, 383, 459, 765],[9, 27, 153, 5745, 10341, 32555, 97665, 292995],[[5],[1, 9],[1, 3, 9, 27],[1, 9, 27, 153, 765]]⟩
  ]⟩,
  ⟨389, (exponentTree [0, 0, 4, 17, 9]), [
    ⟨746,5,fiveSeed70,[27, 45, 51, 85, 135, 153, 255, 389, 459, 765],[3, 9, 27, 153, 5835, 10503, 33065, 99195, 297585],[[5],[1, 9],[1, 3, 9, 27],[1, 51, 153, 765]]⟩
  ]⟩,
  ⟨397, (exponentTree [0, 0, 4, 17, 9]), [
    ⟨718,5,fiveSeed70,[27, 45, 51, 85, 135, 153, 255, 397, 459, 765],[1, 15, 27, 153, 5955, 10719, 33745, 101235, 303705],[[5],[1, 9],[1, 3, 9, 27],[1, 3, 17, 51, 153, 765]]⟩
  ]⟩,
  ⟨401, (exponentTree [0, 0, 4, 17, 9]), [
    ⟨706,5,fiveSeed70,[27, 45, 51, 85, 135, 153, 255, 401, 459, 765],[45, 153, 6015, 10827, 34085, 102255, 306765],[[5],[1, 9],[1, 3, 9, 27],[1, 3, 27, 51, 153, 765]]⟩
  ]⟩
]

set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
private theorem fiveGroup3_5_17_8_ok :
    fiveGroup3_5_17_8.all (checkFullFiveBucket [3, 5, 17]) = true := by decide +kernel

private def fiveGroup3_5_17_9 : List FullFiveBucket := [
  ⟨409, (exponentTree [0, 0, 4, 17, 9]), [
    ⟨682,5,fiveSeed70,[27, 45, 51, 85, 135, 153, 255, 409, 459, 765],[1, 3, 45, 153, 6135, 11043, 34765, 104295, 312885],[[5],[1, 9],[1, 3, 9, 27],[255, 765]]⟩
  ]⟩,
  ⟨419, (exponentTree [0, 0, 4, 17, 9]), [
    ⟨656,5,fiveSeed70,[27, 45, 51, 85, 135, 153, 255, 419, 459],[3, 51, 153, 6285, 11313, 35615, 106845, 320535],[[5],[1, 9],[1, 3, 9, 27],[3, 5, 17, 255, 765]]⟩
  ]⟩,
  ⟨421, (exponentTree [0, 0, 4, 17, 9]), [
    ⟨651,5,fiveSeed70,[27, 45, 51, 85, 135, 153, 255, 421, 459],[1, 3, 51, 153, 6315, 11367, 35785, 107355, 322065],[[5],[1, 9],[1, 3, 9, 27],[3, 27, 255, 765]]⟩
  ]⟩,
  ⟨431, (exponentTree [0, 0, 4, 17, 9]), [
    ⟨629,5,fiveSeed70,[27, 45, 51, 85, 135, 153, 255, 431, 459],[9, 51, 153, 6465, 11637, 36635, 109905, 329715],[[5],[1, 9],[1, 3, 9, 27],[1, 3, 51, 255, 765]]⟩
  ]⟩,
  ⟨433, (exponentTree [0, 0, 4, 17, 9]), [
    ⟨624,5,fiveSeed70,[27, 45, 51, 85, 135, 153, 255, 433, 459],[1, 9, 51, 153, 6495, 11691, 36805, 110415, 331245],[[5],[1, 9],[1, 3, 9, 27],[9, 51, 255, 765]]⟩
  ]⟩,
  ⟨439, (exponentTree [0, 0, 4, 17, 9]), [
    ⟨612,5,fiveSeed70,[27, 45, 51, 85, 135, 153, 255, 439, 459],[1, 3, 9, 51, 153, 6585, 11853, 37315, 111945, 335835],[[5],[1, 9],[1, 3, 9, 27],[9, 15, 51, 255, 765]]⟩
  ]⟩,
  ⟨443, (exponentTree [0, 0, 4, 17, 9]), [
    ⟨605,5,fiveSeed70,[27, 45, 51, 85, 135, 153, 255, 443, 459],[15, 51, 153, 6645, 11961, 37655, 112965, 338895],[[5],[1, 9],[1, 3, 9, 27],[85, 255, 765]]⟩
  ]⟩,
  ⟨449, (exponentTree [0, 0, 4, 17, 9]), [
    ⟨594,5,fiveSeed70,[27, 45, 51, 85, 135, 153, 255, 449, 459],[1, 17, 51, 153, 6735, 12123, 38165, 114495, 343485],[[5],[1, 9],[1, 3, 9, 27],[15, 85, 255, 765]]⟩
  ]⟩
]

set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
private theorem fiveGroup3_5_17_9_ok :
    fiveGroup3_5_17_9.all (checkFullFiveBucket [3, 5, 17]) = true := by decide +kernel

private def fiveGroup3_5_17_10 : List FullFiveBucket := [
  ⟨457, (exponentTree [0, 0, 4, 17, 9]), [
    ⟨580,5,fiveSeed70,[27, 45, 51, 85, 135, 153, 255, 457, 459],[5, 17, 51, 153, 6855, 12339, 38845, 116535, 349605],[[5],[1, 9],[1, 3, 9, 27],[3, 5, 27, 85, 255, 765]]⟩
  ]⟩,
  ⟨461, (exponentTree [0, 0, 4, 17, 9]), [
    ⟨574,5,fiveSeed70,[27, 45, 51, 85, 135, 153, 255, 459, 461],[9, 15, 51, 153, 6915, 12447, 39185, 117555, 352665],[[5],[1, 9],[1, 3, 9, 27],[45, 85, 255, 765]]⟩
  ]⟩,
  ⟨463, (exponentTree [0, 0, 4, 17, 9]), [
    ⟨571,5,fiveSeed70,[27, 45, 51, 85, 135, 153, 255, 459, 463],[3, 5, 17, 51, 153, 6945, 12501, 39355, 118065, 354195],[[5],[1, 9],[1, 3, 9, 27],[135, 255, 765]]⟩
  ]⟩,
  ⟨467, (exponentTree [0, 0, 4, 17, 9]), [
    ⟨565,5,fiveSeed70,[27, 45, 51, 85, 135, 153, 255, 459, 467],[27, 51, 153, 7005, 12609, 39695, 119085, 357255],[[5],[1, 9],[1, 3, 9, 27],[1, 9, 135, 255, 765]]⟩
  ]⟩,
  ⟨479, (exponentTree [0, 0, 4, 17, 9]), [
    ⟨548,5,fiveSeed70,[27, 45, 51, 85, 135, 153, 255, 459, 479],[1, 5, 27, 51, 153, 7185, 12933, 40715, 122145, 366435],[[5],[1, 9],[1, 3, 9, 27],[5, 17, 153, 255, 765]]⟩
  ]⟩,
  ⟨487, (exponentTree [0, 0, 4, 17, 9]), [
    ⟨538,5,fiveSeed70,[27, 45, 51, 85, 135, 153, 255, 459, 487],[3, 85, 153, 7305, 13149, 41395, 124185, 372555],[[5],[1, 9],[1, 3, 9, 27],[15, 27, 153, 255, 765]]⟩
  ]⟩,
  ⟨491, (exponentTree [0, 0, 4, 17, 9]), [
    ⟨533,5,fiveSeed70,[27, 45, 51, 85, 135, 153, 255, 459, 491],[5, 85, 153, 7365, 13257, 41735, 125205, 375615],[[5],[1, 9],[1, 3, 9, 27],[1, 459, 765]]⟩
  ]⟩,
  ⟨499, (exponentTree [0, 0, 4, 17, 9]), [
    ⟨524,5,fiveSeed70,[27, 45, 51, 85, 135, 153, 255, 459, 499],[9, 85, 153, 7485, 13473, 42415, 127245, 381735],[[5],[1, 9],[1, 3, 9, 27],[1, 3, 17, 459, 765]]⟩
  ]⟩
]

set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
private theorem fiveGroup3_5_17_10_ok :
    fiveGroup3_5_17_10.all (checkFullFiveBucket [3, 5, 17]) = true := by decide +kernel

private def fiveGroup3_5_17_11 : List FullFiveBucket := [
  ⟨503, (exponentTree [0, 0, 4, 17, 9]), [
    ⟨520,5,fiveSeed70,[27, 45, 51, 85, 135, 153, 255, 459, 503],[45, 51, 153, 7545, 13581, 42755, 128265, 384795],[[5],[1, 9],[1, 3, 9, 27],[1, 3, 27, 459, 765]]⟩
  ]⟩,
  ⟨509, (exponentTree [0, 0, 4, 17, 9]), [
    ⟨514,5,fiveSeed70,[27, 45, 51, 85, 135, 153, 255, 459, 509],[5, 9, 85, 153, 7635, 13743, 43265, 129795, 389385],[[5],[1, 9],[1, 3, 9, 27],[1, 45, 459, 765]]⟩
  ]⟩
]

set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
private theorem fiveGroup3_5_17_11_ok :
    fiveGroup3_5_17_11.all (checkFullFiveBucket [3, 5, 17]) = true := by decide +kernel

private def fiveGroup3_5_17 : List FullFiveBucket := fiveGroup3_5_17_0 ++ fiveGroup3_5_17_1 ++ fiveGroup3_5_17_2 ++ fiveGroup3_5_17_3 ++ fiveGroup3_5_17_4 ++ fiveGroup3_5_17_5 ++ fiveGroup3_5_17_6 ++ fiveGroup3_5_17_7 ++ fiveGroup3_5_17_8 ++ fiveGroup3_5_17_9 ++ fiveGroup3_5_17_10 ++ fiveGroup3_5_17_11
private theorem fiveGroup3_5_17_ok : fiveGroup3_5_17.all (checkFullFiveBucket [3, 5, 17]) = true := by
  simp [fiveGroup3_5_17, List.all_append, fiveGroup3_5_17_0_ok, fiveGroup3_5_17_1_ok, fiveGroup3_5_17_2_ok, fiveGroup3_5_17_3_ok, fiveGroup3_5_17_4_ok, fiveGroup3_5_17_5_ok, fiveGroup3_5_17_6_ok, fiveGroup3_5_17_7_ok, fiveGroup3_5_17_8_ok, fiveGroup3_5_17_9_ok, fiveGroup3_5_17_10_ok, fiveGroup3_5_17_11_ok]
set_option maxRecDepth 12000 in
private theorem fiveGroup3_5_17_seg0 : FourthPrimeBlock 18 177 fiveGroup3_5_17 := by
  unfold FourthPrimeBlock
  decide +kernel
set_option maxRecDepth 12000 in
private theorem fiveGroup3_5_17_seg1 : FourthPrimeBlock 178 337 fiveGroup3_5_17 := by
  unfold FourthPrimeBlock
  decide +kernel
set_option maxRecDepth 12000 in
private theorem fiveGroup3_5_17_seg2 : FourthPrimeBlock 338 497 fiveGroup3_5_17 := by
  unfold FourthPrimeBlock
  decide +kernel
set_option maxRecDepth 12000 in
private theorem fiveGroup3_5_17_seg3 : FourthPrimeBlock 498 510 fiveGroup3_5_17 := by
  unfold FourthPrimeBlock
  decide +kernel
private theorem fiveGroup3_5_17_covers : CoversFourthPrimes 17 510 fiveGroup3_5_17 := by
  intro p pLo pPrime
  by_cases here0 : p.val ≤ 177
  · exact fourthBlock_mem fiveGroup3_5_17_seg0 (by omega) here0 pPrime
  by_cases here1 : p.val ≤ 337
  · exact fourthBlock_mem fiveGroup3_5_17_seg1 (by omega) here1 pPrime
  by_cases here2 : p.val ≤ 497
  · exact fourthBlock_mem fiveGroup3_5_17_seg2 (by omega) here2 pPrime
  exact fourthBlock_mem fiveGroup3_5_17_seg3 (by omega) (by omega) pPrime

set_option maxRecDepth 6000 in
private theorem fiveGroup3_5_19_bound :
    checkFourthTree [3, 5, 19] 190 ((exponentTree [0])) = true := by decide +kernel

private def fiveGroup3_5_19_0 : List FullFiveBucket := [
  ⟨23, (exponentTree [0, 4, 6, 2, 11, 17, 9]), [
    ⟨266,5,fiveSeed79,[45, 57, 69, 95, 115, 171, 207],[1, 9, 45, 1035, 2185, 6555],[[],[1, 9],[45],[1, 9, 45]]⟩,
    ⟨146,5,fiveSeed80,[27, 45, 57, 69, 95, 115],[3, 5, 27, 135, 3105, 6555, 19665],[[5],[],[45],[1, 9, 45]]⟩
  ]⟩,
  ⟨29, (exponentTree [0, 4, 6, 2, 11, 17, 9]), [
    ⟨76,5,fiveSeed81,[57, 87],[1, 3, 9, 57, 1305, 2755, 8265],[[],[1, 9],[45],[1, 3, 9, 57]]⟩,
    ⟨62,5,fiveSeed82,[45, 57],[15, 29, 171, 551, 1653, 2755, 3915, 4959, 8265, 14877],[[5],[],[45],[1, 3, 9, 57]]⟩
  ]⟩,
  ⟨31, (exponentTree [0, 4, 6, 8, 2, 13, 2, 19, 2, 25, 11, 17, 9]), [
    ⟨65,5,fiveSeed83,[57, 93],[3, 15, 57, 1395, 2945, 8835],[[],[1, 9],[45],[3, 15, 57]]⟩,
    ⟨54,5,fiveSeed84,[45, 57],[1, 5, 15, 2565, 2945, 4185, 5301, 8835, 15903],[[5],[],[45],[3, 15, 57]]⟩,
    ⟨1099,1,fiveSeed85,[27, 31, 45, 57, 75, 93, 95, 135],[3, 19, 285, 855, 20925, 44175, 132525],[[],[],[],[15]]⟩
  ]⟩,
  ⟨37, (exponentTree [0, 4, 6, 8, 10, 2, 15, 2, 27, 2, 13, 19, 2, 25, 11, 17, 9]), [
    ⟨48,5,fiveSeed86,[57],[5, 9, 19, 57, 1665, 3515, 10545],[[],[1, 9],[45],[5, 9, 19, 57]]⟩,
    ⟨42,5,fiveSeed87,[45],[9, 513, 2565, 3515, 4995, 6327, 10545, 18981],[[5],[],[45],[1, 5, 27, 57]]⟩,
    ⟨284,1,fiveSeed85,[27, 37, 45],[1, 9, 45, 333, 999, 24975, 52725, 158175],[[],[],[9],[3, 15]]⟩,
    ⟨1664,1,fiveSeed85,[27, 37, 45, 57, 75, 95, 111, 125, 135, 171],[1, 9, 45, 555, 6327, 124875, 263625, 790875],[[],[],[],[]]⟩
  ]⟩,
  ⟨41, (exponentTree [0, 4, 0, 6, 8, 10, 2, 15, 2, 27, 13, 19, 12, 2, 13, 2, 33, 2, 19, 25, 11, 17, 9]), [
    ⟨43,5,fiveSeed88,[57],[5, 95, 1845, 3895, 11685],[[],[1, 9],[45],[5, 95]]⟩,
    ⟨160,1,fiveSeed85,[27, 41],[3, 5, 9, 95, 1425, 27675, 58425, 175275],[[],[],[9],[1, 19]]⟩,
    ⟨1025,5,fiveSeed85,[27, 41, 45, 57, 75, 95, 123, 125, 135, 171, 205, 225, 285, 369, 375, 475],[1, 5, 41, 513, 7125, 138375, 292125, 876375],[[],[1, 9],[],[5, 95]]⟩,
    ⟨2515,1,fiveSeed85,[27, 41, 45, 57, 75, 95, 123, 125, 135, 171, 205, 225],[1, 3, 45, 513, 7125, 138375, 2629125, 5550375, 16651125],[[],[],[9],[]]⟩,
    ⟨1411,1,fiveSeed85,[27, 41, 45, 57, 75, 81, 95, 123, 135],[25, 27, 285, 4275, 83025, 175275, 525825],[[],[],[],[1, 19]]⟩
  ]⟩,
  ⟨43, (exponentTree [0, 0, 0, 4, 6, 8, 10, 12, 2, 21, 35, 2, 15, 27, 13, 19, 14, 2, 13, 2, 33, 2, 19, 25, 11, 17, 9]), [
    ⟨135,1,fiveSeed85,[27, 43],[1, 15, 171, 1425, 29025, 61275, 183825],[[],[],[9],[1, 5, 15]]⟩,
    ⟨468,5,fiveSeed85,[27, 43, 45, 57, 75, 95, 125, 129, 135, 171, 215, 225],[5, 27, 675, 7353, 145125, 306375, 919125],[[],[1, 9],[],[1, 9, 95]]⟩,
    ⟨1037,1,fiveSeed85,[27, 43, 45, 57, 75, 95, 125, 129],[9, 25, 675, 7353, 145125, 2757375, 5821125, 17463375],[[],[],[9],[1, 5, 15]]⟩,
    ⟨4457,1,fiveSeed85,[27, 43, 45, 57, 75, 95, 125, 129, 135, 171, 215, 225, 285, 361, 375],[1, 171, 3375, 36765, 725625, 13786875, 29105625, 87316875],[[],[],[9],[]]⟩,
    ⟨19958,5,fiveSeed85,[27, 43, 45, 57, 75, 95, 125, 129, 135, 171, 215, 225, 285, 361, 375, 387, 475, 513, 625, 645, 675, 817, 855, 1075, 1083, 1125, 1161, 1425, 1805, 1875, 1935, 2375, 2451, 2565, 3125, 3225, 3249, 3375, 4085, 4275, 5375],[5, 855, 16875, 183825, 3628125, 68934375, 145528125, 436584375],[[],[1, 9],[],[]]⟩,
    ⟨535,1,fiveSeed85,[27, 43, 45, 57, 75],[1, 3, 45, 513, 4275, 87075, 183825, 551475],[[],[],[],[1, 5, 15]]⟩
  ]⟩,
  ⟨47, (exponentTree [0, 0, 0, 4, 6, 8, 10, 12, 2, 15, 49, 41, 2, 13, 33, 2, 19, 25, 11, 17, 9]), [
    ⟨721,5,fiveSeed85,[27, 45, 47, 57, 75, 95, 135, 141, 171, 225, 235, 285, 423],[3, 47, 285, 1425, 31725, 66975, 200925],[[],[1, 9],[45],[1, 19, 95]]⟩,
    ⟨892,1,fiveSeed85,[27, 45, 47, 57, 75, 81, 95],[3, 19, 95, 705, 4465, 95175, 200925, 602775],[[],[],[9],[1, 3, 19]]⟩,
    ⟨874,1,fiveSeed85,[27, 45, 47, 57, 75, 81, 95],[1, 9, 57, 285, 2115, 13395, 285525, 602775, 1808325],[[],[],[],[1, 3, 19]]⟩,
    ⟨4376,1,fiveSeed85,[27, 45, 47, 57, 75, 81, 95, 135, 141, 171, 225, 235, 243, 285, 405],[1, 3, 19, 141, 893, 6345, 40185, 856575, 1808325, 5424975],[[],[],[],[1, 3, 19]]⟩,
    ⟨4464,1,fiveSeed85,[27, 45, 47, 57, 75, 81, 95, 135, 141, 171, 225, 235, 243, 285, 405],[3, 15, 475, 2679, 19035, 120555, 2569725, 5424975, 16274925],[[1],[],[],[]]⟩
  ]⟩,
  ⟨53, (exponentTree [0, 0, 0, 4, 6, 8, 10, 12, 14, 2, 21, 15, 16, 2, 21, 18, 2, 65, 2, 21, 57, 2, 15, 49, 41, 13, 33, 20, 2, 15, 2, 27, 2, 13, 2, 33, 19, 25, 11, 17, 9]), [
    ⟨260,5,fiveSeed85,[27, 45, 53, 57, 75, 95, 135, 159],[5, 9, 27, 513, 1431, 35775, 75525, 226575],[[],[1, 9],[45],[3, 5, 27, 95]]⟩,
    ⟨279,1,fiveSeed85,[27, 45, 53],[15, 57, 855, 5035, 107325, 226575, 679725],[[],[],[9],[1, 25]]⟩,
    ⟨449,1,fiveSeed85,[27, 45, 53, 57, 75],[1, 45, 171, 2565, 15105, 321975, 679725, 2039175],[[1],[],[],[1, 25]]⟩,
    ⟨1208,1,fiveSeed85,[27, 45, 53, 57, 75, 81, 95, 135],[3, 5, 95, 1539, 16245, 321975, 6117525, 12914775, 38744325],[[],[],[9],[1, 25]]⟩,
    ⟨3722,1,fiveSeed85,[27, 45, 53, 57, 75, 81, 95, 135, 159, 171, 225, 243, 265, 285],[25, 285, 4617, 48735, 965925, 18352575, 38744325, 116232975],[[],[],[9],[]]⟩,
    ⟨17114,1,fiveSeed85,[27, 45, 53, 57, 75, 81, 95, 135, 159, 171, 225, 243, 265, 285, 361, 405, 475, 477, 513, 675, 729, 795, 855, 1007, 1083],[1, 3, 9, 27, 171, 16245, 244701, 2582955, 51194025, 972686475, 2053449225, 6160347675],[[],[],[],[1, 25]]⟩,
    ⟨9127,1,fiveSeed85,[27, 45, 53, 57, 75, 81, 95, 135, 159, 171, 225, 243, 265, 285, 361, 405, 475, 477, 513, 675],[1, 75, 855, 13851, 146205, 2897775, 55057725, 116232975, 348698925],[[],[],[],[]]⟩,
    ⟨125793,1,fiveSeed85,[27, 45, 53, 57, 75, 81, 95, 135, 159, 171, 225, 243, 265, 285, 361, 405, 475, 477, 513, 675, 729, 795, 855, 1007, 1083, 1215, 1325, 1425, 1431, 1539, 1805, 2025, 2187, 2385, 2565, 3021, 3249, 3645, 3975, 4275, 4293, 4617, 5035, 5415],[1, 19, 4617, 478325, 8693325, 165173175, 348698925, 1046096775],[[],[],[],[]]⟩,
    ⟨3596,1,fiveSeed85,[27, 45, 53, 57, 75, 81, 95, 125, 135, 159, 171, 225, 265, 285],[1, 57, 2565, 27189, 536625, 1132875, 3398625],[[],[],[],[]]⟩
  ]⟩
]

set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
private theorem fiveGroup3_5_19_0_ok :
    fiveGroup3_5_19_0.all (checkFullFiveBucket [3, 5, 19]) = true := by decide +kernel

private def fiveGroup3_5_19_1 : List FullFiveBucket := [
  ⟨59, (exponentTree [0, 0, 0, 4, 6, 8, 2, 13, 2, 33, 19, 25, 11, 17, 9]), [
    ⟨172,5,fiveSeed85,[27, 45, 57, 59, 75, 95, 135],[27, 59, 531, 1593, 39825, 84075, 252225],[[],[1, 9],[45],[1, 9, 135]]⟩,
    ⟨710,1,fiveSeed85,[27, 45, 57, 59, 75, 81],[3, 9, 135, 885, 5605, 119475, 252225, 756675],[[1],[],[9],[1, 3, 25]]⟩,
    ⟨3643,5,fiveSeed85,[27, 45, 57, 59, 75, 81, 95, 125, 135, 171, 177, 225, 285, 295, 375, 405, 475, 513, 531, 675, 855, 885, 1121, 1125, 1425],[1, 3, 9, 25, 225, 2655, 30267, 597375, 1261125, 3783375],[[],[1, 9],[],[1, 9, 135]]⟩
  ]⟩,
  ⟨61, (exponentTree [0, 0, 0, 4, 6, 8, 10, 2, 21, 2, 15, 2, 27, 13, 2, 33, 19, 25, 11, 17, 9]), [
    ⟨157,5,fiveSeed85,[27, 45, 57, 61, 75, 95],[5, 9, 75, 549, 1647, 41175, 86925, 260775],[[],[1, 9],[45],[15, 135]]⟩,
    ⟨507,1,fiveSeed85,[27, 45, 57, 61, 75],[3, 5, 9, 135, 915, 5795, 123525, 260775, 782325],[[1],[],[9],[3, 27]]⟩,
    ⟨1191,5,fiveSeed85,[27, 45, 57, 61, 75, 81, 95, 125, 135, 171, 183, 225, 285, 305, 375, 405, 475],[1, 19, 27, 225, 2745, 31293, 617625, 1303875, 3911625],[[],[1, 9],[],[15, 135]]⟩,
    ⟨12258,1,fiveSeed85,[27, 45, 57, 61, 75, 81, 95, 125, 135, 171, 183, 225, 285, 305, 361, 375, 405, 475, 513, 549, 675, 855, 915],[1, 3, 45, 225, 2745, 31293, 617625, 11734875, 24773625, 74320875],[[],[],[],[]]⟩
  ]⟩,
  ⟨67, (exponentTree [0, 0, 0, 4, 6, 8, 10, 12, 14, 2, 21, 15, 2, 35, 27, 13, 16, 18, 2, 15, 2, 35, 27, 20, 22, 2, 15, 24, 2, 15, 57, 49, 2, 27, 41, 2, 13, 33, 19, 25, 11, 17, 9]), [
    ⟨127,5,fiveSeed85,[27, 45, 57, 67, 75, 95],[1, 25, 675, 1809, 45225, 95475, 286425],[[],[1, 9],[45],[3, 27, 135]]⟩,
    ⟨289,1,fiveSeed85,[27, 45, 57],[5, 27, 135, 1005, 6365, 135675, 286425, 859275],[[1],[],[9],[1, 5, 27]]⟩,
    ⟨429,5,fiveSeed85,[27, 45, 57, 67, 75, 81, 95, 125, 135, 171, 201],[5, 9, 285, 3015, 34371, 678375, 1432125, 4296375],[[],[1, 9],[],[3, 27, 135]]⟩,
    ⟨863,1,fiveSeed85,[27, 45, 57, 67, 75, 81, 95],[67, 3249, 34371, 678375, 12889125, 27210375, 81631125],[[],[],[9],[1, 5, 27]]⟩,
    ⟨10002,1,fiveSeed85,[27, 45, 57, 67, 75, 81, 95, 125, 135, 171, 201, 225, 285, 335, 361, 375, 405, 475, 513, 603, 625],[25, 27, 285, 16245, 171855, 3391875, 64445625, 136051875, 408155625],[[],[],[9],[]]⟩,
    ⟨43487,1,fiveSeed85,[27, 45, 57, 67, 75, 81, 95, 125, 135, 171, 201, 225, 285, 335, 361, 375, 405, 475, 513, 603, 625, 675, 855, 1005, 1083, 1125, 1273, 1425, 1539, 1675, 1805, 1809, 1875, 2025],[5, 27, 135, 22445, 1088415, 11514285, 227255625, 4317856875, 9115475625, 27346426875],[[],[],[],[1, 5, 27]]⟩,
    ⟨847,1,fiveSeed85,[27, 45, 57, 67, 75, 81, 95],[1, 3, 45, 855, 9045, 103113, 2035125, 4296375, 12889125],[[],[],[],[1, 5, 27]]⟩,
    ⟨8138,1,fiveSeed85,[27, 45, 57, 67, 75, 81, 95, 125, 135, 171, 201, 225, 243, 285, 335, 375, 405, 475, 513, 603],[1, 3, 243, 4275, 45225, 515565, 10175625, 21481875, 64445625],[[],[],[],[]]⟩,
    ⟨3760,1,fiveSeed85,[27, 45, 57, 67, 75, 81, 95, 125, 135, 171, 201, 225, 243, 285, 335],[1, 3, 9, 135, 2565, 27135, 309339, 6105375, 12889125, 38667375],[[],[],[],[1, 5, 27]]⟩,
    ⟨5439,1,fiveSeed85,[27, 45, 57, 67, 75, 81, 95, 125, 135, 171, 201, 225, 243, 285, 335, 375, 405],[1, 3, 9, 27, 405, 7695, 81405, 928017, 18316125, 38667375, 116002125],[[],[],[],[]]⟩,
    ⟨31824,1,fiveSeed85,[27, 45, 57, 67, 75, 81, 95, 125, 135, 171, 201, 225, 243, 285, 335, 375, 405, 475, 513, 603, 675, 729, 855, 1005, 1125, 1215, 1273, 1425, 1539, 1675],[1, 5, 57, 1273, 23085, 244215, 2784051, 54948375, 116002125, 348006375],[[1],[],[],[]]⟩
  ]⟩,
  ⟨71, (exponentTree [0, 0, 0, 4, 6, 8, 10, 12, 14, 2, 15, 2, 35, 2, 49, 27, 41, 2, 13, 33, 19, 25, 11, 17, 9]), [
    ⟨115,5,fiveSeed85,[27, 45, 57, 71, 75],[95, 2565, 47925, 101175, 303525],[[],[1, 9],[45],[1, 3, 171]]⟩,
    ⟨232,1,fiveSeed85,[27, 45, 57],[1, 9, 57, 225, 7695, 143775, 303525, 910575],[[1],[],[9],[3, 5, 27]]⟩,
    ⟨2437,5,fiveSeed85,[27, 45, 57, 71, 75, 81, 95, 125, 135, 171, 213, 225, 285, 355, 375, 405, 475, 513, 639, 675, 855, 1065],[3, 5, 27, 1425, 38475, 718875, 1517625, 4552875],[[],[1, 9],[45],[1, 3, 171]]⟩,
    ⟨2308,5,fiveSeed85,[27, 45, 57, 71, 75, 81, 95, 125, 135, 171, 213, 225, 243, 285, 355, 375, 405, 475, 513, 639, 675, 855],[15, 95, 4275, 115425, 2156625, 4552875, 13658625],[[],[1, 9],[],[1, 3, 171]]⟩,
    ⟨1511,1,fiveSeed85,[27, 45, 57, 71, 75, 81, 95, 125, 135, 171],[25, 27, 285, 12825, 346275, 6469875, 13658625, 40975875],[[1],[],[],[3, 5, 27]]⟩,
    ⟨27482,1,fiveSeed85,[27, 45, 57, 71, 75, 81, 95, 125, 135, 171, 213, 225, 243, 285, 355, 375, 405, 475, 513, 625, 639, 675, 729, 855, 1065, 1125, 1215, 1349, 1425, 1539],[1, 3, 9, 135, 1539, 64125, 1731375, 32349375, 68293125, 204879375],[[],[],[],[]]⟩
  ]⟩,
  ⟨73, (exponentTree [0, 0, 0, 4, 6, 8, 10, 12, 14, 16, 2, 15, 35, 18, 2, 15, 20, 2, 65, 2, 15, 57, 2, 35, 49, 27, 41, 2, 13, 33, 19, 25, 11, 17, 9]), [
    ⟨110,5,fiveSeed85,[27, 45, 57, 73, 75],[3, 5, 27, 135, 2565, 49275, 104025, 312075],[[],[1, 9],[45],[9, 171]]⟩,
    ⟨212,1,fiveSeed85,[27, 45],[1, 3, 513, 7695, 147825, 312075, 936225],[[1],[],[9],[9, 27]]⟩,
    ⟨1247,5,fiveSeed85,[27, 45, 57, 73, 75, 81, 95, 125, 135, 171, 219, 225, 285, 365, 375, 405, 475],[1, 19, 2565, 38475, 739125, 1560375, 4681125],[[],[1, 9],[45],[9, 171]]⟩,
    ⟨1213,5,fiveSeed85,[27, 45, 57, 73, 75, 81, 95, 125, 135, 171, 219, 225, 243, 285, 365, 375, 405],[3, 5, 57, 7695, 115425, 2217375, 4681125, 14043375],[[],[1, 9],[],[9, 171]]⟩,
    ⟨949,1,fiveSeed85,[27, 45, 57, 73, 75, 81, 95],[1, 3, 27, 171, 23085, 346275, 6652125, 14043375, 42130125],[[1],[],[],[9, 27]]⟩,
    ⟨4361,1,fiveSeed85,[27, 45, 57, 73, 75, 81, 95, 125, 135, 171, 219, 225, 243, 285, 365],[3, 19, 135, 855, 115425, 1731375, 33260625, 70216875, 210650625],[[],[],[],[9, 27]]⟩,
    ⟨10317,5,fiveSeed85,[27, 45, 57, 73, 75, 81, 95, 125, 135, 171, 219, 225, 243, 285, 365, 375, 405, 475, 513, 625, 657, 675, 729, 855, 1095, 1125, 1215, 1387, 1425, 1539, 1825, 1875, 1971, 2025, 2375, 2565],[1, 3, 9, 25, 405, 4617, 577125, 8656875, 166303125, 351084375, 1053253125],[[],[1, 9],[],[]]⟩,
    ⟨8924,1,fiveSeed85,[27, 45, 57, 73, 75, 81, 95, 125, 135, 171, 219, 225, 243, 285, 365, 375, 405, 475, 513, 625],[1, 9, 57, 405, 2565, 346275, 5194125, 99781875, 210650625, 631951875],[[],[],[],[]]⟩,
    ⟨95855,1,fiveSeed85,[27, 45, 57, 73, 75, 81, 95, 125, 135, 171, 219, 225, 243, 285, 365, 375, 405, 475, 513, 625, 657, 675, 729, 855, 1095, 1125, 1215, 1387, 1425, 1539, 1825, 1875, 1971, 2025, 2187, 2375, 2565, 3285, 3375, 3645, 4161, 4275],[3, 27, 1387, 7695, 1038825, 15582375, 299345625, 631951875, 1895855625],[[],[],[],[]]⟩
  ]⟩,
  ⟨79, (exponentTree [0, 0, 0, 4, 6, 8, 10, 12, 2, 27, 14, 2, 21, 2, 15, 2, 49, 2, 27, 41, 13, 33, 19, 25, 11, 17, 9]), [
    ⟨98,5,fiveSeed85,[27, 45, 57, 75, 79],[395, 2565, 53325, 112575, 337725],[[],[1, 9],[45],[5, 19, 171]]⟩,
    ⟨173,1,fiveSeed85,[27, 45],[25, 27, 285, 855, 7695, 159975, 337725, 1013175],[[1],[],[9],[3, 9, 27]]⟩,
    ⟨539,5,fiveSeed85,[27, 45, 57, 75, 79, 81, 95, 125, 135, 171, 225, 237],[1, 3, 19, 45, 285, 3555, 40527, 799875, 1688625, 5065875],[[],[1, 9],[45],[5, 19, 171]]⟩,
    ⟨1975,5,fiveSeed85,[27, 45, 57, 75, 79, 81, 95, 125, 135, 171, 225, 237, 243, 285, 375, 395, 405, 475, 513, 675, 711],[1, 3, 9, 25, 171, 855, 10665, 121581, 2399625, 5065875, 15197625],[[5],[1, 9],[],[5, 19, 171]]⟩,
    ⟨1416,1,fiveSeed85,[27, 45, 57, 75, 79, 81, 95, 125, 135],[1, 3, 9, 27, 171, 855, 10665, 121581, 2399625, 45592875, 96251625, 288754875],[[],[],[9],[3, 9, 27]]⟩,
    ⟨10314,1,fiveSeed85,[27, 45, 57, 75, 79, 81, 95, 125, 135, 171, 225, 237, 243, 285, 361, 375, 395, 405, 475, 513, 675, 711],[1, 25, 95, 513, 2565, 31995, 364743, 7198875, 136778625, 288754875, 866264625],[[],[],[],[]]⟩
  ]⟩,
  ⟨83, (exponentTree [0, 0, 0, 4, 6, 8, 10, 12, 14, 16, 2, 15, 2, 21, 35, 27, 18, 20, 22, 24, 26, 2, 65, 15, 21, 57, 49, 2, 27, 41, 13, 33, 19, 25, 11, 17, 9]), [
    ⟨93,5,fiveSeed85,[27, 45, 57, 75],[5, 27, 513, 2565, 56025, 118275, 354825],[[],[1, 9],[45],[9, 25, 171]]⟩,
    ⟨157,1,fiveSeed85,[27, 45],[27, 1425, 7885, 168075, 354825, 1064475],[[1],[],[9],[5, 9, 27]]⟩,
    ⟨404,5,fiveSeed85,[27, 45, 57, 75, 81, 83, 95, 125, 135, 171, 225],[3, 83, 285, 3735, 42579, 840375, 1774125, 5322375],[[],[1, 9],[45],[9, 25, 171]]⟩,
    ⟨890,5,fiveSeed85,[27, 45, 57, 75, 81, 83, 95, 125, 135, 171, 225, 243, 249, 285, 375],[5, 9, 249, 855, 11205, 127737, 2521125, 5322375, 15967125],[[5],[1, 9],[],[9, 25, 171]]⟩,
    ⟨755,1,fiveSeed85,[27, 45, 57, 75, 81, 83],[1, 3, 9, 57, 4617, 135375, 2521125, 47901375, 101125125, 303375375],[[],[],[9],[5, 9, 27]]⟩,
    ⟨23433,1,fiveSeed85,[27, 45, 57, 75, 81, 83, 95, 125, 135, 171, 225, 243, 249, 285, 361, 375, 405, 415, 475, 513, 625, 675, 747, 855, 1083, 1125, 1215, 1245],[1, 9, 57, 285, 23085, 676875, 12605625, 239506875, 505625625, 1516876875],[[],[],[9],[5, 9, 27]]⟩,
    ⟨73545,5,fiveSeed85,[27, 45, 57, 75, 81, 83, 95, 125, 135, 171, 225, 243, 249, 285, 361, 375, 405, 415, 475, 513, 625, 675, 747, 855, 1083, 1125, 1215, 1245, 1425, 1539, 1577, 1805, 1875, 2025, 2075, 2241, 2375, 2565, 3125, 3249, 3375, 3735, 4275, 4617, 4731, 5415, 5625, 6075, 6225, 6723, 7125, 7695, 7885, 9025, 9375, 9747, 10125, 10375, 11205, 11875, 12825],[3, 9, 171, 1577, 115425, 3384375, 63028125, 1197534375, 2528128125, 7584384375],[[],[1, 9],[],[]]⟩,
    ⟨2448,1,fiveSeed85,[27, 45, 57, 75, 81, 83, 95, 125, 135, 171, 225, 243],[1, 3, 9, 27, 171, 13851, 406125, 7563375, 143704125, 303375375, 910126125],[[],[],[9],[5, 9, 27]]⟩,
    ⟨9648,1,fiveSeed85,[27, 45, 57, 75, 81, 83, 95, 125, 135, 171, 225, 243, 249, 285, 361, 375, 405, 415, 475, 513, 675],[1, 25, 95, 513, 41553, 1218375, 22690125, 431112375, 910126125, 2730378375],[[],[],[9],[5, 9, 27]]⟩,
    ⟨10307,1,fiveSeed85,[27, 45, 57, 75, 81, 83, 95, 125, 135, 171, 225, 243, 249, 285, 361, 375, 405, 415, 475, 513, 675, 729],[1, 9, 27, 95, 2565, 33615, 3745375, 68070375, 1293337125, 2730378375, 8191135125],[[1],[],[],[5, 9, 27]]⟩,
    ⟨10374,1,fiveSeed85,[27, 45, 57, 75, 81, 83, 95, 125, 135, 171, 225, 243, 249, 285, 361, 375, 405, 415, 475, 513, 675, 729],[3, 5, 9, 125, 2375, 48735, 638685, 71162125, 1293337125, 24573405375, 51877189125, 155631567375],[[1],[],[9],[]]⟩,
    ⟨493278,1,fiveSeed85,[27, 45, 57, 75, 81, 83, 95, 125, 135, 171, 225, 243, 249, 285, 361, 375, 405, 415, 475, 513, 675, 729, 747, 855, 1083, 1125, 1215, 1245, 1425, 1539, 1577, 1805, 2025, 2075, 2187, 2241, 2375, 2565, 3249, 3375, 3645, 3735, 4275, 4617, 4731, 5415, 6075, 6225, 6561, 6723, 6859, 6889, 7125, 7695, 7885, 9025, 9747, 10125, 10375, 10935, 11205, 12825, 13851, 14193, 16245, 18225],[5, 57, 1125, 207765, 4045005, 53010855, 5906456375, 107346981375, 2039592646125, 4305806697375, 12917420092125],[[],[],[9],[5, 9, 27]]⟩
  ]⟩,
  ⟨89, (exponentTree [0, 0, 0, 0, 4, 6, 8, 10, 12, 14, 16, 2, 15, 21, 2, 35, 2, 49, 27, 41, 13, 33, 19, 25, 11, 17, 9]), [
    ⟨139,1,fiveSeed85,[27, 45],[3, 15, 1539, 8455, 180225, 380475, 1141425],[[1],[],[9],[3, 5, 9, 27]]⟩,
    ⟨303,5,fiveSeed85,[27, 45, 57, 75, 81, 89, 95, 125, 135],[3, 125, 4275, 45657, 901125, 1902375, 5707125],[[],[1, 9],[45],[1, 3, 45, 171]]⟩,
    ⟨514,5,fiveSeed85,[27, 45, 57, 75, 81, 89, 95, 125, 135, 171, 225, 243],[5, 9, 375, 12825, 136971, 2703375, 5707125, 17121375],[[5],[1, 9],[],[1, 3, 45, 171]]⟩,
    ⟨1837,5,fiveSeed85,[27, 45, 57, 75, 81, 89, 95, 125, 135, 171, 225, 243, 267, 285, 361, 375, 405, 445, 475, 513, 675],[3, 89, 513, 3375, 146205, 2703375, 51364125, 108435375, 325306125],[[],[1, 9],[45],[1, 3, 45, 171]]⟩,
    ⟨1294,1,fiveSeed85,[27, 45, 57, 75, 81, 89, 95, 125, 135],[1, 5, 15, 801, 11125, 438615, 8110125, 154092375, 325306125, 975918375],[[1],[],[9],[3, 5, 9, 27]]⟩,
    ⟨10532,1,fiveSeed85,[27, 45, 57, 75, 81, 89, 95, 125, 135, 171, 225, 243, 267, 285, 361, 375, 405, 445, 475, 513, 625, 675],[3, 9, 95, 4005, 55625, 2193075, 40550625, 770461875, 1626530625, 4879591875],[[],[],[],[3, 5, 9, 27]]⟩,
    ⟨13262,1,fiveSeed85,[27, 45, 57, 75, 81, 89, 95, 125, 135, 171, 225, 243, 267, 285, 361, 375, 405, 445, 475, 513, 625, 675, 729, 801],[3, 5, 9, 2025, 76095, 1056875, 41668425, 770461875, 14638775625, 30904081875, 92712245625],[[],[],[9],[]]⟩
  ]⟩
]

set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
private theorem fiveGroup3_5_19_1_ok :
    fiveGroup3_5_19_1.all (checkFullFiveBucket [3, 5, 19]) = true := by decide +kernel

private def fiveGroup3_5_19_2 : List FullFiveBucket := [
  ⟨97, (exponentTree [0, 4, 9]), [
    ⟨9215,5,fiveSeed89,[97, 171, 285, 291, 485, 855, 873, 1455, 1843, 4365, 5529, 9215],[1, 5, 9, 15, 57, 171, 485, 855, 873, 1455, 1843, 4365, 5529, 9215, 16587],[[5],[1, 9],[45],[3, 9, 57, 171]]⟩
  ]⟩,
  ⟨101, (exponentTree [0, 4, 9]), [
    ⟨1919,5,fiveSeed90,[101, 171, 285, 303, 505, 855, 909, 1515],[1, 303, 505, 855, 909, 1515, 1919, 4545, 5757, 9595, 17271],[[5],[1, 9],[45],[3, 19, 57, 171]]⟩
  ]⟩,
  ⟨103, (exponentTree [0, 4, 9]), [
    ⟨1398,5,fiveSeed91,[103, 171, 285, 309, 515, 855, 927, 1545],[3, 15, 309, 515, 855, 927, 1545, 1957, 4635, 5871, 9785, 17613],[[5],[1, 9],[45],[3, 5, 19, 57, 171]]⟩
  ]⟩,
  ⟨107, (exponentTree [0, 4, 9]), [
    ⟨925,5,fiveSeed92,[107, 171, 285, 321, 535, 855],[1, 3, 5, 9, 15, 19, 321, 535, 855, 963, 1605, 2033, 4815, 6099, 10165, 18297],[[5],[1, 9],[45],[3, 15, 19, 57, 171]]⟩
  ]⟩,
  ⟨109, (exponentTree [0, 4, 9]), [
    ⟨797,5,fiveSeed93,[109, 171, 285, 327, 545, 855],[3, 9, 57, 327, 545, 855, 981, 1635, 2071, 4905, 6213, 10355, 18639],[[5],[1, 9],[45],[1, 3, 95, 171]]⟩
  ]⟩,
  ⟨113, (exponentTree [0, 4, 9]), [
    ⟨632,5,fiveSeed94,[113, 171, 285, 339, 565],[3, 5, 95, 339, 565, 855, 1017, 1695, 2147, 5085, 6441, 10735, 19323],[[5],[1, 9],[45],[5, 9, 95, 171]]⟩
  ]⟩,
  ⟨127, (exponentTree [0, 4, 9]), [
    ⟨390,5,fiveSeed95,[127, 171, 285, 381],[1, 5, 9, 15, 285, 5715, 12065, 36195],[[5],[1, 9],[45],[1, 5, 9, 15, 285]]⟩
  ]⟩,
  ⟨131, (exponentTree [0, 4, 9]), [
    ⟨356,5,fiveSeed96,[131, 171, 285, 393],[1, 5, 15, 19, 285, 5895, 12445, 37335],[[5],[1, 9],[45],[1, 5, 15, 19, 285]]⟩
  ]⟩
]

set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
private theorem fiveGroup3_5_19_2_ok :
    fiveGroup3_5_19_2.all (checkFullFiveBucket [3, 5, 19]) = true := by decide +kernel

private def fiveGroup3_5_19_3 : List FullFiveBucket := [
  ⟨137, (exponentTree [0, 4, 9]), [
    ⟨318,5,fiveSeed97,[285, 411],[1, 9, 45, 285, 6165, 13015, 39045],[[5],[1, 9],[45],[1, 9, 45, 285]]⟩
  ]⟩,
  ⟨139, (exponentTree [0, 4, 9]), [
    ⟨308,5,fiveSeed98,[171, 285, 417],[3, 57, 285, 6255, 13205, 39615],[[5],[1, 9],[45],[3, 57, 285]]⟩
  ]⟩,
  ⟨149, (exponentTree [0, 4, 9]), [
    ⟨268,5,fiveSeed99,[171, 285],[9, 19, 57, 285, 6705, 14155, 42465],[[5],[1, 9],[45],[9, 19, 57, 285]]⟩
  ]⟩,
  ⟨151, (exponentTree [0, 4, 9]), [
    ⟨261,5,fiveSeed100,[171, 285],[5, 9, 19, 57, 285, 6795, 14345, 43035],[[5],[1, 9],[45],[5, 9, 19, 57, 285]]⟩
  ]⟩,
  ⟨157, (exponentTree [0, 4, 9]), [
    ⟨245,5,fiveSeed101,[171, 285],[1, 9, 95, 285, 7065, 14915, 44745],[[5],[1, 9],[45],[1, 9, 95, 285]]⟩
  ]⟩,
  ⟨163, (exponentTree [0, 4, 9]), [
    ⟨232,5,fiveSeed102,[171, 285],[1, 5, 19, 95, 285, 7335, 15485, 46455],[[5],[1, 9],[45],[1, 5, 19, 95, 285]]⟩
  ]⟩,
  ⟨167, (exponentTree [0, 4, 9]), [
    ⟨224,5,fiveSeed103,[285],[1, 15, 19, 95, 285, 7515, 15865, 47595],[[5],[1, 9],[45],[1, 15, 19, 95, 285]]⟩
  ]⟩,
  ⟨173, (exponentTree [0, 4, 9]), [
    ⟨214,5,fiveSeed104,[173, 285],[5, 45, 95, 285, 7785, 16435, 49305],[[5],[1, 9],[45],[5, 45, 95, 285]]⟩
  ]⟩
]

set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
private theorem fiveGroup3_5_19_3_ok :
    fiveGroup3_5_19_3.all (checkFullFiveBucket [3, 5, 19]) = true := by decide +kernel

private def fiveGroup3_5_19_4 : List FullFiveBucket := [
  ⟨179, (exponentTree [0, 4, 9]), [
    ⟨205,5,fiveSeed105,[179, 285],[3, 5, 57, 95, 285, 8055, 17005, 51015],[[5],[1, 9],[45],[3, 5, 57, 95, 285]]⟩
  ]⟩,
  ⟨181, (exponentTree [0, 4, 9]), [
    ⟨203,5,fiveSeed106,[181, 285],[1, 3, 9, 57, 95, 285, 8145, 17195, 51585],[[5],[1, 9],[45],[1, 3, 9, 57, 95, 285]]⟩
  ]⟩
]

set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
private theorem fiveGroup3_5_19_4_ok :
    fiveGroup3_5_19_4.all (checkFullFiveBucket [3, 5, 19]) = true := by decide +kernel

private def fiveGroup3_5_19 : List FullFiveBucket := fiveGroup3_5_19_0 ++ fiveGroup3_5_19_1 ++ fiveGroup3_5_19_2 ++ fiveGroup3_5_19_3 ++ fiveGroup3_5_19_4
private theorem fiveGroup3_5_19_ok : fiveGroup3_5_19.all (checkFullFiveBucket [3, 5, 19]) = true := by
  simp [fiveGroup3_5_19, List.all_append, fiveGroup3_5_19_0_ok, fiveGroup3_5_19_1_ok, fiveGroup3_5_19_2_ok, fiveGroup3_5_19_3_ok, fiveGroup3_5_19_4_ok]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
private theorem fiveGroup3_5_19_covers : CoversFourthPrimes 19 190 fiveGroup3_5_19 := by
  unfold CoversFourthPrimes
  decide +kernel

set_option maxRecDepth 6000 in
private theorem fiveGroup3_5_23_bound :
    checkFourthTree [3, 5, 23] 99 ((exponentTree [0])) = true := by decide +kernel

private def fiveGroup3_5_23_0 : List FullFiveBucket := [
  ⟨29, (exponentTree [0, 4, 6, 8, 10, 12, 2, 15, 13, 14, 2, 15, 2, 13, 27, 19, 16, 2, 15, 2, 13, 2, 33, 2, 19, 25, 11, 17, 9]), [
    ⟨44,5,fiveSeed107,[69],[15, 345, 1305, 3335, 10005],[[],[1, 9],[1, 9, 45],[1, 69]]⟩,
    ⟨39,5,fiveSeed108,[45],[27, 621, 3105, 3335, 3915, 6003, 10005, 18009],[[5],[],[1, 9, 45],[1, 69]]⟩,
    ⟨183,3,fiveSeed109,[27, 29, 45, 69, 75],[261, 5175, 19575, 50025, 150075],[[],[],[1, 3, 29],[15, 27]]⟩,
    ⟨1097,3,fiveSeed109,[27, 29, 45, 69, 75, 87, 115, 125, 135, 145, 207, 225, 261, 345],[1, 5, 1305, 25875, 97875, 250125, 750375],[[],[],[],[15, 27]]⟩,
    ⟨4784,3,fiveSeed109,[27, 29, 45, 69, 75, 87, 115, 125, 135, 145, 207, 225, 261, 345, 375, 435, 529, 575, 621, 667, 675, 725, 783],[1, 25, 145, 30015, 595125, 2251125, 5752875, 17258625],[[],[],[1, 3, 29],[]]⟩,
    ⟨2000,5,fiveSeed109,[27, 29, 45, 69, 75, 87, 115, 125, 135, 145, 207, 225, 261, 345, 375, 435, 575, 621, 625, 667],[1, 5, 29, 6525, 129375, 489375, 1250625, 3751875],[[],[1, 9],[],[]]⟩,
    ⟨4287,3,fiveSeed109,[27, 29, 45, 69, 75, 81, 87, 115, 135, 145, 207, 225, 261, 345, 405, 435, 575, 621, 667, 675, 725, 783],[3, 783, 15525, 58725, 150075, 450225],[[],[],[],[]]⟩
  ]⟩,
  ⟨31, (exponentTree [0, 4, 6, 8, 10, 12, 14, 16, 2, 35, 15, 13, 27, 19, 18, 20, 2, 15, 13, 2, 33, 2, 19, 25, 11, 17, 9]), [
    ⟨40,5,fiveSeed110,[69],[9, 31, 345, 1395, 3565, 10695],[[],[1, 9],[1, 9, 45],[1, 5, 69]]⟩,
    ⟨36,5,fiveSeed111,[45],[1, 69, 837, 3105, 3565, 4185, 6417, 10695, 19251],[[5],[],[1, 9, 45],[1, 5, 69]]⟩,
    ⟨129,3,fiveSeed109,[27, 31, 45, 69],[15, 621, 5175, 20925, 53475, 160425],[[],[],[1, 5, 27],[45]]⟩,
    ⟨757,3,fiveSeed109,[27, 31, 45, 69, 75, 93, 115, 125, 135, 155, 207, 225],[1, 5, 75, 3105, 25875, 104625, 267375, 802125],[[],[],[1, 5, 27],[45]]⟩,
    ⟨620,5,fiveSeed109,[27, 31, 45, 69, 75, 93, 115, 125, 135, 155, 207, 225, 279],[1, 3, 31, 375, 15525, 129375, 523125, 1336875, 4010625],[[],[1, 9],[],[75]]⟩,
    ⟨1315,5,fiveSeed109,[27, 31, 45, 69, 75, 93, 115, 125, 135, 155, 207, 225, 279, 345, 375, 465, 529],[23, 837, 8625, 357075, 2975625, 12031875, 30748125, 92244375],[[],[1, 9],[1, 9, 45],[]]⟩,
    ⟨25312,3,fiveSeed109,[27, 31, 45, 69, 75, 93, 115, 125, 135, 155, 207, 225, 279, 345, 375, 465, 529, 575, 621, 625, 675, 713, 775, 837, 961, 1035, 1125, 1395, 1587, 1725, 1875, 2139, 2325, 2645, 2875, 2883, 3105, 3375, 3565],[5, 9, 775, 25947, 267375, 11069325, 92244375, 372988125, 953191875, 2859575625],[[],[],[1, 5, 27],[45]]⟩,
    ⟨744,3,fiveSeed109,[27, 31, 45, 69, 75, 81, 93, 115, 135, 155, 207, 225],[3, 45, 1863, 15525, 62775, 160425, 481275],[[],[],[],[45]]⟩,
    ⟨2024,3,fiveSeed109,[27, 31, 45, 69, 75, 81, 93, 115, 135, 155, 207, 225, 279, 345, 405, 465, 529],[9, 93, 1035, 42849, 357075, 1443825, 3689775, 11069325],[[],[],[1, 5, 27],[]]⟩
  ]⟩,
  ⟨37, (exponentTree [0, 0, 0, 4, 6, 8, 2, 13, 2, 27, 2, 33, 19, 25, 11, 17, 9]), [
    ⟨196,5,fiveSeed109,[27, 37, 45, 69, 75, 111, 115],[3, 5, 27, 1725, 5175, 24975, 63825, 191475],[[],[1, 9],[1, 9, 45],[15, 75]]⟩,
    ⟨1389,5,fiveSeed109,[27, 37, 45, 69, 75, 81, 111, 115, 135, 185, 207, 225, 333, 345, 405, 555, 575],[1, 3, 25, 81, 5175, 15525, 74925, 191475, 574425],[[5],[],[1, 9, 45],[9, 81]]⟩,
    ⟨3279,3,fiveSeed109,[27, 37, 45, 69, 75, 81, 111, 115, 125, 135, 185, 207, 225, 333, 345, 375, 405, 555, 575, 621, 675],[1, 5, 555, 25875, 77625, 374625, 957375, 2872125],[[],[],[],[9, 45]]⟩
  ]⟩,
  ⟨41, (exponentTree [0, 0, 0, 4, 6, 8, 10, 12, 2, 15, 13, 27, 14, 2, 13, 2, 27, 2, 41, 33, 19, 25, 11, 17, 9]), [
    ⟨128,5,fiveSeed109,[27, 41, 45, 69, 75, 115],[5, 75, 225, 1845, 5535, 27675, 70725, 212175],[[],[1, 9],[1, 9, 45],[25, 75]]⟩,
    ⟨292,5,fiveSeed109,[27, 41, 45, 69, 75, 81, 115, 123, 135],[5, 15, 225, 675, 5535, 16605, 83025, 212175, 636525],[[5],[],[1, 9, 45],[1, 3, 15, 81]]⟩,
    ⟨894,3,fiveSeed109,[27, 41, 45, 69, 75, 81, 115, 123, 125, 135, 205, 207, 225],[3, 27, 81, 1125, 3375, 27675, 83025, 415125, 1060875, 3182625],[[],[],[1, 5, 27],[15, 45]]⟩,
    ⟨709,5,fiveSeed109,[27, 41, 45, 69, 75, 81, 115, 123, 125, 135, 205, 207, 225, 345],[5, 15, 135, 405, 5625, 16875, 138375, 415125, 2075625, 5304375, 15913125],[[],[1, 9],[],[1, 3, 15, 81]]⟩,
    ⟨8855,5,fiveSeed109,[27, 41, 45, 69, 75, 81, 115, 123, 125, 135, 205, 207, 225, 345, 369, 375, 405, 529, 575, 615, 621, 625, 675, 943, 1025, 1035, 1107, 1125, 1587, 1725, 1845, 1863, 1875, 2025],[115, 1125, 5625, 108445, 415125, 3182625, 9547875, 47739375, 122000625, 366001875],[[],[1, 9],[1, 9, 45],[]]⟩,
    ⟨3842,3,fiveSeed109,[27, 41, 45, 69, 75, 81, 115, 123, 125, 135, 205, 207, 225, 243, 345, 369, 375, 405, 575, 615, 621, 675, 943],[3, 9, 81, 243, 3375, 10125, 83025, 249075, 1245375, 3182625, 9547875],[[],[],[],[15, 45]]⟩
  ]⟩,
  ⟨43, (exponentTree [0, 0, 0, 4, 6, 8, 10, 12, 2, 15, 13, 14, 16, 2, 35, 15, 2, 13, 27, 18, 2, 13, 2, 27, 41, 33, 19, 25, 11, 17, 9]), [
    ⟨111,5,fiveSeed109,[27, 43, 45, 69, 75],[5, 15, 75, 225, 1935, 5805, 29025, 74175, 222525],[[],[1, 9],[1, 9, 45],[3, 27, 75]]⟩,
    ⟨218,5,fiveSeed109,[27, 43, 45, 69, 75, 81, 115, 129],[5, 15, 45, 225, 675, 5805, 17415, 87075, 222525, 667575],[[5],[],[1, 9, 45],[1, 23, 81]]⟩,
    ⟨1471,5,fiveSeed109,[27, 43, 45, 69, 75, 81, 115, 125, 129, 135, 207, 215, 225, 345, 375, 387, 405, 575, 621],[1, 3, 9, 43, 135, 1161, 3483, 29025, 87075, 435375, 1112625, 3337875],[[],[1, 9],[1, 9, 45],[1, 23, 81]]⟩,
    ⟨703,3,fiveSeed109,[27, 43, 45, 69, 75, 81, 115, 125, 129, 135, 207],[1, 3, 575, 3483, 10449, 87075, 261225, 1306125, 3337875, 10013625],[[],[],[],[3, 15, 45]]⟩,
    ⟨14044,3,fiveSeed109,[27, 43, 45, 69, 75, 81, 115, 125, 129, 135, 207, 215, 225, 243, 345, 375, 387, 405, 529, 575, 621, 645, 675, 989, 1035, 1075, 1125, 1161, 1215, 1587, 1725, 1863, 1935, 2025],[1, 5, 15, 1125, 71415, 261225, 2002725, 6008175, 30040875, 76771125, 230313375],[[],[],[1, 5, 27],[]]⟩,
    ⟨2762,5,fiveSeed109,[27, 43, 45, 69, 75, 81, 115, 125, 129, 135, 207, 215, 225, 243, 345, 375, 387, 405, 575, 621, 625, 645, 675, 989],[25, 2875, 17415, 52245, 435375, 1306125, 6530625, 16689375, 50068125],[[],[1, 9],[],[]]⟩,
    ⟨7085,3,fiveSeed109,[27, 43, 45, 69, 75, 81, 115, 125, 129, 135, 207, 215, 225, 243, 345, 375, 387, 405, 575, 621, 625, 645, 675, 989, 1035, 1075, 1125],[5, 15, 1161, 123625, 748845, 2246535, 18721125, 56163375, 280816875, 717643125, 2152929375],[[],[],[],[3, 15, 45]]⟩,
    ⟨20124,5,fiveSeed109,[27, 43, 45, 69, 75, 81, 115, 125, 129, 135, 207, 215, 225, 243, 345, 375, 387, 405, 575, 621, 645, 675, 729, 989, 1035, 1075, 1125, 1161, 1215, 1725, 1863, 1935, 2025, 2875, 2967, 3105, 3225, 3375, 3483, 3645, 4945, 5175],[5, 9, 1725, 10449, 31347, 261225, 783675, 3918375, 10013625, 30040875],[[5],[],[],[1, 23, 81]]⟩
  ]⟩,
  ⟨47, (exponentTree [0, 0, 0, 4, 6, 8, 10, 12, 14, 16, 18, 20, 2, 43, 21, 35, 15, 13, 27, 22, 24, 2, 13, 27, 41, 33, 19, 25, 11, 17, 9]), [
    ⟨91,5,fiveSeed109,[27, 45, 47, 69],[5, 345, 2115, 6345, 31725, 81075, 243225],[[],[1, 9],[3, 5, 47],[115]]⟩,
    ⟨151,5,fiveSeed109,[27, 45, 47, 69, 75, 81],[5, 15, 1035, 6345, 19035, 95175, 243225, 729675],[[5],[],[3, 5, 47],[115]]⟩,
    ⟨370,5,fiveSeed109,[27, 45, 47, 69, 75, 81, 115, 125, 135, 141, 207],[1, 3, 25, 81, 5175, 31725, 95175, 475875, 1216125, 3648375],[[],[1, 9],[3, 5, 47],[115]]⟩,
    ⟨643,3,fiveSeed109,[27, 45, 47, 69, 75, 81, 115, 125, 135, 141, 207],[3, 9, 81, 243, 15525, 95175, 285525, 1427625, 3648375, 10945125],[[],[],[1, 5, 27],[69]]⟩,
    ⟨542,5,fiveSeed109,[27, 45, 47, 69, 75, 81, 115, 125, 135, 141, 207, 225, 235],[5, 9, 27, 375, 1269, 77625, 475875, 1427625, 7138125, 18241875, 54725625],[[],[1, 9],[],[115]]⟩,
    ⟨2463,5,fiveSeed109,[27, 45, 47, 69, 75, 81, 115, 125, 135, 141, 207, 225, 235, 243, 345, 375, 405, 423, 529, 575, 621, 625, 675],[3, 5, 27, 705, 6345, 31725, 1785375, 10945125, 32835375, 164176875, 419563125, 1258689375],[[],[1, 9],[3, 5, 47],[]]⟩,
    ⟨3659,3,fiveSeed109,[27, 45, 47, 69, 75, 81, 115, 125, 135, 141, 207, 225, 235, 243, 345, 375, 405, 423, 529, 575, 621, 625],[1, 3, 47, 5625, 33135, 1785375, 83912625, 514420875, 1543262625, 7716313125, 19719466875, 59158400625],[[],[],[1, 5, 27],[69]]⟩,
    ⟨28225,5,fiveSeed109,[27, 45, 47, 69, 75, 81, 115, 125, 135, 141, 207, 225, 235, 243, 345, 375, 405, 423, 529, 575, 621, 625, 675, 705, 1035, 1081, 1125, 1175, 1215, 1269, 1587, 1725, 1863, 1875, 2025, 2115, 2209, 2645, 2875, 3105, 3125, 3243, 3375, 3525, 3807, 4761, 5175, 5405, 5589],[1, 3, 47, 705, 14375, 178929, 8926875, 419563125, 2572104375, 7716313125, 38581565625, 98597334375, 295792003125],[[],[1, 9],[],[115]]⟩,
    ⟨58007,3,fiveSeed109,[27, 45, 47, 69, 75, 81, 115, 125, 135, 141, 207, 225, 235, 243, 345, 375, 405, 423, 529, 575, 621, 625, 675, 705, 1035, 1081, 1125, 1175, 1215, 1269, 1587, 1725, 1863, 1875, 2025, 2115, 2209, 2645, 2875, 3105, 3125, 3243, 3375, 3525, 3807, 4761, 5175, 5405, 5589, 5625, 5875, 6075],[1, 3, 9, 75, 423, 16875, 304175, 4141875, 205318125, 9649951875, 59158400625, 177475201875, 887376009375, 2267738690625, 6803216071875],[[],[],[1, 5, 27],[69]]⟩,
    ⟨5499,5,fiveSeed109,[27, 45, 47, 69, 75, 81, 115, 125, 135, 141, 207, 225, 235, 243, 345, 375, 405, 423, 575, 621, 675, 705, 729, 1035, 1081, 1125, 1175, 1215, 1269, 1725],[1, 3, 9, 25, 243, 729, 46575, 285525, 856575, 4282875, 10945125, 32835375],[[5],[],[3, 5, 47],[115]]⟩,
    ⟨2115,5,fiveSeed109,[27, 45, 47, 69, 75, 81, 115, 125, 135, 141, 207, 225, 235, 243, 345, 375, 405, 423, 575, 621, 625, 675],[1, 3, 9, 25, 1215, 3807, 232875, 1427625, 4282875, 21414375, 54725625, 164176875],[[5],[1, 9],[],[115]]⟩
  ]⟩,
  ⟨53, (exponentTree [0, 4, 9]), [
    ⟨963,5,fiveSeed112,[69, 115, 159, 207, 265, 345, 477, 795],[1, 23, 159, 477, 2385, 6095, 18285],[[5],[1, 9],[1, 9, 45],[15, 115]]⟩
  ]⟩,
  ⟨59, (exponentTree [0, 4, 9]), [
    ⟨334,5,fiveSeed113,[69, 115, 177, 207, 295],[1, 3, 9, 23, 115, 207, 295, 345, 531, 885, 1035, 1357, 2655, 4071, 6785, 12213],[[5],[1, 9],[1, 9, 45],[1, 5, 9, 15, 115]]⟩
  ]⟩
]

set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
private theorem fiveGroup3_5_23_0_ok :
    fiveGroup3_5_23_0.all (checkFullFiveBucket [3, 5, 23]) = true := by decide +kernel

private def fiveGroup3_5_23_1 : List FullFiveBucket := [
  ⟨61, (exponentTree [0, 4, 9]), [
    ⟨281,5,fiveSeed114,[69, 115, 183, 207, 305],[1, 3, 23, 183, 207, 305, 345, 549, 915, 1035, 1403, 2745, 4209, 7015, 12627],[[5],[1, 9],[1, 9, 45],[3, 9, 23, 115]]⟩
  ]⟩,
  ⟨67, (exponentTree [0, 4, 9]), [
    ⟨198,5,fiveSeed115,[69, 115, 201, 207],[1, 3, 67, 115, 201, 207, 335, 345, 603, 1005, 1035, 1541, 3015, 4623, 7705, 13869],[[5],[1, 9],[1, 9, 45],[5, 45, 115]]⟩
  ]⟩,
  ⟨71, (exponentTree [0, 4, 9]), [
    ⟨169,5,fiveSeed116,[207],[5, 9, 23, 69, 71, 115, 207, 213, 345, 355, 639, 1035, 1065, 1633, 3195, 4899, 8165, 14697],[[5],[1, 9],[1, 9, 45],[15, 45, 115]]⟩
  ]⟩,
  ⟨73, (exponentTree [0, 4, 9]), [
    ⟨159,5,fiveSeed117,[207],[5, 15, 23, 45, 69, 73, 115, 207, 219, 345, 365, 657, 1035, 1095, 1679, 3285, 5037, 8395, 15111],[[5],[1, 9],[1, 9, 45],[5, 15, 45, 115]]⟩
  ]⟩,
  ⟨79, (exponentTree [0, 4, 9]), [
    ⟨136,5,fiveSeed118,[],[5, 9, 23, 237, 711, 3555, 9085, 27255],[[5],[1, 9],[1, 9, 45],[3, 9, 23, 45, 115]]⟩
  ]⟩,
  ⟨83, (exponentTree [0, 4, 9]), [
    ⟨126,5,fiveSeed119,[115, 207],[1035, 3735, 9545, 28635],[[5],[1, 9],[1, 9, 45],[1, 5, 15, 69, 115]]⟩
  ]⟩,
  ⟨89, (exponentTree [0, 4, 9]), [
    ⟨114,5,fiveSeed120,[115],[1, 5, 69, 1035, 4005, 10235, 30705],[[5],[1, 9],[1, 9, 45],[1, 3, 9, 207]]⟩
  ]⟩,
  ⟨97, (exponentTree [0, 4, 9]), [
    ⟨103,5,fiveSeed121,[115],[15, 45, 115, 1035, 4365, 11155, 33465],[[5],[1, 9],[1, 9, 45],[1, 9, 23, 207]]⟩
  ]⟩
]

set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
private theorem fiveGroup3_5_23_1_ok :
    fiveGroup3_5_23_1.all (checkFullFiveBucket [3, 5, 23]) = true := by decide +kernel

private def fiveGroup3_5_23 : List FullFiveBucket := fiveGroup3_5_23_0 ++ fiveGroup3_5_23_1
private theorem fiveGroup3_5_23_ok : fiveGroup3_5_23.all (checkFullFiveBucket [3, 5, 23]) = true := by
  simp [fiveGroup3_5_23, List.all_append, fiveGroup3_5_23_0_ok, fiveGroup3_5_23_1_ok]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
private theorem fiveGroup3_5_23_covers : CoversFourthPrimes 23 99 fiveGroup3_5_23 := by
  unfold CoversFourthPrimes
  decide +kernel

set_option maxRecDepth 6000 in
private theorem fiveGroup3_5_29_bound :
    checkFourthTree [3, 5, 29] 67 ((exponentTree [0])) = true := by decide +kernel

private def fiveGroup3_5_29_0 : List FullFiveBucket := [
  ⟨31, (exponentTree [0, 0, 0, 4, 6, 8, 10, 12, 2, 15, 13, 14, 2, 15, 2, 13, 27, 16, 2, 15, 2, 13, 2, 27, 41, 33, 19, 25, 11, 17, 9]), [
    ⟨110,5,fiveSeed122,[29, 31, 45, 75, 87],[1, 9, 31, 1305, 8091, 24273, 67425, 202275],[[],[1, 9],[25, 45],[75]]⟩,
    ⟨213,5,fiveSeed122,[29, 31, 45, 75, 81, 87, 93, 135],[1, 3, 31, 93, 3915, 24273, 72819, 202275, 606825],[[5],[],[25, 45],[75]]⟩,
    ⟨1280,5,fiveSeed122,[29, 31, 45, 75, 81, 87, 93, 125, 135, 145, 155, 225, 261, 279, 375, 405, 435, 465],[1, 29, 155, 465, 19575, 121365, 364095, 1011375, 3034125],[[],[1, 9],[25, 45],[75]]⟩,
    ⟨1218,3,fiveSeed122,[29, 31, 45, 75, 81, 87, 93, 125, 135, 145, 155, 225, 243, 261, 279],[3, 93, 465, 1395, 58725, 364095, 1092285, 3034125, 9102375],[[],[],[],[45]]⟩,
    ⟨1487,3,fiveSeed122,[29, 31, 45, 75, 81, 87, 93, 125, 135, 145, 155, 225, 243, 261, 279, 375],[1, 3, 125, 2697, 13485, 40455, 1703025, 10558755, 31676265, 87989625, 263968875],[[],[],[15, 27],[]]⟩,
    ⟨3832,5,fiveSeed122,[29, 31, 45, 75, 81, 87, 93, 125, 135, 145, 155, 225, 243, 261, 279, 375, 405, 435, 465, 625, 675, 725, 775, 783, 837, 899, 1125],[5, 15, 279, 1395, 8091, 293625, 1820475, 5461425, 15170625, 45511875],[[],[1, 9],[],[]]⟩,
    ⟨2043,5,fiveSeed122,[29, 31, 45, 75, 81, 87, 93, 125, 135, 145, 155, 225, 243, 261, 279, 375, 405, 435, 465, 675, 725],[25, 45, 1305, 4495, 176175, 1092285, 3276855, 9102375, 27307125],[[5],[],[],[]]⟩
  ]⟩,
  ⟨37, (exponentTree [0, 4, 9]), [
    ⟨488,35,fiveSeed123,[185, 261, 333, 435, 555, 1073, 1305, 1665, 3219],[1, 9, 435, 555, 1665, 5365, 16095],[[1, 5, 29],[1, 3, 29, 37],[1, 45, 111, 333],[5, 45, 145, 435]]⟩
  ]⟩,
  ⟨41, (exponentTree [0, 4, 9]), [
    ⟨210,5,fiveSeed124,[205, 261],[1, 29, 45, 435, 615, 1845, 5945, 17835],[[5],[1, 9],[1, 9, 15, 45],[1, 3, 9, 87]]⟩
  ]⟩,
  ⟨43, (exponentTree [0, 4, 9]), [
    ⟨169,5,fiveSeed125,[129, 145],[1, 3, 9, 87, 435, 645, 1935, 6235, 18705],[[5],[1, 9],[1, 9, 15, 45],[3, 15, 87]]⟩
  ]⟩,
  ⟨47, (exponentTree [0, 0, 4, 17, 9]), [
    ⟨126,5,fiveSeed126,[87, 135],[1, 5, 15, 1269, 2115, 6815, 20445, 61335],[[5],[1, 9],[3, 5, 15, 47],[1, 27, 87]]⟩
  ]⟩,
  ⟨53, (exponentTree [0, 4, 9]), [
    ⟨96,5,fiveSeed127,[145],[5, 145, 1305, 2385, 7685, 23055],[[5],[1, 9],[3, 5, 9, 53],[5, 9, 29, 87]]⟩
  ]⟩,
  ⟨59, (exponentTree [0, 4, 9]), [
    ⟨81,5,fiveSeed128,[],[5, 15, 295, 1305, 2655, 8555, 25665],[[5],[1, 9],[1, 9, 15, 45],[145]]⟩
  ]⟩,
  ⟨61, (exponentTree [0, 4, 9]), [
    ⟨77,5,fiveSeed129,[87],[1, 3, 61, 305, 1305, 2745, 8845, 26535],[[5],[1, 9],[9, 61],[5, 145]]⟩
  ]⟩
]

set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
private theorem fiveGroup3_5_29_0_ok :
    fiveGroup3_5_29_0.all (checkFullFiveBucket [3, 5, 29]) = true := by decide +kernel

private def fiveGroup3_5_29_1 : List FullFiveBucket := [
  ⟨67, (exponentTree [0, 4, 9]), [
    ⟨69,5,fiveSeed130,[87],[1, 3, 9, 87, 435, 1305, 3015, 9715, 29145],[[5],[1, 9],[3, 67],[5, 15, 145]]⟩
  ]⟩
]

set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
private theorem fiveGroup3_5_29_1_ok :
    fiveGroup3_5_29_1.all (checkFullFiveBucket [3, 5, 29]) = true := by decide +kernel

private def fiveGroup3_5_29 : List FullFiveBucket := fiveGroup3_5_29_0 ++ fiveGroup3_5_29_1
private theorem fiveGroup3_5_29_ok : fiveGroup3_5_29.all (checkFullFiveBucket [3, 5, 29]) = true := by
  simp [fiveGroup3_5_29, List.all_append, fiveGroup3_5_29_0_ok, fiveGroup3_5_29_1_ok]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
private theorem fiveGroup3_5_29_covers : CoversFourthPrimes 29 67 fiveGroup3_5_29 := by
  unfold CoversFourthPrimes
  decide +kernel

set_option maxRecDepth 6000 in
private theorem fiveGroup3_5_31_bound :
    checkFourthTree [3, 5, 31] 62 ((exponentTree [0])) = true := by decide +kernel

private def fiveGroup3_5_31_0 : List FullFiveBucket := [
  ⟨37, (exponentTree [0, 4, 9]), [
    ⟨230,5,fiveSeed131,[45, 93, 111, 155, 185],[3, 5, 45, 1147, 1665, 5735, 17205],[[5],[1, 9],[1, 5, 9, 15, 45],[5, 9, 31, 45]]⟩
  ]⟩,
  ⟨41, (exponentTree [0, 4, 9]), [
    ⟨142,5,fiveSeed132,[155],[5, 9, 45, 1271, 1845, 6355, 19065],[[5],[1, 9],[1, 5, 9, 15, 45],[9, 15, 31, 45]]⟩
  ]⟩,
  ⟨43, (exponentTree [0, 4, 9]), [
    ⟨122,5,fiveSeed133,[129, 155],[1395, 1935, 6665, 19995],[[5],[1, 9],[1, 5, 9, 15, 45],[3, 9, 93]]⟩
  ]⟩,
  ⟨47, (exponentTree [0, 4, 9]), [
    ⟨98,47,fiveSeed134,[141, 155, 235, 279, 423, 465, 705],[47, 1457, 2115, 7285, 21855],[[47],[1, 93],[705],[1, 3, 9, 31, 45, 93, 155, 279, 465]]⟩
  ]⟩,
  ⟨53, (exponentTree [0, 4, 9]), [
    ⟨79,5,fiveSeed135,[155],[9, 15, 53, 1643, 2385, 8215, 24645],[[5],[1, 9],[1, 5, 9, 15, 45],[1, 5, 31, 93]]⟩
  ]⟩,
  ⟨59, (exponentTree [0, 4, 9]), [
    ⟨68,5,fiveSeed136,[],[3, 9, 15, 59, 1829, 2655, 9145, 27435],[[5],[1, 9],[1, 15, 59],[1, 5, 15, 31, 93]]⟩
  ]⟩,
  ⟨61, (exponentTree [0, 4, 9]), [
    ⟨66,5,fiveSeed137,[],[1, 3, 9, 15, 61, 1891, 2745, 9455, 28365],[[5],[1, 9],[5, 9, 61],[3, 9, 45, 93]]⟩
  ]⟩
]

set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
private theorem fiveGroup3_5_31_0_ok :
    fiveGroup3_5_31_0.all (checkFullFiveBucket [3, 5, 31]) = true := by decide +kernel

private def fiveGroup3_5_31 : List FullFiveBucket := fiveGroup3_5_31_0
private theorem fiveGroup3_5_31_ok : fiveGroup3_5_31.all (checkFullFiveBucket [3, 5, 31]) = true := by
  exact fiveGroup3_5_31_0_ok
set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
private theorem fiveGroup3_5_31_covers : CoversFourthPrimes 31 62 fiveGroup3_5_31 := by
  unfold CoversFourthPrimes
  decide +kernel

set_option maxRecDepth 6000 in
private theorem fiveGroup3_5_37_bound :
    checkFourthTree [3, 5, 37] 53 ((exponentTree [0])) = true := by decide +kernel

private def fiveGroup3_5_37_0 : List FullFiveBucket := [
  ⟨41, (exponentTree [0, 0, 4, 17, 9]), [
    ⟨80,5,fiveSeed138,[111],[3, 27, 45, 205, 1665, 1845, 7585, 22755, 68265],[[5],[1, 9],[1, 3, 41, 45],[3, 15, 37, 45]]⟩
  ]⟩,
  ⟨43, (exponentTree [0, 0, 4, 17, 9]), [
    ⟨73,5,fiveSeed139,[45, 111],[5, 37, 333, 1665, 1935, 7955, 23865, 71595],[[5],[1, 9],[3, 15, 27, 45],[3, 5, 15, 37, 45]]⟩
  ]⟩,
  ⟨47, (exponentTree [0, 4, 9]), [
    ⟨64,47,fiveSeed140,[235, 333, 423, 555],[47, 423, 1739, 2115, 8695, 26085],[[47],[1, 9, 37, 47],[141, 705],[3, 5, 185, 333, 555]]⟩
  ]⟩,
  ⟨53, (exponentTree [0, 0, 4, 17, 9]), [
    ⟨55,5,fiveSeed141,[],[9, 15, 53, 477, 1961, 2385, 9805, 29415, 88245],[[5],[1, 9],[1, 9, 27, 53],[1, 3, 15, 111]]⟩
  ]⟩
]

set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
private theorem fiveGroup3_5_37_0_ok :
    fiveGroup3_5_37_0.all (checkFullFiveBucket [3, 5, 37]) = true := by decide +kernel

private def fiveGroup3_5_37 : List FullFiveBucket := fiveGroup3_5_37_0
private theorem fiveGroup3_5_37_ok : fiveGroup3_5_37.all (checkFullFiveBucket [3, 5, 37]) = true := by
  exact fiveGroup3_5_37_0_ok
private theorem fiveGroup3_5_37_covers : CoversFourthPrimes 37 53 fiveGroup3_5_37 := by
  unfold CoversFourthPrimes
  decide +kernel

set_option maxRecDepth 6000 in
private theorem fiveGroup3_5_41_bound :
    checkFourthTree [3, 5, 41] 49 ((exponentTree [0])) = true := by decide +kernel

private def fiveGroup3_5_41_0 : List FullFiveBucket := [
  ⟨43, (exponentTree [0, 0, 4, 17, 9]), [
    ⟨61,5,fiveSeed142,[],[1, 9, 615, 1845, 1935, 8815, 26445, 79335],[[5],[1, 9],[3, 9, 43, 45],[1, 3, 15, 41, 45]]⟩
  ]⟩,
  ⟨47, (exponentTree [0, 0, 4, 17, 9]), [
    ⟨55,5,fiveSeed143,[],[1, 5, 15, 47, 705, 1927, 2115, 9635, 28905, 86715],[[5],[1, 9],[3, 5, 45, 47],[5, 9, 15, 41, 45]]⟩
  ]⟩
]

set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
private theorem fiveGroup3_5_41_0_ok :
    fiveGroup3_5_41_0.all (checkFullFiveBucket [3, 5, 41]) = true := by decide +kernel

private def fiveGroup3_5_41 : List FullFiveBucket := fiveGroup3_5_41_0
private theorem fiveGroup3_5_41_ok : fiveGroup3_5_41.all (checkFullFiveBucket [3, 5, 41]) = true := by
  exact fiveGroup3_5_41_0_ok
private theorem fiveGroup3_5_41_covers : CoversFourthPrimes 41 49 fiveGroup3_5_41 := by
  unfold CoversFourthPrimes
  decide +kernel

set_option maxRecDepth 6000 in
private theorem fiveGroup3_5_43_bound :
    checkFourthTree [3, 5, 43] 48 ((exponentTree [0])) = true := by decide +kernel

private def fiveGroup3_5_43_0 : List FullFiveBucket := [
  ⟨47, (exponentTree [0, 4, 9]), [
    ⟨51,47,fiveSeed144,[235, 387, 423],[47, 141, 705, 2021, 2115, 10105, 30315],[[47],[1, 3, 43, 47],[47, 235, 705],[1, 3, 45, 387, 645]]⟩
  ]⟩
]

set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
private theorem fiveGroup3_5_43_0_ok :
    fiveGroup3_5_43_0.all (checkFullFiveBucket [3, 5, 43]) = true := by decide +kernel

private def fiveGroup3_5_43 : List FullFiveBucket := fiveGroup3_5_43_0
private theorem fiveGroup3_5_43_ok : fiveGroup3_5_43.all (checkFullFiveBucket [3, 5, 43]) = true := by
  exact fiveGroup3_5_43_0_ok
private theorem fiveGroup3_5_43_covers : CoversFourthPrimes 43 48 fiveGroup3_5_43 := by
  unfold CoversFourthPrimes
  decide +kernel

set_option maxRecDepth 6000 in
private theorem fiveGroup3_7_11_bound :
    checkFourthTree [3, 7, 11] 51 ((exponentTree [0])) = true := by decide +kernel

private def fiveGroup3_7_11_0 : List FullFiveBucket := [
  ⟨13, (exponentTree [0, 4, 6, 8, 10, 2, 23, 2, 21, 2, 19, 15, 13, 11, 12, 2, 15, 2, 13, 2, 25, 2, 11, 17, 9]), [
    ⟨60,5,fiveSeed145,[13, 21, 33, 39, 63],[9, 21, 39, 143, 1287, 3003],[[],[],[1, 3, 21],[9, 21]]⟩,
    ⟨237,3,fiveSeed145,[13, 21, 33, 39, 49, 63, 77, 91],[3, 13, 1911, 3003, 4851, 5733, 7007, 9009],[[],[9],[],[7, 11]]⟩,
    ⟨539,5,fiveSeed145,[13, 21, 33, 39, 49, 63, 77, 91, 99, 117, 121, 143, 147, 231, 273],[1, 3, 13, 429, 1911, 14157, 99099, 231231],[[],[1, 3, 11],[1, 3, 21],[]]⟩,
    ⟨22021,1,fiveSeed145,[13, 21, 33, 39, 49, 63, 77, 91, 99, 117, 121, 143, 147, 169, 231, 273, 363, 429, 441, 507, 539, 637, 693, 819, 847, 1001, 1089, 1183, 1287],[7, 13, 77, 5733, 24843, 184041, 1288287, 3006003],[[],[],[],[]]⟩,
    ⟨183,1,fiveSeed145,[13, 21, 27, 33],[1, 3, 21, 189, 429, 3861, 9009],[[],[],[],[]]⟩
  ]⟩,
  ⟨17, (exponentTree [0, 4, 6, 8, 10, 12, 14, 2, 21, 2, 41, 15, 33, 13, 25, 16, 18, 2, 19, 15, 2, 13, 2, 25, 11, 17, 9]), [
    ⟨65,5,fiveSeed146,[17, 21, 33, 51, 63],[3, 11, 33, 231, 1683, 3927],[[],[1, 3, 11],[1, 3, 21],[7, 33]]⟩,
    ⟨94,5,fiveSeed146,[17, 21, 27, 33, 51, 63, 77],[27, 119, 693, 5049, 11781],[[],[],[1, 3, 21],[7, 33]]⟩,
    ⟨153,1,fiveSeed146,[17, 21, 27],[1, 9, 153, 1071, 3927, 5049, 6237, 9639, 11781, 15147],[[1],[],[],[1, 7]]⟩,
    ⟨427,5,fiveSeed146,[17, 21, 27, 33, 51, 63, 77, 81, 99, 119, 121, 153, 187],[3, 77, 891, 3927, 22869, 166617, 388773],[[],[],[1, 3, 21],[7, 33]]⟩,
    ⟨594,7,fiveSeed146,[17, 21, 27, 33, 51, 63, 77, 81, 99, 119, 121, 153, 187, 189, 231, 243, 297, 357],[3, 9, 11, 33, 243, 14399, 68607, 499851, 1166319],[[7],[],[1, 7, 27],[]]⟩,
    ⟨2940,1,fiveSeed146,[17, 21, 27, 33, 51, 63, 77, 81, 99, 119, 121, 153, 187, 189, 231],[1, 11, 81, 5049, 244783, 1166319, 8497467, 19827423],[[],[],[],[1, 7]]⟩,
    ⟨560,1,fiveSeed146,[17, 21, 27, 33, 49, 51, 63],[1, 7, 833, 5049, 35343, 82467],[[],[3],[],[]]⟩,
    ⟨808,1,fiveSeed146,[17, 21, 27, 33, 49, 51, 63, 77, 99],[1, 3, 21, 119, 14161, 85833, 600831, 1401939],[[],[],[],[1, 7]]⟩
  ]⟩,
  ⟨19, (exponentTree [0, 4, 6, 8, 10, 12, 2, 21, 15, 14, 2, 21, 2, 15, 19, 13, 16, 2, 15, 2, 19, 2, 33, 2, 13, 25, 11, 17, 9]), [
    ⟨46,5,fiveSeed147,[33, 57],[3, 77, 231, 1881, 4389],[[],[1, 3, 11],[1, 3, 21],[1, 11, 33]]⟩,
    ⟨209,7,fiveSeed148,[27, 33, 57, 63, 77, 99, 133, 171, 189],[1, 3, 9, 231, 693, 5643, 13167],[[7],[],[1, 7, 27],[63]]⟩,
    ⟨205,1,fiveSeed148,[27, 33, 49],[9, 931, 5643, 39501, 92169],[[],[3],[],[9]]⟩,
    ⟨440,5,fiveSeed148,[27, 33, 49, 57, 63, 77, 99, 121, 133, 147, 171, 189],[3, 99, 10241, 62073, 434511, 1013859],[[],[],[1, 3, 21],[]]⟩,
    ⟨4035,1,fiveSeed148,[27, 33, 49, 57, 63, 77, 99, 121, 133, 147, 171, 189, 209, 231, 297, 361],[27, 77, 1881, 194579, 1179387, 8255709, 19263321],[[],[],[],[9]]⟩,
    ⟨9800,1,fiveSeed148,[27, 33, 49, 57, 63, 77, 99, 121, 133, 147, 171, 189, 209, 231, 297, 343, 363, 399, 441, 513, 539, 627],[11, 27, 693, 71687, 434511, 3041577, 7097013],[[],[3],[],[]]⟩,
    ⟨440,1,fiveSeed148,[27, 33, 49, 57, 63],[1, 27, 2793, 16929, 118503, 276507],[[],[],[],[]]⟩
  ]⟩,
  ⟨23, (exponentTree [0, 4, 6, 8, 10, 12, 14, 16, 2, 27, 21, 2, 15, 19, 18, 20, 2, 29, 21, 2, 15, 2, 41, 2, 19, 33, 13, 25, 11, 17, 9]), [
    ⟨32,5,fiveSeed149,[33, 63],[1, 3, 21, 99, 253, 2277, 5313],[[],[1, 3, 11],[1, 3, 21],[1, 21, 33]]⟩,
    ⟨69,7,fiveSeed150,[27, 33, 63, 69, 77],[1, 9, 69, 297, 759, 6831, 15939],[[7],[],[1, 7, 27],[77]]⟩,
    ⟨161,5,fiveSeed150,[27, 33, 49, 63, 69, 77, 99],[9, 1127, 6831, 47817, 111573],[[],[1, 3, 11],[1, 3, 21],[1, 21, 33]]⟩,
    ⟨483,1,fiveSeed150,[27, 33, 49, 63, 69],[1, 33, 3381, 20493, 143451, 334719],[[1],[3],[],[11]]⟩,
    ⟨1230,5,fiveSeed150,[27, 33, 49, 63, 69, 77, 81, 99, 121, 147, 161, 189, 207, 231, 253, 297, 363, 441, 483],[3, 11, 363, 37191, 225423, 1577961, 3681909],[[],[],[1, 3, 21],[1, 21, 33]]⟩,
    ⟨1862,1,fiveSeed150,[27, 33, 49, 63, 69, 77, 81, 99, 121, 147, 161],[7, 9, 99, 2541, 260337, 1577961, 11045727, 25773363],[[],[3],[],[]]⟩,
    ⟨4953,5,fiveSeed150,[27, 33, 49, 63, 69, 77, 81, 99, 121, 147, 161, 189, 207, 231, 253, 297, 343, 363, 441, 483, 539, 567, 621, 693, 759, 847, 891, 1029, 1089, 1127, 1323],[9, 11, 121, 1127, 27951, 2863707, 17357571, 121502997, 283506993],[[],[],[1, 3, 21],[]]⟩,
    ⟨1417,1,fiveSeed150,[27, 33, 49, 63, 69, 77, 81, 99, 121, 147],[11, 1127, 111573, 676269, 4733883, 11045727],[[],[],[],[]]⟩,
    ⟨44851,1,fiveSeed150,[27, 33, 49, 63, 69, 77, 81, 99, 121, 147, 161, 189, 207, 231, 243, 253, 297, 363, 441, 483, 539, 567, 621, 693, 759, 847, 891, 1089, 1127, 1323, 1331, 1449, 1617, 1701, 1771, 1863, 2079],[27, 99, 12397, 1227303, 7438959, 52072713, 121502997],[[],[],[],[]]⟩
  ]⟩,
  ⟨29, (exponentTree [0, 4, 9]), [
    ⟨319,19,fiveSeed151,[77, 87, 99, 203, 231, 261, 319, 609, 693, 957],[7, 11, 33, 99, 319, 2871, 6699],[[1, 7, 11],[1, 3, 9, 11, 33],[1, 7, 87],[3, 11, 21, 231]]⟩
  ]⟩,
  ⟨31, (exponentTree [0, 4, 9]), [
    ⟨184,7,fiveSeed152,[63, 77, 93, 99, 217, 231],[1, 3, 31, 33, 99, 341, 3069, 7161],[[7],[1, 9, 11],[1, 3, 31],[7, 21, 77]]⟩
  ]⟩,
  ⟨37, (exponentTree [0, 4, 9]), [
    ⟨92,19,fiveSeed153,[63, 77, 99, 111, 231, 259],[9, 11, 63, 111, 407, 3663, 8547],[[1, 7, 11],[9, 11, 37],[1, 3, 7, 21, 63],[1, 11, 99, 231]]⟩
  ]⟩,
  ⟨41, (exponentTree [0, 4, 9]), [
    ⟨74,19,fiveSeed154,[63, 77, 99, 123, 231, 287],[7, 9, 77, 123, 451, 4059, 9471],[[1, 7, 11],[1, 3, 9, 11, 33],[1, 3, 7, 21, 63],[1, 7, 9, 33, 99, 231]]⟩
  ]⟩
]

set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
private theorem fiveGroup3_7_11_0_ok :
    fiveGroup3_7_11_0.all (checkFullFiveBucket [3, 7, 11]) = true := by decide +kernel

private def fiveGroup3_7_11_1 : List FullFiveBucket := [
  ⟨43, (exponentTree [0, 4, 9]), [
    ⟨68,11,fiveSeed155,[63, 77, 99, 129],[11, 693, 4257, 9933],[[11],[33],[3, 9, 43],[231]]⟩
  ]⟩,
  ⟨47, (exponentTree [0, 4, 9]), [
    ⟨60,11,fiveSeed156,[63, 77, 99, 141],[77, 693, 4653, 10857],[[11],[33],[1, 7, 47],[1, 21, 231]]⟩
  ]⟩
]

set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
private theorem fiveGroup3_7_11_1_ok :
    fiveGroup3_7_11_1.all (checkFullFiveBucket [3, 7, 11]) = true := by decide +kernel

private def fiveGroup3_7_11 : List FullFiveBucket := fiveGroup3_7_11_0 ++ fiveGroup3_7_11_1
private theorem fiveGroup3_7_11_ok : fiveGroup3_7_11.all (checkFullFiveBucket [3, 7, 11]) = true := by
  simp [fiveGroup3_7_11, List.all_append, fiveGroup3_7_11_0_ok, fiveGroup3_7_11_1_ok]
private theorem fiveGroup3_7_11_covers : CoversFourthPrimes 11 51 fiveGroup3_7_11 := by
  unfold CoversFourthPrimes
  decide +kernel

set_option maxRecDepth 6000 in
private theorem fiveGroup3_7_13_bound :
    checkFourthTree [3, 7, 13] 36 ((exponentTree [0])) = true := by decide +kernel

private def fiveGroup3_7_13_0 : List FullFiveBucket := [
  ⟨17, (exponentTree [0, 4, 6, 8, 10, 12, 14, 16, 2, 41, 19, 15, 33, 18, 20, 22, 2, 23, 21, 2, 19, 15, 24, 26, 2, 21, 2, 49, 41, 2, 19, 2, 15, 33, 13, 25, 11, 17, 9]), [
    ⟨33,3,fiveSeed157,[],[1, 17, 39, 273, 1989, 4641],[[],[9],[1, 17],[3, 21]]⟩,
    ⟨74,7,fiveSeed158,[27, 39, 51, 63, 91],[3, 7, 9, 153, 819, 5967, 13923],[[7],[],[1, 3, 17, 21],[1, 3, 13, 39]]⟩,
    ⟨189,3,fiveSeed158,[27, 39, 49, 51, 63, 91],[7, 153, 833, 5967, 41769, 97461],[[],[9],[1, 17],[3, 21]]⟩,
    ⟨342,3,fiveSeed158,[27, 39, 49, 51, 63, 81, 91, 117],[3, 21, 459, 2499, 17901, 125307, 292383],[[],[9],[],[3, 21]]⟩,
    ⟨441,7,fiveSeed158,[27, 39, 49, 51, 63, 81, 91, 117, 119, 147, 153, 189, 221, 243],[1, 9, 63, 1377, 7497, 53703, 375921, 877149],[[7],[1, 3, 17],[],[]]⟩,
    ⟨582,7,fiveSeed158,[27, 39, 49, 51, 63, 81, 91, 117, 119, 147, 153, 189, 221, 243, 273, 289],[1, 9, 27, 189, 1071, 23409, 127449, 912951, 6390657, 14911533],[[7],[],[],[7, 49]]⟩,
    ⟨5831,3,fiveSeed158,[27, 39, 49, 51, 63, 81, 91, 117, 119, 147, 153, 189, 221, 243, 273, 289, 343, 351, 357, 441, 459, 567, 637, 663, 819, 833, 867, 1029],[7, 221, 1071, 23409, 127449, 912951, 6390657, 44734599, 104380731],[[],[9],[],[3, 21]]⟩,
    ⟨2203,3,fiveSeed158,[27, 39, 49, 51, 63, 81, 91, 117, 119, 147, 153, 169, 189, 221, 273, 351, 357, 441, 459],[1, 7, 49, 273, 5967, 32487, 232713, 1628991, 3800979],[[],[9],[1, 17],[]]⟩,
    ⟨2757,3,fiveSeed158,[27, 39, 49, 51, 63, 81, 91, 117, 119, 147, 153, 169, 189, 221, 273, 289, 351, 357, 441, 459, 507],[7, 119, 867, 4641, 101439, 552279, 3956121, 27692847, 64616643],[[],[],[],[3, 21]]⟩,
    ⟨9005,3,fiveSeed158,[27, 39, 49, 51, 63, 81, 91, 117, 119, 147, 153, 169, 189, 221, 273, 289, 351, 357, 441, 459, 507, 567, 637, 663, 819, 833, 867, 1053, 1071, 1183, 1323, 1377],[3, 51, 5733, 67473, 1318707, 7179627, 51429573, 360007011, 840016359],[[],[],[1, 17],[]]⟩,
    ⟨1606,3,fiveSeed158,[27, 39, 49, 51, 63, 81, 91, 117, 119, 147, 153, 169, 189, 221, 243, 273, 351],[7, 153, 833, 17901, 97461, 698139, 4886973, 11402937],[[],[],[1, 17],[]]⟩,
    ⟨6150,3,fiveSeed158,[27, 39, 49, 51, 63, 81, 91, 117, 119, 147, 153, 169, 189, 221, 243, 273, 351, 357, 441, 459, 507, 567, 637, 663, 729, 819, 833, 1053],[1, 17, 91, 2873, 53703, 292383, 2094417, 14660919, 34208811],[[],[],[],[]]⟩
  ]⟩,
  ⟨19, (exponentTree [0, 4, 6, 8, 10, 12, 14, 16, 18, 20, 22, 24, 2, 23, 27, 21, 26, 28, 30, 2, 23, 57, 27, 32, 34, 36, 2, 37, 2, 31, 29, 23, 38, 40, 42, 2, 73, 29, 65, 2, 23, 57, 2, 27, 21, 49, 41, 15, 19, 33, 13, 25, 11, 17, 9]), [
    ⟨27,11,fiveSeed159,[57, 63],[1, 91, 273, 2223, 5187],[[],[1, 13, 19],[3, 63],[1, 7, 91]]⟩,
    ⟨50,13,fiveSeed160,[27, 39, 57, 63, 91, 117],[13, 273, 819, 6669, 15561],[[13],[],[21, 57],[117]]⟩,
    ⟨84,9,fiveSeed160,[27, 39, 49, 57, 63, 91, 117],[1, 7, 21, 147, 931, 6669, 46683, 108927],[[],[27],[1, 7, 19, 27],[1, 3, 7, 21, 49]]⟩,
    ⟨187,13,fiveSeed160,[27, 39, 49, 57, 63, 81, 91, 117, 133, 147, 171, 189, 247],[1, 21, 513, 2793, 20007, 140049, 326781],[[13],[39],[],[117]]⟩,
    ⟨282,9,fiveSeed160,[27, 39, 49, 57, 63, 81, 91, 117, 133, 147, 169, 171, 189],[3, 9, 81, 273, 6669, 36309, 260091, 1820637, 4248153],[[],[27],[1, 7, 19, 27],[81]]⟩,
    ⟨427,13,fiveSeed160,[27, 39, 49, 57, 63, 81, 91, 117, 133, 147, 169, 171, 189, 243, 247, 273, 351, 399],[3, 49, 1053, 20007, 108927, 780273, 5461911, 12744459],[[13],[],[21, 57],[117]]⟩,
    ⟨455,13,fiveSeed160,[27, 39, 49, 57, 63, 81, 91, 117, 133, 147, 169, 171, 189, 243, 247, 273, 343, 351, 399],[13, 9633, 120393, 780273, 5461911, 38233377, 89211213],[[13],[39],[21, 57],[]]⟩,
    ⟨1259,9,fiveSeed160,[27, 39, 49, 57, 63, 81, 91, 117, 133, 147, 169, 171, 189, 243, 247, 273, 343, 351, 361, 399, 441, 507, 513, 567, 637],[1, 3, 19, 343, 183027, 2287467, 14825187, 103776309, 726434163, 1695013047],[[],[27],[1, 7, 19, 27],[81]]⟩,
    ⟨2993,3,fiveSeed160,[27, 39, 49, 57, 63, 81, 91, 117, 133, 147, 169, 171, 189, 243, 247, 273, 343, 351, 361, 399, 441, 507],[27, 1083, 549081, 6862401, 44475561, 311328927, 2179302489, 5085039141],[[],[9],[],[27]]⟩,
    ⟨3385,5,fiveSeed160,[27, 39, 49, 57, 63, 81, 91, 117, 133, 147, 169, 171, 189, 243, 247, 273, 343, 351, 361, 399, 441, 507, 513, 567, 637, 729, 741, 819],[1, 3, 7, 567, 59319, 6036849, 90266967, 578182293, 4047276051, 28330932357, 66105508833],[[],[],[3, 27],[1, 3, 7, 13, 21]]⟩,
    ⟨40617,9,fiveSeed160,[27, 39, 49, 57, 63, 81, 91, 117, 133, 147, 169, 171, 189, 243, 247, 273, 343, 351, 361, 399, 441, 507, 513, 567, 637, 729, 741, 819, 931, 1029, 1053, 1083, 1183, 1197, 1323, 1521, 1539, 1701, 1729, 1911, 2197, 2223, 2401, 2457, 2527, 2793, 3087, 3159, 3211, 3249, 3549, 3591, 3969, 4459, 4563, 4617, 4693, 5103, 5187, 5733, 6517, 6591, 6669, 7203, 7371, 7581, 8281, 8379, 9261, 9477, 9633],[9, 81, 3969, 415233, 42257943, 631868769, 4047276051, 28330932357, 198316526499, 462738561831],[[],[27],[1, 7, 19, 27],[]]⟩,
    ⟨3409,7,fiveSeed160,[27, 39, 49, 57, 63, 81, 91, 117, 133, 147, 169, 171, 189, 243, 247, 273, 343, 351, 361, 399, 441, 507, 513, 567, 637, 729, 741, 819, 931, 1029, 1053, 1083],[63, 1197, 29241, 1281189, 20926087, 133426683, 933986781, 6537907467, 15255117423],[[7],[],[],[63]]⟩,
    ⟨34293,3,fiveSeed160,[27, 39, 49, 57, 63, 81, 91, 117, 133, 147, 169, 171, 189, 243, 247, 273, 343, 351, 361, 399, 441, 507, 513, 567, 637, 729, 741, 819, 931, 1029, 1053, 1083, 1183, 1197, 1323, 1521, 1539, 1701, 1729, 1911, 2187, 2223, 2401, 2457, 2527, 2793, 3087, 3159, 3211, 3249],[1, 3, 19, 441, 8379, 204687, 8968323, 146482609, 933986781, 6537907467, 45765352269, 106785821961],[[],[9],[],[27]]⟩,
    ⟨44370,13,fiveSeed160,[27, 39, 49, 57, 63, 81, 91, 117, 133, 147, 169, 171, 189, 243, 247, 273, 343, 351, 361, 399, 441, 507, 513, 567, 637, 729, 741, 819, 931, 1029, 1053, 1083, 1183, 1197, 1323, 1521, 1539, 1701, 1729, 1911, 2187, 2223, 2401, 2457, 2527, 2793, 3087, 3159, 3211, 3249, 3549, 3591, 3969, 4459, 4563, 4617, 4693, 5103, 5187, 5733, 6517, 6561, 6669, 7203, 7371, 7581, 8281, 8379, 9261, 9477, 9633, 9747, 10647, 10773, 11907, 12103, 13377, 13689, 13851, 14079],[1, 3, 63, 1323, 25137, 614061, 26904969, 439447827, 2801960343, 19613722401, 137296056807, 320357465883],[[13],[39],[],[]]⟩,
    ⟨7338,5,fiveSeed160,[27, 39, 49, 57, 63, 81, 91, 117, 133, 147, 169, 171, 189, 243, 247, 273, 343, 351, 361, 399, 441, 507, 513, 567, 637, 729, 741, 819, 931, 1029, 1053, 1083, 1183, 1197, 1323, 1521, 1539],[1, 3, 39, 819, 15561, 380133, 16655457, 272039131, 1734546879, 12141828153, 84992797071, 198316526499],[[],[],[3, 27],[]]⟩,
    ⟨39240,3,fiveSeed160,[27, 39, 49, 57, 63, 81, 91, 117, 133, 147, 169, 171, 189, 243, 247, 273, 343, 351, 361, 399, 441, 507, 513, 567, 637, 729, 741, 819, 931, 1029, 1053, 1083, 1183, 1197, 1323, 1521, 1539, 1701, 1729, 1911, 2187, 2197, 2223, 2457, 2527, 2793, 3087, 3159, 3211, 3249, 3549, 3591],[1, 3, 13, 27, 819, 15561, 295659, 7222527, 316453683, 5168743489, 32956390701, 230694734907, 1614863144349, 3768014003481],[[],[],[],[27]]⟩,
    ⟨1193806,3,fiveSeed160,[27, 39, 49, 57, 63, 81, 91, 117, 133, 147, 169, 171, 189, 243, 247, 273, 343, 351, 361, 399, 441, 507, 513, 567, 637, 729, 741, 819, 931, 1029, 1053, 1083, 1183, 1197, 1323, 1521, 1539, 1701, 1729, 1911, 2187, 2197, 2223, 2457, 2527, 2793, 3087, 3159, 3211, 3249, 3549, 3591, 3969, 4459, 4563, 4617, 4693, 5103, 5187, 5733, 6517, 6591, 6669, 6859, 7371, 7581, 8281, 8379, 9261, 9477, 9633, 9747, 10647, 10773, 11907, 12103, 13377, 13689, 13851, 14079, 15309, 15379, 15561, 17199, 17689, 19551, 19773, 20007, 20577, 22113, 22477, 22743, 24843, 25137, 27783, 28431, 28561, 28899, 29241, 31941, 32319, 32851, 35721, 36309, 40131, 41067, 41553, 41743, 42237, 46137, 46683, 48013, 51597, 53067, 57967, 58653, 59319, 60021, 61009, 61731, 66339, 67431],[1, 3, 19, 441, 8379, 159201, 3889053, 93892851, 4113897879, 67193665357, 428433079113, 2999031553791, 20993220876537, 48984182045253],[[],[],[],[]]⟩,
    ⟨28856,5,fiveSeed160,[27, 39, 49, 57, 63, 81, 91, 117, 133, 147, 169, 171, 189, 243, 247, 273, 343, 351, 361, 399, 441, 507, 513, 567, 637, 729, 741, 819, 931, 1029, 1053, 1083, 1183, 1197, 1323, 1521, 1539, 1701, 1729, 1911, 2187, 2197, 2223, 2457, 2527, 2793, 3087, 3159, 3211, 3249, 3549, 3591, 3969, 4459, 4563, 4617],[1, 63, 2527, 46683, 1140399, 49966371, 816117393, 5203640637, 36425484459, 254978391213, 594949579497],[[],[],[3, 27],[]]⟩,
    ⟨53018,7,fiveSeed160,[27, 39, 49, 57, 63, 81, 91, 117, 133, 147, 169, 171, 189, 243, 247, 273, 343, 351, 361, 399, 441, 507, 513, 567, 637, 729, 741, 819, 931, 1029, 1053, 1083, 1183, 1197, 1323, 1521, 1539, 1701, 1729, 1911, 2187, 2197, 2223, 2457, 2527, 2793, 3087, 3159, 3211, 3249, 3549, 3591, 3969, 4459, 4563, 4617, 4693, 5103, 5187, 5733, 6517, 6561, 6591, 6669, 7371, 7581, 8281, 8379, 9261, 9477, 9633, 9747],[7, 189, 7581, 140049, 3421197, 149899113, 2448352179, 15610921911, 109276453377, 764935173639, 1784848738491],[[7],[],[],[]]⟩,
    ⟨1276693,5,fiveSeed160,[27, 39, 49, 57, 63, 81, 91, 117, 133, 147, 169, 171, 189, 243, 247, 273, 343, 351, 361, 399, 441, 507, 513, 567, 637, 729, 741, 819, 931, 1029, 1053, 1083, 1183, 1197, 1323, 1521, 1539, 1701, 1729, 1911, 2187, 2197, 2223, 2457, 2527, 2793, 3087, 3159, 3211, 3249, 3549, 3591, 3969, 4459, 4563, 4617, 4693, 5103, 5187, 5733, 6517, 6561, 6591, 6669, 7371, 7581, 8281, 8379, 9261, 9477, 9633, 9747, 10647, 10773, 11907, 12103, 13377, 13689, 13851, 14079, 15309, 15379, 15561, 17199, 17689, 19551, 19683, 19773, 20007, 22113, 22477, 22743, 24843, 25137, 27783, 28431, 28561, 28899, 29241, 31941, 32319, 32851, 35721, 36309, 40131, 41067, 41553, 41743, 42237, 45927, 46137, 46683, 51597, 53067, 57967, 58653, 59319, 60021, 61009, 66339, 67431, 68229, 74529, 75411, 83349, 84721, 85293, 85683, 86697, 87723, 95823, 96957, 98553, 107163, 107653, 108927, 120393],[1, 7, 21, 189, 3969, 75411, 1842183, 44475561, 1948688469, 31828578327, 202941984843, 1420593893901, 9944157257307, 23203033600383],[[],[],[3, 27],[]]⟩
  ]⟩,
  ⟨23, (exponentTree [4]), [
    ⟨111,31,fiveSeed161,[483, 897],[1, 3, 39, 91, 897, 2093],[[1, 7, 23],[1, 23, 69],[1, 3, 21, 161],[1, 7, 21, 39, 273]]⟩
  ]⟩,
  ⟨29, (exponentTree [0, 4, 9]), [
    ⟨54,29,fiveSeed162,[63, 87, 91, 117, 203, 261],[7, 21, 29, 117, 377, 3393, 7917],[[29],[87],[3, 21, 63, 87],[3, 13, 117, 273]]⟩
  ]⟩,
  ⟨31, (exponentTree [0, 4, 9]), [
    ⟨48,31,fiveSeed163,[91, 93, 117, 217, 273],[9, 21, 39, 117, 403, 3627, 8463],[[31],[93],[9, 21, 63, 93],[3, 9, 63, 117, 273]]⟩
  ]⟩
]

set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
private theorem fiveGroup3_7_13_0_ok :
    fiveGroup3_7_13_0.all (checkFullFiveBucket [3, 7, 13]) = true := by decide +kernel

private def fiveGroup3_7_13 : List FullFiveBucket := fiveGroup3_7_13_0
private theorem fiveGroup3_7_13_ok : fiveGroup3_7_13.all (checkFullFiveBucket [3, 7, 13]) = true := by
  exact fiveGroup3_7_13_0_ok
private theorem fiveGroup3_7_13_covers : CoversFourthPrimes 13 36 fiveGroup3_7_13 := by
  unfold CoversFourthPrimes
  decide +kernel

set_option maxRecDepth 6000 in
private theorem fiveGroup3_7_17_bound :
    checkFourthTree [3, 7, 17] 26 ((exponentTree [0])) = true := by decide +kernel

private def fiveGroup3_7_17_0 : List FullFiveBucket := [
  ⟨19, (exponentTree [0, 4, 9]), [
    ⟨53,7,fiveSeed164,[57, 63],[19, 63, 399, 2907, 6783],[[7],[1, 3, 17],[7, 9, 19, 21],[63]]⟩
  ]⟩,
  ⟨23, (exponentTree [0, 4, 9]), [
    ⟨35,7,fiveSeed165,[69],[1, 7, 23, 69, 483, 3519, 8211],[[7],[1, 3, 17],[3, 9, 21, 23],[9, 17, 51]]⟩
  ]⟩
]

set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
private theorem fiveGroup3_7_17_0_ok :
    fiveGroup3_7_17_0.all (checkFullFiveBucket [3, 7, 17]) = true := by decide +kernel

private def fiveGroup3_7_17 : List FullFiveBucket := fiveGroup3_7_17_0
private theorem fiveGroup3_7_17_ok : fiveGroup3_7_17.all (checkFullFiveBucket [3, 7, 17]) = true := by
  exact fiveGroup3_7_17_0_ok
private theorem fiveGroup3_7_17_covers : CoversFourthPrimes 17 26 fiveGroup3_7_17 := by
  unfold CoversFourthPrimes
  decide +kernel

set_option maxRecDepth 6000 in
private theorem fiveGroup3_7_19_bound :
    checkFourthTree [3, 7, 19] 24 ((exponentTree [0])) = true := by decide +kernel

private def fiveGroup3_7_19_0 : List FullFiveBucket := [
  ⟨23, (exponentTree [0, 4, 9]), [
    ⟨29,19,fiveSeed166,[63, 69, 133],[7, 23, 133, 483, 3933, 9177],[[19],[57],[1, 9, 161],[1, 7, 9, 21, 171]]⟩
  ]⟩
]

set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
private theorem fiveGroup3_7_19_0_ok :
    fiveGroup3_7_19_0.all (checkFullFiveBucket [3, 7, 19]) = true := by decide +kernel

private def fiveGroup3_7_19 : List FullFiveBucket := fiveGroup3_7_19_0
private theorem fiveGroup3_7_19_ok : fiveGroup3_7_19.all (checkFullFiveBucket [3, 7, 19]) = true := by
  exact fiveGroup3_7_19_0_ok
private theorem fiveGroup3_7_19_covers : CoversFourthPrimes 19 24 fiveGroup3_7_19 := by
  unfold CoversFourthPrimes
  decide +kernel

set_option maxRecDepth 6000 in
private theorem fiveGroup3_11_13_bound :
    checkFourthTree [3, 11, 13] 17 ((exponentTree [0])) = true := by decide +kernel

private def fiveGroup3_11_13_0 : List FullFiveBucket := [
  ⟨17, (exponentTree [0, 4, 9]), [
    ⟨19,11,fiveSeed167,[51],[1, 117, 429, 663, 2431, 7293],[[11],[1, 3, 51],[1, 3, 11, 51],[3, 13, 33, 39]]⟩
  ]⟩
]

set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
private theorem fiveGroup3_11_13_0_ok :
    fiveGroup3_11_13_0.all (checkFullFiveBucket [3, 11, 13]) = true := by decide +kernel

private def fiveGroup3_11_13 : List FullFiveBucket := fiveGroup3_11_13_0
private theorem fiveGroup3_11_13_ok : fiveGroup3_11_13.all (checkFullFiveBucket [3, 11, 13]) = true := by
  exact fiveGroup3_11_13_0_ok
private theorem fiveGroup3_11_13_covers : CoversFourthPrimes 13 17 fiveGroup3_11_13 := by
  unfold CoversFourthPrimes
  decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem full_fifth_case {p q r s t a b c d e : ℕ}
    (sorted : List.Pairwise (· < ·) [p,q,r,s,t])
    (valid : ∀ u ∈ [p,q,r,s,t], Nat.Prime u)
    (odd : ∀ u ∈ [p,q,r,s,t], u % 2 = 1)
    (positive : ∀ u ∈ [a,b,c,d,e], 0 < u)
    (abund : Abundant (primeValue [p,q,r,s,t] [a,b,c,d,e]))
    (prim : ∀ u ∈ (primeValue [p,q,r,s,t] [a,b,c,d,e]).properDivisors, ¬ Abundant u)
    :
    HasHalfSum (primeValue [p,q,r,s,t] [a,b,c,d,e]) := by
  have nodup : ([p,q,r,s,t] : List ℕ).Nodup := sorted.imp (fun h => ne_of_lt h)
  have ab := (abundance_ratio_iff nodup valid [a,b,c,d,e]).mp abund
  have pOdd := odd p (by simp)
  have p2 := (valid p (by simp)).two_le
  have pq : p < q := (List.pairwise_cons.mp sorted).1 _ (by simp)
  have tail := (List.pairwise_cons.mp sorted).2
  have inner := (List.pairwise_cons.mp tail).2
  have qr : q < r := (List.pairwise_cons.mp tail).1 _ (by simp)
  have rs : r < s := (List.pairwise_cons.mp inner).1 _ (by simp)
  have qPrime := valid q (by simp)
  have rPrime := valid r (by simp)
  have sPrime := valid s (by simp)
  have tPrime := valid t (by simp)
  have ePos := positive e (by simp)
  have dPos := positive d (by simp)
  have st : s < t := (List.pairwise_cons.mp (List.pairwise_cons.mp inner).2).1 _ (by simp)
  have sOdd := odd s (by simp)
  have tOdd := odd t (by simp)
  have qLow : s+2 ≤ t := by omega
  obtain ⟨rfl, shapes⟩ := full_five_prime_floors (by omega) pOdd (odd q (by simp))
    (odd r (by simp)) sOdd tOdd pq qr rs st qPrime ab
  have fourNodup : ([3,q,r,s] : List ℕ).Nodup := (List.nodup_append.mp
    (show ([3,q,r,s] ++ [t]).Nodup from nodup)).1
  have threeNodup : ([3,q,r] : List ℕ).Nodup := (List.nodup_append.mp
    (show ([3,q,r] ++ [s]).Nodup from fourNodup)).1
  have firstThree : ∀ u ∈ [3,q,r], Nat.Prime u := fun u h =>
    valid u (List.mem_append_left [s,t] h)
  have firstFour : ∀ u ∈ [3,q,r,s], Nat.Prime u := fun u h =>
    valid u (List.mem_append_left [t] h)
  have lastNew : t ∉ ([3,q,r,s] : List ℕ) := by
    have disjoint := (List.nodup_append.mp (show ([3,q,r,s] ++ [t]).Nodup from nodup)).2.2
    exact fun member => disjoint t member t (by simp) rfl
  have positive3 : ∀ u ∈ [a,b,c], 0 < u := fun u h => positive u (List.mem_append_left [d,e] h)
  have positive4 : ∀ u ∈ [a,b,c,d], 0 < u := fun u h => positive u (List.mem_append_left [e] h)
  have valueRatio3 :
      valueRatio [3,q,r,s,t] [a,b,c,d,e] = valueRatio [3,q,r] [a,b,c] * primeRatio s d * primeRatio t e := by
    simp [valueRatio, mul_assoc]
  have valueRatio4 :
      valueRatio [3,q,r,s,t] [a,b,c,d,e] = valueRatio [3,q,r,s] [a,b,c,d] * primeRatio t e :=
    append_valueRatio (ps := [3,q,r,s]) (es := [a,b,c,d]) rfl t e
  have value3 :
      primeValue [3,q,r,s,t] [a,b,c,d,e] = primeValue [3,q,r] [a,b,c] * (s^d * t^e) := by
    simp [primeValue, mul_assoc]
  have value4 :
      primeValue [3,q,r,s,t] [a,b,c,d,e] = primeValue [3,q,r,s] [a,b,c,d] * t^e :=
    append_primeValue (ps := [3,q,r,s]) (es := [a,b,c,d]) rfl t e
  have finish {limit : ℕ} {tree : RangeTree} {buckets : List FullFiveBucket}
      (boundPos : 1 ≤ limit) (boundChecked : checkFourthTree [3,q,r] limit tree = true)
      (allChecked : buckets.all (checkFullFiveBucket [3,q,r]) = true)
      (covers : CoversFourthPrimes r limit buckets) :
      HasHalfSum (primeValue [3,q,r,s,t] [a,b,c,d,e]) := by
    have sLimit := twoLastPrimes_le (ps := [3,q,r]) (es := [a,b,c]) (p := s) (q := t)
      (e := d) (f := e) threeNodup firstThree (fits_initial rfl positive3)
      sPrime tPrime dPos qLow boundPos (valueRatio3 ▸ ab) (value3 ▸ prim) boundChecked
    rw [value4]
    exact checkedFive_of_fourth (ps := [3,q,r]) (es := [a,b,c,d]) (p := s) (q := t)
      (e := e) fourNodup firstFour
      (fits_initial rfl positive4) tPrime lastNew ePos qLow
      (valueRatio4 ▸ ab) (value4 ▸ prim) allChecked covers rs sLimit
  rcases shapes with ⟨rfl, limit⟩ | ⟨rfl, limit⟩ | ⟨rfl, limit⟩
  · have choices : r = 7 ∨ r = 11 ∨ r = 13 ∨ r = 17 ∨ r = 19 ∨ r = 23 ∨ r = 29 ∨ r = 31 ∨ r = 37 ∨ r = 41 ∨ r = 43 := by
      interval_cases r <;> (try norm_num at rPrime) <;> norm_num
    rcases choices with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact finish (by decide) fiveGroup3_5_7_bound fiveGroup3_5_7_ok fiveGroup3_5_7_covers
    · exact finish (by decide) fiveGroup3_5_11_bound fiveGroup3_5_11_ok fiveGroup3_5_11_covers
    · exact finish (by decide) fiveGroup3_5_13_bound fiveGroup3_5_13_ok fiveGroup3_5_13_covers
    · exact finish (by decide) fiveGroup3_5_17_bound fiveGroup3_5_17_ok fiveGroup3_5_17_covers
    · exact finish (by decide) fiveGroup3_5_19_bound fiveGroup3_5_19_ok fiveGroup3_5_19_covers
    · exact finish (by decide) fiveGroup3_5_23_bound fiveGroup3_5_23_ok fiveGroup3_5_23_covers
    · exact finish (by decide) fiveGroup3_5_29_bound fiveGroup3_5_29_ok fiveGroup3_5_29_covers
    · exact finish (by decide) fiveGroup3_5_31_bound fiveGroup3_5_31_ok fiveGroup3_5_31_covers
    · exact finish (by decide) fiveGroup3_5_37_bound fiveGroup3_5_37_ok fiveGroup3_5_37_covers
    · exact finish (by decide) fiveGroup3_5_41_bound fiveGroup3_5_41_ok fiveGroup3_5_41_covers
    · exact finish (by decide) fiveGroup3_5_43_bound fiveGroup3_5_43_ok fiveGroup3_5_43_covers
  · have choices : r = 11 ∨ r = 13 ∨ r = 17 ∨ r = 19 := by
      interval_cases r <;> (try norm_num at rPrime) <;> norm_num
    rcases choices with rfl | rfl | rfl | rfl
    · exact finish (by decide) fiveGroup3_7_11_bound fiveGroup3_7_11_ok fiveGroup3_7_11_covers
    · exact finish (by decide) fiveGroup3_7_13_bound fiveGroup3_7_13_ok fiveGroup3_7_13_covers
    · exact finish (by decide) fiveGroup3_7_17_bound fiveGroup3_7_17_ok fiveGroup3_7_17_covers
    · exact finish (by decide) fiveGroup3_7_19_bound fiveGroup3_7_19_ok fiveGroup3_7_19_covers
  · have choices : r = 13 := by
      interval_cases r <;> (try norm_num at rPrime) <;> norm_num
    rcases choices with rfl
    exact finish (by decide) fiveGroup3_11_13_bound fiveGroup3_11_13_ok fiveGroup3_11_13_covers

private theorem list_length_five {xs : List ℕ} (h : xs.length = 5) :
    ∃ p q r s t, xs = [p,q,r,s,t] := by
  rcases xs with _ | ⟨p, rest⟩
  · simp at h
  rcases rest with _ | ⟨q, rest⟩
  · simp at h
  rcases rest with _ | ⟨r, rest⟩
  · simp at h
  rcases rest with _ | ⟨s, rest⟩
  · simp at h
  rcases rest with _ | ⟨t, rest⟩
  · simp at h
  have nil : rest = [] := List.length_eq_zero_iff.mp (by simp only [List.length_cons] at h; omega)
  exact ⟨p,q,r,s,t,by simp [nil]⟩

private theorem half_five_primes {n : ℕ} (nOdd : Odd n)
    (abund : Abundant n) (prim : ∀ d ∈ n.properDivisors, ¬ Abundant d)
    (five : n.primeFactors.card = 5) :
    HasHalfSum n := by
  let ps := n.primeFactors.sort
  have representation : primeValue ps (ps.map n.factorization) = n := by
    rw [primeValue_map, ← List.prod_toFinset _ (Finset.sort_nodup _ _),
      Finset.sort_toFinset, ← Nat.prod_factorization_eq_prod_primeFactors]
    exact Nat.prod_factorization_pow_eq_self nOdd.pos.ne'
  have valid : ∀ p ∈ ps, Nat.Prime p :=
    fun p h => Nat.prime_of_mem_primeFactors (by simpa [ps] using h)
  have divides : ∀ p ∈ ps, p ∣ n :=
    fun p h => Nat.dvd_of_mem_primeFactors (by simpa [ps] using h)
  have odd : ∀ p ∈ ps, p % 2 = 1 := by
    intro p member
    have ne : p ≠ 2 := by
      rintro rfl
      have oddRem := Nat.odd_iff.mp nOdd
      have evenRem := Nat.mod_eq_zero_of_dvd (divides 2 member)
      omega
    exact Nat.odd_iff.mp ((valid p member).odd_of_ne_two ne)
  have positive : ∀ e ∈ ps.map n.factorization, 0 < e := by
    intro e he
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp he
    exact (valid p hp).factorization_pos_of_dvd nOdd.pos.ne' (divides p hp)
  have sorted : List.Pairwise (· < ·) ps :=
    List.sortedLT_iff_pairwise.mp (Finset.sortedLT_sort _)
  have length : ps.length = 5 := by simpa [ps] using five
  obtain ⟨p,q,r,s,t,shape⟩ := list_length_five length
  rw [shape] at representation sorted valid odd positive
  rw [← representation] at abund prim ⊢
  exact full_fifth_case sorted valid odd positive abund prim

end PrimitiveAbundant

namespace OMA.R_mo_516513_R2

open OMA.S_mo_516513

/-- At least six distinct prime factors, including three. -/
def H1 : Prop :=
  ∀ n : ℕ, Odd n → IsAbundant n → (∀ d ∈ n.properDivisors, ¬ IsAbundant d) →
    6 ≤ n.primeFactors.card → 3 ∣ n →
    ∃ s ⊆ n.divisors, ∑ d ∈ s, d = (n + 1) / 2

/-- At least six distinct prime factors, with three absent. -/
def H2 : Prop :=
  ∀ n : ℕ, Odd n → IsAbundant n → (∀ d ∈ n.properDivisors, ¬ IsAbundant d) →
    6 ≤ n.primeFactors.card → ¬ 3 ∣ n →
    ∃ s ⊆ n.divisors, ∑ d ∈ s, d = (n + 1) / 2

theorem main : H1 → H2 → type_of% @OMA.S_mo_516513.main := by
  intro divisible others n odd abundant primitive
  by_cases small : n.primeFactors.card ≤ 4
  · exact PrimitiveAbundant.half_small_prime_support odd abundant primitive small
  by_cases five : n.primeFactors.card = 5
  · exact PrimitiveAbundant.half_five_primes odd abundant primitive five
  have many : 6 ≤ n.primeFactors.card := by omega
  by_cases three : 3 ∣ n
  · exact divisible n odd abundant primitive many three
  · exact others n odd abundant primitive many three

end OMA.R_mo_516513_R2
