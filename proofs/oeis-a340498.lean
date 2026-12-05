import OMAStatements.S_oeis_a340498

/-!
Before the first visit to a value outside `[0, 2^n)`, the departures from
each value use successive XOR labels. The capacities are the full number
of labels minus the largest power of two bounded by the smaller of the
value and its bitwise complement. The unused edges match complementary
blocks, so each vertex has equal incoming and outgoing capacities.
Counting arrivals prevents exceeding any capacity before exit. At exit any
unfilled capacity would force an unfilled capacity in a smaller block.
Summing the unused labels then gives the first occurrence index.
-/

namespace RotorArithmetic

open OMA.S_oeis_a340498

theorem zero_value : conjecturedValue 0 = 3 := by
  norm_num [conjecturedValue]

private theorem g_difference (n : ℕ) :
    3 * (g (n + 3) - g (n + 2)) = 20 * (4 : ℤ) ^ n - 5 := by
  induction n using Nat.twoStepInduction with
  | zero => norm_num [g]
  | one => norm_num [g]
  | more n ih₀ ih₁ =>
    change 3 * (g (n + 5) - g (n + 4)) = 20 * (4 : ℤ) ^ (n + 2) - 5
    change 3 * (g (n + 4) - g (n + 3)) = 20 * (4 : ℤ) ^ (n + 1) - 5 at ih₁
    rw [show g (n + 5) = 6 * g (n + 4) - 9 * g (n + 3) + 4 * g (n + 2) by rfl]
    simp only [pow_succ] at ih₁ ⊢
    linarith

private theorem value_succ (n : ℕ) :
    conjecturedValue (n + 1) = 2 * conjecturedValue n + (g (n + 2) - g (n + 1)) - 1 := by
  unfold conjecturedValue
  rw [Finset.sum_Icc_succ_top (show 1 ≤ n + 1 by omega)]
  have h : (∑ t ∈ Finset.Icc 1 n, (2 : ℤ) ^ (n + 1 - t) * (g (t + 1) - g t)) =
      2 * ∑ t ∈ Finset.Icc 1 n, (2 : ℤ) ^ (n - t) * (g (t + 1) - g t) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro t ht
    have ht' := (Finset.mem_Icc.mp ht).2
    rw [show n + 1 - t = n - t + 1 by omega, pow_succ]
    ring
  rw [h]
  simp only [Nat.sub_self, pow_zero, one_mul, pow_succ]
  ring

theorem positive_value (n : ℕ) (hn : 1 ≤ n) :
    6 * conjecturedValue n = 5 * (2 : ℤ) ^ (2 * n) + 16 := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show n ≠ 0 by omega)
  suffices h : 6 * conjecturedValue (k + 1) = 5 * (4 : ℤ) ^ (k + 1) + 16 by
    simpa [pow_mul] using h
  clear hn
  induction k with
  | zero => norm_num [value_succ, zero_value, g]
  | succ k ih =>
    rw [value_succ (k + 1)]
    have hg := g_difference k
    simp only [pow_succ] at ih ⊢
    linarith

end RotorArithmetic
namespace RotorArithmetic

open OMA.S_oeis_a340498

theorem first_one :
    ∃ m : ℕ, 1 ≤ m ∧ x m = 2 ^ 0 ∧
      (∀ k : ℕ, 1 ≤ k → k < m → x k ≠ 2 ^ 0) ∧ (m : ℤ) = conjecturedValue 0 := by
  refine ⟨3, by decide, by decide, ?_, by norm_num [zero_value]⟩
  intro k hk hlt
  interval_cases k <;> decide

theorem index_from_unused (n m u : ℕ) (hn : 1 ≤ n)
    (hu : 6 * u + 4 = ((2 : ℕ) ^ n) ^ 2)
    (hm : m + u = ((2 : ℕ) ^ n) ^ 2 + 2) :
    (m : ℤ) = conjecturedValue n := by
  have h₁ : (6 : ℤ) * u + 4 = ((2 : ℤ) ^ n) ^ 2 := by exact_mod_cast hu
  have h₂ : (m : ℤ) + u = ((2 : ℤ) ^ n) ^ 2 + 2 := by exact_mod_cast hm
  have h₃ := positive_value n hn
  rw [Nat.mul_comm 2 n, pow_mul] at h₃
  linarith

end RotorArithmetic

namespace RotorLevels

def floorPower (k : ℕ) : ℕ := if k = 0 then 0 else 2 ^ k.log2

theorem sum_floorPower (n : ℕ) :
    3 * ∑ k ∈ Finset.range (2 ^ n), floorPower k + 1 = 4 ^ n := by
  induction n with
  | zero => simp [floorPower]
  | succ n ih =>
    have h : (∑ k ∈ Finset.range (2 ^ n), floorPower (2 ^ n + k)) = 2 ^ n * 2 ^ n := by
      calc
        _ = ∑ _k ∈ Finset.range (2 ^ n), 2 ^ n := by
          apply Finset.sum_congr rfl
          intro k hk
          have hk' := Finset.mem_range.mp hk
          have hp : 0 < 2 ^ n := by positivity
          have hz : 2 ^ n + k ≠ 0 := by omega
          have hlog : (2 ^ n + k).log2 = n :=
            (Nat.log2_eq_iff hz).mpr ⟨by omega, by rw [pow_succ]; omega⟩
          simp [floorPower, hlog]
        _ = _ := by simp
    rw [pow_succ 2, Nat.mul_two, Finset.sum_range_add, h, pow_succ 4]
    have t : 2 ^ n * 2 ^ n = 4 ^ n := by rw [← mul_pow]; norm_num
    rw [t]
    omega

theorem sum_fold (f : ℕ → ℕ) (m : ℕ) :
    ∑ i ∈ Finset.range (m + m), f (min i (m + m - 1 - i)) =
      2 * ∑ i ∈ Finset.range m, f i := by
  rw [Finset.sum_range_add]
  have h₁ : (∑ i ∈ Finset.range m, f (min i (m + m - 1 - i))) =
      ∑ i ∈ Finset.range m, f i := by
    apply Finset.sum_congr rfl
    intro i hi
    have := Finset.mem_range.mp hi
    rw [min_eq_left (by omega)]
  have h₂ : (∑ i ∈ Finset.range m, f (min (m + i) (m + m - 1 - (m + i)))) =
      ∑ i ∈ Finset.range m, f (m - 1 - i) := by
    apply Finset.sum_congr rfl
    intro i hi
    have := Finset.mem_range.mp hi
    rw [min_eq_right (by omega), show m + m - 1 - (m + i) = m - 1 - i by omega]
  rw [h₁, h₂, Finset.sum_range_reflect]
  omega

theorem sum_unused (n : ℕ) :
    6 * (∑ k ∈ Finset.range (2 ^ (n + 1)),
      floorPower (min k (2 ^ (n + 1) - 1 - k))) + 4 = (2 ^ (n + 1)) ^ 2 := by
  rw [pow_succ 2, Nat.mul_two, sum_fold]
  have h := sum_floorPower n
  have hpow : 2 ^ n * 2 ^ n = 4 ^ n := by rw [← mul_pow]; norm_num
  nlinarith

theorem sum_unused_pos (n : ℕ) (hn : 1 ≤ n) :
    6 * (∑ k ∈ Finset.range (2 ^ n), floorPower (min k (2 ^ n - 1 - k))) + 4 =
      (2 ^ n) ^ 2 := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show n ≠ 0 by omega)
  exact sum_unused k

end RotorLevels
namespace OMA.A340498Rotor
open Finset OMA.S_oeis_a340498

private def place (k : ℕ) : ℕ := x (k+1)
private def visits (k a : ℕ) : ℕ := (xPrefix k).count a

private theorem prefix_length (k : ℕ) : (xPrefix k).length = k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    cases k with
    | zero => rfl
    | succ k => simp [xPrefix, ih]

private theorem prefix_succ (k : ℕ) : xPrefix (k+1) = xPrefix k ++ [place k] := by
  cases k with
  | zero => decide
  | succ k =>
    rw [show k+1+1=k+2 by omega, xPrefix]
    congr 1
    unfold place x
    rw [xPrefix]
    simp only [Nat.add_sub_cancel]
    rw [List.getD_append_right _ _ _ _ (by simp [prefix_length])]
    simp [prefix_length]

@[simp] private theorem place_zero : place 0 = 0 := by decide

private theorem place_succ (k : ℕ) : place (k+1) = place k ^^^ visits k (place k) := by
  have he := prefix_succ (k+1)
  rw [show k+1+1=k+2 by omega, xPrefix] at he
  have hx : (xPrefix (k+1)).getD k 0 = place k := by
    unfold place x
    simp
  have ht : (xPrefix (k+1)).take k = xPrefix k := by
    rw [prefix_succ, List.take_append_of_le_length (by simp [prefix_length])]
    exact List.take_of_length_le (prefix_length k).le
  rw [hx,ht] at he
  exact (List.append_cancel_left he).symm |> List.singleton_inj.mp

private theorem visits_succ (k a : ℕ) :
    visits (k+1) a = visits k a + if a=place k then 1 else 0 := by
  rw [visits, prefix_succ, List.count_append, List.count_singleton]
  congr 1
  by_cases h : a=place k
  · simp [h]
  · simp [h, Ne.symm h]

private def rowIn (a b len : ℕ) : ℕ :=
  ((range len).filter fun j => a ^^^ j=b).card

private theorem rowIn_succ (a b len : ℕ) :
    rowIn a b (len+1) = rowIn a b len + if a^^^len=b then 1 else 0 := by
  unfold rowIn
  rw [range_add_one, filter_insert]
  split_ifs with h
  · rw [card_insert_of_notMem]
    exact fun hm => Nat.lt_irrefl _ (mem_range.mp (mem_filter.mp hm).1)
  · simp

private def inCount (M : ℕ) (out : ℕ → ℕ) (b : ℕ) : ℕ :=
  ∑ a ∈ range M, rowIn a b (out a)

private theorem inCount_step {M k : ℕ} (hv : place k < M) (b : ℕ) :
    inCount M (visits (k+1)) b =
      inCount M (visits k) b + (if place (k+1)=b then 1 else 0) := by
  unfold inCount
  have he (a : ℕ) :
      rowIn a b (visits (k+1) a) = rowIn a b (visits k a) +
        if a=place k then (if place (k+1)=b then 1 else 0) else 0 := by
    rw [visits_succ]
    by_cases h : a=place k
    · subst a
      rw [if_pos rfl, if_pos rfl, rowIn_succ, place_succ]
    · simp [h]
  simp_rw [he, sum_add_distrib]
  simp [sum_ite_eq', mem_range.mpr hv]

private theorem flow {M k : ℕ} (hi : ∀ i<k, place i<M) (b : ℕ) :
    inCount M (visits k) b + (if b=0 then 1 else 0) =
      visits k b + (if b=place k then 1 else 0) := by
  induction k with
  | zero => simp [inCount, rowIn, visits, xPrefix]
  | succ k ih =>
    have h := ih (fun i hik => hi i (by omega))
    rw [inCount_step (hi k (by omega)), visits_succ]
    by_cases hEq : b=place (k+1)
    · simp only [hEq, if_true] at *; omega
    · simp only [hEq, Ne.symm hEq, if_false, add_zero]; omega

private theorem sum_visits {M k : ℕ} (hi : ∀ i<k, place i<M) :
    ∑ a ∈ range M, visits k a = k := by
  induction k with
  | zero => simp [visits, xPrefix]
  | succ k ih =>
    simp_rw [visits_succ, sum_add_distrib]
    rw [ih (fun i hik => hi i (by omega))]
    simp [sum_ite_eq', mem_range.mpr (hi k (by omega))]

private theorem inCount_mono {M : ℕ} {out cap : ℕ → ℕ}
    (h : ∀ a<M, out a ≤ cap a) (b : ℕ) :
    inCount M out b ≤ inCount M cap b := by
  apply sum_le_sum
  intro a ha
  apply card_le_card
  exact filter_subset_filter _ (range_subset_range.mpr (h _ (mem_range.mp ha)))

private theorem inCount_strict {M a j : ℕ} {out cap : ℕ → ℕ}
    (hle : ∀ v<M, out v ≤ cap v) (ha : a<M) (hjlo : out a ≤ j) (hjhi : j<cap a) :
    inCount M out (a^^^j) < inCount M cap (a^^^j) := by
  apply sum_lt_sum
  · intro v hv
    exact card_le_card (filter_subset_filter _ (range_subset_range.mpr (hle _ (mem_range.mp hv))))
  · refine ⟨a,mem_range.mpr ha,card_lt_card ?_⟩
    apply ssubset_iff_subset_ne.mpr
    refine ⟨filter_subset_filter _ (range_subset_range.mpr (hle _ ha)), ?_⟩
    intro hEq
    have hm : j ∈ (range (cap a)).filter (fun i => a^^^i=a^^^j) :=
      mem_filter.mpr ⟨mem_range.mpr hjhi,rfl⟩
    rw [← hEq] at hm
    exact (not_lt_of_ge hjlo) (mem_range.mp (mem_filter.mp hm).1)

private theorem respect_capacity {M k : ℕ} {cap : ℕ → ℕ} (hroot : cap 0=M)
    (hbal : ∀ a<M, inCount M cap a = cap a)
    (hi : ∀ i≤k, place i<M) : ∀ a<M, visits k a ≤ cap a := by
  induction k with
  | zero => simp [visits, xPrefix]
  | succ k ih =>
    have h := ih (fun i hle => hi i (by omega))
    intro a ha
    rw [visits_succ k]
    split_ifs with hEq
    · by_contra! hs
      have hsat : visits k a = cap a := by have := h a ha; omega
      by_cases h0 : a=0
      · have hn := hi (k+1) le_rfl
        rw [place_succ, ← hEq, hsat, h0, hroot, Nat.zero_xor] at hn
        exact (lt_irrefl _) hn
      · have hf := flow (M := M) (k := k) (fun i hik => hi i (by omega)) a
        rw [if_neg h0, if_pos hEq, add_zero, hsat] at hf
        have hle := inCount_mono h a
        rw [hbal a ha,hf] at hle
        omega
    · simpa using h a ha

private theorem exits {M : ℕ} {cap : ℕ → ℕ} (hroot : cap 0=M)
    (hbal : ∀ a<M, inCount M cap a=cap a) :
    ∃ k, M ≤ place k := by
  by_contra! h
  let C := ∑ a ∈ range M, cap a
  have hc := respect_capacity (k := C+1) hroot hbal (fun i _ => h i)
  have hs := sum_le_sum fun a (ha : a∈range M) => hc a (mem_range.mp ha)
  rw [sum_visits (fun i _ => h i)] at hs
  exact (Nat.not_succ_le_self _) hs

private theorem exit_data {e : ℕ} {cap : ℕ → ℕ}
    (hcap : ∀ a<2^e, cap a≤2^e) (hroot : cap 0=2^e)
    (hbal : ∀ a<2^e, inCount (2^e) cap a=cap a) :
    ∃ k, (∀ i≤k, place i<2^e) ∧ place k=0 ∧ visits k 0=2^e ∧
      place (k+1)=2^e ∧ ∀ a<2^e, visits k a≤cap a := by
  let h := exits hroot hbal
  have hp := Nat.find_spec h
  have hn : Nat.find h ≠ 0 := by
    intro hz
    rw [hz,place_zero] at hp
    exact (not_le_of_gt (by positivity : 0 < (2 : ℕ)^e)) hp
  obtain ⟨k,hk⟩ := Nat.exists_eq_succ_of_ne_zero hn
  have hi (i : ℕ) (hki : i≤k) : place i<2^e :=
    lt_of_not_ge (Nat.find_min h (by omega : i<Nat.find h))
  have hc := respect_capacity hroot hbal hi
  have hp' : 2^e≤place (k+1) := by simpa [hk] using hp
  have heq : visits k (place k)=2^e := by
    have hle := (hc _ (hi _ le_rfl)).trans (hcap _ (hi _ le_rfl))
    by_contra hn'
    rw [place_succ] at hp'
    exact (not_lt_of_ge hp') (Nat.xor_lt_two_pow (hi _ le_rfl) (by omega))
  have hr : place k=0 := by
    by_contra hne
    have hf := flow (M := 2^e) (k := k) (fun i hik => hi i (by omega)) (place k)
    rw [if_neg hne,add_zero,if_pos rfl,heq] at hf
    have hle := inCount_mono hc (place k)
    rw [hbal _ (hi _ le_rfl), hf] at hle
    have := hcap _ (hi _ le_rfl)
    omega
  refine ⟨k,hi,hr,by simpa [hr] using heq,?_,hc⟩
  rw [place_succ,heq,hr,Nat.zero_xor]

end OMA.A340498Rotor
namespace OMA.A340498Rotor
open Finset OMA.S_oeis_a340498

private def complement (n a : ℕ) : ℕ := (2^n-1) ^^^ a

@[simp] private theorem xor_cancel (a b : ℕ) : a ^^^ (a ^^^ b) = b := by
  rw [← Nat.xor_assoc, Nat.xor_self, Nat.zero_xor]

@[simp] private theorem complement_complement (n a : ℕ) : complement n (complement n a) = a := by
  exact xor_cancel _ _

private theorem complement_lt {n a : ℕ} (ha : a<2^n) : complement n a<2^n := by
  have h : 0 < (2:ℕ)^n := by positivity
  exact Nat.xor_lt_two_pow (by omega) ha

private theorem complement_add {n a : ℕ} (ha : a<2^n) : a + complement n a = 2^n-1 := by
  induction n generalizing a with
  | zero =>
    have h : a=0 := by simpa using ha
    simp [h,complement]
  | succ n ih =>
    have hp : 0 < (2:ℕ)^n := by positivity
    have hpow : (2:ℕ)^(n+1) = 2 * 2^n := by rw [pow_succ,mul_comm]
    have hm : (2:ℕ)^(n+1)-1 = 2 * (2^n-1) + 1 := by omega
    have hlt : a/2 < 2^n := by omega
    have hd : complement (n+1) a / 2 = complement n (a/2) := by
      unfold complement
      rw [Nat.xor_div_two, hm, show (2 * (2 ^ n - 1) + 1) / 2 = 2 ^ n - 1 by omega]
    have hmod : complement (n+1) a % 2 = (1+a) % 2 := by
      unfold complement
      rw [Nat.xor_mod_two_eq, hm]
      omega
    have hsum := ih hlt
    omega

private theorem complement_eq_sub {n a : ℕ} (ha : a<2^n) :
    complement n a = 2^n-1-a := by
  have := complement_add ha
  omega

private theorem complement_xor (n a j : ℕ) :
    complement n (a^^^j) = complement n a ^^^ j := by
  unfold complement
  rw [Nat.xor_assoc]

private def small (n a : ℕ) : ℕ := min a (complement n a)
private def level (n a : ℕ) : ℕ := if small n a = 0 then 0 else 2^(small n a).log2
private def capacity (n a : ℕ) : ℕ := 2^n - level n a

private theorem small_comp (n a : ℕ) : small n (complement n a) = small n a := by
  simp [small,min_comm]

private theorem small_zero (n : ℕ) : small n 0 = 0 := by simp [small]

private theorem cap_root (n : ℕ) : capacity n 0 = 2^n := by simp [capacity,level,small_zero]

private theorem level_le_small (n a : ℕ) : level n a ≤ small n a := by
  unfold level
  split_ifs with h
  · omega
  · exact ((Nat.log2_eq_iff h).mp rfl).1

private theorem level_le_vertex (n a : ℕ) : level n a ≤ a :=
  (level_le_small n a).trans (min_le_left _ _)

private theorem cap_le (n a : ℕ) : capacity n a≤2^n := Nat.sub_le _ _

private theorem small_lt_half {n a : ℕ} (ha : a<2^(n+1)) : small (n+1) a < 2^n := by
  have he := complement_add ha
  simp only [pow_succ] at he
  unfold small
  omega

private theorem small_eq_self {n a : ℕ} (ha : a<2^n) : small (n+1) a=a := by
  have hp : a<2^(n+1) := (ha.trans_le (by rw [pow_succ]; omega))
  have he := complement_add hp
  simp only [pow_succ] at he
  exact min_eq_left (by omega)

private theorem small_xor {n a j : ℕ}
    (hsmall : small (n+1) a ^^^ j < 2^n) :
    small (n+1) (a^^^j) = small (n+1) a ^^^ j := by
  rw [small]
  by_cases h : a≤complement (n+1) a
  · have h1 : small (n+1) a = a := min_eq_left h
    rw [h1] at hsmall ⊢
    exact small_eq_self hsmall
  · have h1 : small (n+1) a = complement (n+1) a := min_eq_right (by omega)
    rw [h1, ← complement_xor]
    rw [h1, ← complement_xor] at hsmall
    exact (small_comp (n+1) (a^^^j)).symm.trans (small_eq_self hsmall)

private theorem bin_bounds {w : ℕ} (hw : w≠0) :
    2^w.log2 ≤ w ∧ w < 2^(w.log2+1) := (Nat.log2_eq_iff hw).mp rfl

private theorem small_bin_xor {w j : ℕ} (hw : w≠0) (hj : j<2^w.log2) :
    2^w.log2 ≤ w^^^j ∧ w^^^j < 2^(w.log2+1) := by
  have h := bin_bounds hw
  have hdiv : w/2^w.log2=1 := by
    apply Nat.div_eq_of_lt_le
    · simpa only [one_mul] using h.1
    · simpa only [pow_succ,mul_comm] using h.2
  have hdivJ : j/2^w.log2=0 := Nat.div_eq_of_lt hj
  have he : (w^^^j)/2^w.log2=1 := by rw [Nat.xor_div_two_pow,hdiv,hdivJ,Nat.xor_zero]
  have he' := (Nat.div_eq_iff (by positivity : 0 < (2:ℕ)^w.log2)).mp he
  rw [pow_succ]
  omega

private theorem small_bin_drop {w : ℕ} (hw : w≠0) : w^^^2^w.log2 < 2^w.log2 := by
  have h := bin_bounds hw
  have hdiv : w/2^w.log2=1 := by
    apply Nat.div_eq_of_lt_le
    · simpa only [one_mul] using h.1
    · simpa only [pow_succ,mul_comm] using h.2
  have he : (w^^^(2^w.log2))/2^w.log2=0 := by
    rw [Nat.xor_div_two_pow,hdiv,Nat.div_self (by positivity),Nat.xor_self]
  have he' := (Nat.div_eq_iff (by positivity : 0 < (2:ℕ)^w.log2)).mp he
  omega

private theorem level_same {n a j : ℕ} (ha : a<2^n) (hj : j<level n a) :
    level n (complement n (a^^^j)) = level n a := by
  cases n with
  | zero =>
    have h : a=0 := by simpa using ha
    simp [h,level,small_zero] at hj
  | succ n =>
    have hnon : small (n+1) a ≠ 0 := by
      intro he
      simp [level, he] at hj
    have hpow : level (n+1) a=2^(small (n+1) a).log2 := if_neg hnon
    have hbin := small_bin_xor hnon (by simpa only [hpow] using hj)
    have hbelow := small_lt_half ha
    have hlog : (small (n+1) a).log2 < n := by
      have hp := (bin_bounds hnon).1.trans_lt hbelow
      exact (pow_lt_pow_iff_right₀ (by decide : 1 < (2:ℕ))).mp hp
    have htwo : (2:ℕ)^((small (n+1) a).log2+1)≤2^n :=
      pow_le_pow_right₀ (by decide) (by omega)
    have hs := small_xor (hbin.2.trans_le htwo)
    have hpos : small (n+1) (a^^^j) ≠ 0 := by
      rw [hs]
      exact (lt_of_lt_of_le (by positivity) hbin.1).ne'
    have hbin' : (small (n+1) (a^^^j)).log2=(small (n+1) a).log2 := by
      rw [Nat.log2_eq_iff hpos, hs]
      exact hbin
    simp only [level,small_comp,if_neg hpos,if_neg hnon,hbin']

private theorem level_drop {n a : ℕ} (ha : a<2^n) (hpos : 0<level n a) :
    level n (complement n (a^^^level n a)) < level n a := by
  cases n with
  | zero =>
    have h : a=0 := by simpa using ha
    simp [h,level,small_zero] at hpos
  | succ n =>
    have hnon : small (n+1) a ≠ 0 := by
      intro he
      simp [level, he] at hpos
    have hpow : level (n+1) a=2^(small (n+1) a).log2 := if_neg hnon
    have hdrop := small_bin_drop hnon
    have hlev : level (n+1) a < 2^n := (level_le_small _ _).trans_lt (small_lt_half ha)
    have hsmall : small (n+1) a ^^^ level (n+1) a < level (n+1) a := by simpa only [hpow] using hdrop
    have hs := small_xor (hsmall.trans hlev)
    calc
      _ ≤ small (n+1) (complement (n+1) (a^^^level (n+1) a)) := level_le_small _ _
      _ = small (n+1) a ^^^ level (n+1) a := (small_comp _ _).trans hs
      _ < _ := hsmall

private theorem xor_eq_iff (a b j : ℕ) : a^^^j=b ↔ j=a^^^b := by
  constructor
  · intro h
    rw [← h, xor_cancel]
  · intro h
    rw [h, xor_cancel]

private theorem xor_complement_cancel (n a b : ℕ) :
    complement n (a ^^^ complement n (a^^^b)) = b := by
  unfold complement
  rw [← Nat.xor_assoc a _ _, Nat.xor_comm a (2^n-1), Nat.xor_assoc, xor_cancel, xor_cancel]

private theorem edge_unused {n a b : ℕ} (ha : a<2^n) (hb : b<2^n) :
    capacity n a ≤ a^^^b ↔ complement n (a^^^b)<level n a := by
  have hlabel := Nat.xor_lt_two_pow ha hb
  have hL := (level_le_vertex n a).trans_lt ha
  rw [complement_eq_sub hlabel, capacity]
  omega

private theorem unused_symmetric {n a b : ℕ} (ha : a<2^n) (hb : b<2^n)
    (h : capacity n a ≤ a^^^b) : capacity n b ≤ b^^^a := by
  have hlt := (edge_unused ha hb).mp h
  have hlev := level_same ha hlt
  rw [xor_complement_cancel] at hlev
  apply (edge_unused hb ha).mpr
  rw [Nat.xor_comm b a, hlev]
  exact hlt

private theorem allowed_symmetric {n a b : ℕ} (ha : a<2^n) (hb : b<2^n) :
    a^^^b < capacity n a ↔ b^^^a < capacity n b := by
  constructor
  · exact fun h => lt_of_not_ge fun he => (not_le_of_gt h) (unused_symmetric hb ha he)
  · exact fun h => lt_of_not_ge fun he => (not_le_of_gt h) (unused_symmetric ha hb he)

private theorem row_count (a b len : ℕ) : rowIn a b len = if a^^^b<len then 1 else 0 := by
  by_cases h : a^^^b<len
  · have he : (range len).filter (fun j => a^^^j=b) = {a^^^b} := by
      ext j
      simp only [mem_filter, mem_range, mem_singleton, xor_eq_iff]
      exact ⟨fun hx => hx.2, fun hx => ⟨hx ▸ h, hx⟩⟩
    simp [rowIn,he,h]
  · have he : (range len).filter (fun j => a^^^j=b) = ∅ := by
      ext j
      simp only [mem_filter, mem_range, notMem_empty, iff_false, xor_eq_iff]
      rintro ⟨hj,he⟩
      exact h (he ▸ hj)
    simp [rowIn,he,h]

private theorem flow_capacity {n b : ℕ} (hb : b<2^n) :
    inCount (2^n) (capacity n) b = capacity n b := by
  let emb : ℕ ↪ ℕ := ⟨fun j => b^^^j, fun j k h => by simpa only [xor_cancel] using congrArg (fun a => b^^^a) h⟩
  have hF : (range (2^n)).filter (fun a => b^^^a<capacity n b) =
      (range (capacity n b)).map emb := by
    ext a
    simp only [mem_filter,mem_range,mem_map]
    constructor
    · rintro ⟨ha,h⟩
      exact ⟨b^^^a,h,xor_cancel _ _⟩
    · rintro ⟨j,h,rfl⟩
      change b^^^j<2^n ∧ b^^^(b^^^j)<capacity n b
      exact ⟨Nat.xor_lt_two_pow hb (h.trans_le (cap_le _ _)), by rwa [xor_cancel]⟩
  unfold inCount
  simp_rw [row_count]
  calc
    _ = ∑ a∈range (2^n), if b^^^a < capacity n b then 1 else 0 := by
      apply sum_congr rfl
      intro a ha
      by_cases h : a^^^b < capacity n a
      · have h' := (allowed_symmetric (mem_range.mp ha) hb).mp h
        rw [if_pos h,if_pos h']
      · have h' := mt (allowed_symmetric (mem_range.mp ha) hb).mpr h
        rw [if_neg h,if_neg h']
    _ = ((range (2^n)).filter (fun a=>b^^^a<capacity n b)).card := by
      rw [← sum_filter]
      simp
    _ = _ := by rw [hF,card_map,card_range]

private theorem level_zero_root {n a : ℕ} (h : level n a = 0) :
    a = 0 ∨ complement n a = 0 := by
  have hsmall : small n a=0 := by
    by_contra hh
    have h1 : 0 < (2:ℕ)^(small n a).log2 := by positivity
    simp only [level, if_neg hh] at h
    omega
  unfold small at hsmall
  omega

private theorem last_extra_label {n a : ℕ} (ha : a<2^n) :
    a^^^(capacity n a-1) = complement n (a^^^level n a) := by
  have hu := (level_le_vertex n a).trans_lt ha
  have he : capacity n a-1 = complement n (level n a) := by
    rw [capacity, complement_eq_sub hu]
    omega
  rw [he, complement_xor]
  unfold complement
  rw [← Nat.xor_assoc a _ _, Nat.xor_comm a (2^n-1)]

end OMA.A340498Rotor
namespace OMA.A340498Rotor
open Finset OMA.S_oeis_a340498

private theorem saturate {n k : ℕ} (hi : ∀ j≤k, place j < 2^n)
    (hr : place k=0) (hroot : visits k 0=2^n)
    (hc : ∀ a<2^n, visits k a≤capacity n a) :
    ∀ a<2^n, visits k a=capacity n a := by
  have hf (b : ℕ) : inCount (2^n) (visits k) b = visits k b := by
    have he := flow (M := 2^n) (k := k) (fun i hik => hi i (by omega)) b
    rw [hr] at he
    omega
  have H : ∀ d a : ℕ, a<2^n → level n a=d → visits k a=capacity n a := by
    intro d
    induction d using Nat.strong_induction_on with
    | h d ih =>
      intro a ha hd
      by_contra hne
      have hlt : visits k a < capacity n a := lt_of_le_of_ne (hc a ha) hne
      let j := capacity n a - 1
      let b := a^^^j
      have hjlt : j < capacity n a := by
        have hp := hlt
        omega
      have hb : b<2^n := Nat.xor_lt_two_pow ha (hjlt.trans_le (cap_le _ _))
      have hdiff : visits k b < capacity n b := by
        rw [← hf b, ← flow_capacity hb]
        exact inCount_strict hc ha (by omega) hjlt
      have hlabel : b=complement n (a^^^level n a) := last_extra_label ha
      by_cases hz : d=0
      · have hL : level n a=0 := hd.trans hz
        rcases level_zero_root hL with h0|h0
        · subst a
          rw [hroot,cap_root] at hlt
          exact (lt_irrefl _) hlt
        · have hb0 : b=0 := by rw [hlabel,hL,Nat.xor_zero,h0]
          rw [hb0,hroot,cap_root] at hdiff
          exact (lt_irrefl _) hdiff
      · have hlevel : level n b<d := by
          rw [hlabel,← hd]
          apply level_drop ha
          omega
        exact (ne_of_lt hdiff) (ih _ hlevel b hb rfl)
  exact fun a ha => H (level n a) a ha rfl

private theorem total_cycles {n k : ℕ} (hi : ∀ j≤k, place j<2^n)
    (hs : ∀ a<2^n, visits k a=capacity n a) :
    k + (∑ a ∈ range (2^n), level n a) = ((2:ℕ)^n)^2 := by
  have hS : k = ∑ a ∈ range (2^n), capacity n a := by
    rw [← sum_visits (M := 2^n) (k := k) (fun i hik => hi i (by omega))]
    apply sum_congr rfl
    exact fun a ha => hs _ (mem_range.mp ha)
  rw [hS, ← sum_add_distrib]
  calc
    _ = ∑ _a ∈ range (2^n), (2:ℕ)^n := by
      apply sum_congr rfl
      intro a ha
      exact Nat.sub_add_cancel ((level_le_vertex n a).trans (mem_range.mp ha).le)
    _ = _ := by simp [pow_two]

private theorem level_sum (n : ℕ) (hn : 1≤n) :
    6 * (∑ a∈range (2^n), level n a) + 4 = ((2:ℕ)^n)^2 := by
  convert RotorLevels.sum_unused_pos n hn using 3
  apply sum_congr rfl
  intro a ha
  have hl := complement_eq_sub (n := n) (mem_range.mp ha)
  simp only [level,small,RotorLevels.floorPower,hl]

theorem first_power_two (n : ℕ) :
    ∃ m : ℕ, 1 ≤ m ∧ x m = 2 ^ n ∧
      (∀ j : ℕ, 1 ≤ j → j < m → x j ≠ 2 ^ n) ∧ (m : ℤ) = conjecturedValue n := by
  by_cases hn : n=0
  · subst n
    exact RotorArithmetic.first_one
  · have hn' : 1≤n := by omega
    obtain ⟨k,hi,hr,hroot,hnext,hc⟩ :=
      exit_data (e := n) (cap := capacity n) (fun a _ => cap_le n a) (cap_root n) (fun _ hb => flow_capacity hb)
    have hs := saturate hi hr hroot hc
    have ht := total_cycles hi hs
    let U := ∑ a∈range (2^n), level n a
    have hU : 6*U+4=((2:ℕ)^n)^2 := level_sum n hn'
    have hmU : (k+2)+U=((2:ℕ)^n)^2+2 := by
      change k+U=((2:ℕ)^n)^2 at ht
      omega
    refine ⟨k+2,by omega,hnext,?_,RotorArithmetic.index_from_unused n (k+2) U hn' hU hmU⟩
    intro j hj hj'
    obtain ⟨i,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : j≠0)
    exact ne_of_lt (hi i (by omega))

end OMA.A340498Rotor

theorem OMA.solution : type_of% @OMA.S_oeis_a340498.main :=
  OMA.A340498Rotor.first_power_two
