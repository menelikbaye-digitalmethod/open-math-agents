import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R2_H1_R1
import Mathlib.Tactic.IntervalCases

-- Credit: @bioshazard

/-! A unitary-perfect number in the non-simple 7927 branch cannot have four, five, or six
powerful odd prime divisors. We bound the paths among the simple prime divisors, then
group paths by the odd part of their starting prime plus one. For five and six powerful
primes, a finite table bounds each small prime contribution and a reciprocal sum controls
which contributions can occur together. The table rounds upward in integer arithmetic. -/

namespace Erdos1052.PathEnvelope

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1

def generic (p : ℕ) : ℚ := ((p : ℚ) + 1) / ((p : ℚ) - 1)

theorem generic_antitone {p q : ℕ} (hp : 2 ≤ p) (hpq : p ≤ q) :
    generic q ≤ generic p := by
  have hp' : (2 : ℚ) ≤ p := by exact_mod_cast hp
  have hpq' : (p : ℚ) ≤ q := by exact_mod_cast hpq
  unfold generic
  rw [div_le_div_iff₀ (by linarith) (by linarith)]
  nlinarith

theorem fold_max_le {xs : List ℚ} {a bound : ℚ} (ha : a ≤ bound)
    (hx : ∀ x ∈ xs, x ≤ bound) : xs.foldl max a ≤ bound := by
  induction xs generalizing a with
  | nil => exact ha
  | cons x xs ih =>
    exact ih (max_le ha (hx x (by simp))) (fun y hy => hx y (by simp [hy]))

theorem init_le_fold_max (xs : List ℚ) (a : ℚ) : a ≤ xs.foldl max a := by
  induction xs generalizing a with
  | nil => rfl
  | cons x xs ih => exact (le_max_left a x).trans (ih (max a x))

theorem mem_le_fold_max {xs : List ℚ} {x : ℚ} (hx : x ∈ xs) (a : ℚ) :
    x ≤ xs.foldl max a := by
  induction xs generalizing a with
  | nil => simp at hx
  | cons y ys ih =>
    rcases List.mem_cons.mp hx with rfl | h
    · exact (le_max_right a x).trans (init_le_fold_max ys (max a x))
    · exact ih h (max a y)

def weight (children : ℕ → List ℕ) (tail : ℕ → ℕ) : ℕ → ℕ → ℚ
  | 0, c => generic c
  | d + 1, c => (1 + 1 / (c : ℚ)) *
    ((children c).map (weight children tail d)).foldl max (generic (tail c))

variable {children : ℕ → List ℕ} {tail : ℕ → ℕ}

theorem weight_bounds
    (hchildren : ∀ c, 2 ≤ c → ∀ p ∈ children c, 2 * c ≤ p + 1)
    (htail : ∀ c, 2 ≤ c → 2 * c ≤ tail c + 1)
    (d : ℕ) {c : ℕ} (hc : 2 ≤ c) :
    1 + 1 / (c : ℚ) ≤ weight children tail d c ∧
      weight children tail d c ≤ generic c := by
  induction d generalizing c with
  | zero => exact ⟨one_add_le_B hc, le_rfl⟩
  | succ d ih =>
    have ht := htail c hc
    have hbase : 0 ≤ 1 + 1 / (c : ℚ) := by positivity
    change _ ≤ (1 + 1 / (c : ℚ)) *
      ((children c).map (weight children tail d)).foldl max (generic (tail c)) ∧
      (1 + 1 / (c : ℚ)) *
      ((children c).map (weight children tail d)).foldl max (generic (tail c)) ≤ _
    constructor
    · apply le_mul_of_one_le_right hbase
      refine le_trans ?_ (init_le_fold_max _ _)
      have htc : (2 : ℚ) ≤ tail c := by exact_mod_cast (show 2 ≤ tail c by omega)
      unfold generic
      rw [le_div_iff₀ (by linarith)]
      linarith
    · let bound := ((children c).map generic).foldl max (generic (tail c))
      have hfun (p : ℕ) (hp : p ∈ children c) : weight children tail d p ≤ generic p :=
        (ih (by have := hchildren c hc p hp; omega)).2
      have hf : ((children c).map (weight children tail d)).foldl max (generic (tail c)) ≤ bound := by
        apply fold_max_le (init_le_fold_max _ _)
        intro x hx
        obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hx
        exact (hfun p hp).trans (mem_le_fold_max (List.mem_map.mpr ⟨p, hp, rfl⟩) _)
      refine (mul_le_mul_of_nonneg_left hf hbase).trans ?_
      have hpos : 0 < 1 + 1 / (c : ℚ) := by positivity
      change (1 + 1 / (c : ℚ)) * bound ≤ generic c
      rw [mul_comm, ← le_div_iff₀ hpos]
      change ((children c).map generic).foldl max (generic (tail c)) ≤ _
      apply fold_max_le
      · exact (le_div_iff₀ hpos).mpr (by simpa [mul_comm, generic] using B_step hc ht)
      · intro x hx
        obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hx
        exact (le_div_iff₀ hpos).mpr
          (by simpa [mul_comm, generic] using B_step hc (hchildren c hc p hp))

theorem weight_step_of_child {c p d : ℕ} (hp : p ∈ children c) :
    (1 + 1 / (c : ℚ)) * weight children tail d p ≤ weight children tail (d + 1) c := by
  exact mul_le_mul_of_nonneg_left
    (mem_le_fold_max (List.mem_map.mpr ⟨p, hp, rfl⟩) _) (by positivity)

theorem weight_step_of_tail {c p d : ℕ} (ht : 2 ≤ tail c) (hp : tail c ≤ p) :
    (1 + 1 / (c : ℚ)) * generic p ≤ weight children tail (d + 1) c := by
  exact mul_le_mul_of_nonneg_left
    ((generic_antitone ht hp).trans (init_le_fold_max _ _)) (by positivity)

theorem weight_antitone_succ
    (hchildren : ∀ c, 2 ≤ c → ∀ p ∈ children c, 2 * c ≤ p + 1)
    (htail : ∀ c, 2 ≤ c → 2 * c ≤ tail c + 1)
    (d : ℕ) {c : ℕ} (hc : 2 ≤ c) :
    weight children tail (d + 1) c ≤ weight children tail d c := by
  induction d generalizing c with
  | zero => exact (weight_bounds hchildren htail 1 hc).2
  | succ d ih =>
    simp only [weight]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    refine fold_max_le (init_le_fold_max _ _) fun x hx => ?_
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hx
    have hcp := hchildren c hc p hp
    exact (ih (by omega : 2 ≤ p)).trans (mem_le_fold_max (List.mem_map.mpr ⟨p, hp, rfl⟩) _)



end Erdos1052.PathEnvelope

namespace Erdos1052.FourthCertificate

def trialDivisors : List ℕ :=
  [3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 53, 59, 61, 67, 73, 79,
   83, 113, 127, 131, 137, 149, 173, 193, 199, 211, 257, 281, 383, 499, 547, 673,
   827, 829, 1087, 1151, 1951, 2017]

def passesTrial (p : ℕ) : Bool := trialDivisors.all fun d => p % d != 0

def generic (p : ℕ) : ℚ := ((p : ℚ) + 1) / ((p : ℚ) - 1)

def pathWeight : ℕ → ℕ → ℚ
  | 0, p => generic p
  | depth + 1, p =>
    let candidates := [1, 3, 5, 7].map fun j => 2 ^ j * p - 1
    let bounds := (candidates.filter passesTrial).map (pathWeight depth)
    (1 + 1 / (p : ℚ)) * bounds.foldl max (generic (512 * p - 1))

def leafIncrement (u : ℕ) : ℚ :=
  let evenStart := u % 3 != 1
  let powers := if evenStart then [2, 4, 6, 8, 10] else [1, 3, 5, 7, 9]
  let cutoff : ℕ := (if evenStart then 4096 else 2048) * u
  let candidates := (powers.map fun j => 2 ^ j * u - 1).filter passesTrial
  ((candidates.map (pathWeight 2)).prod *
    (3 * (cutoff : ℚ) / (3 * (cutoff : ℚ) - 8))) - 1

def support (q : ℕ) : List ℕ := [q, 65537, 414721, 44479210368001]

def compositeReciprocals (q : ℕ) : ℚ :=
  ((support q).map (fun (p : ℕ) => (p : ℚ) / ((p : ℚ) - 1))).prod - 1 -
    ((support q).map (fun (p : ℕ) => 1 / (p : ℚ))).sum

def budget (q : ℕ) : ℚ :=
  leafIncrement q + leafIncrement 65537 + leafIncrement 414721 +
    4 / (3 * (44479210368001 : ℚ) - 4) +
    (4 * (q : ℚ) / (3 * (q : ℚ) - 4)) * compositeReciprocals q

def passesBudget (q : ℕ) : Bool :=
  !passesTrial q || decide (budget q < 49 / 200000)

-- The separate chunks limit the number of reductions the kernel retains at once.
def screenChunk (start : ℕ) : Bool :=
  (List.range 24).all fun i => passesBudget (3931 + 2 * (start + i))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000 in
theorem screen_chunks (j : ℕ) (hj : j < 39) : screenChunk (24 * j) = true := by
  interval_cases j <;> decide +kernel

theorem screen {q : ℕ} (hlo : 3931 ≤ q) (hhi : q < 5800) (hodd : q % 2 = 1)
    (htrial : passesTrial q = true) : budget q < 49 / 200000 := by
  let i := (q - 3931) / 2
  let j := i / 24
  let k := i % 24
  have hq : q = 3931 + 2 * (24 * j + k) := by
    dsimp [i, j, k]
    omega
  have hj : j < 39 := by dsimp [i, j]; omega
  have hk : k < 24 := Nat.mod_lt _ (by decide)
  have h := List.all_eq_true.mp (screen_chunks j hj) k (List.mem_range.mpr hk)
  change passesBudget (3931 + 2 * (24 * j + k)) = true at h
  rw [← hq] at h
  simpa [passesBudget, htrial] using h


end Erdos1052.FourthCertificate

open scoped BigOperators

namespace Erdos1052.WeightedFiber

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1.Erdos1052C11
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1.Erdos1052C7

def generic (p : ℕ) : ℚ := ((p : ℚ) + 1) / ((p : ℚ) - 1)

theorem spacing {u p q j k : ℕ} (hp : p + 1 = 2 ^ j * u)
    (hq : q + 1 = 2 ^ k * u) (hp3 : (p + 1) % 3 = 2)
    (hq3 : (q + 1) % 3 = 2) (hlt : p < q) : 4 * (p + 1) ≤ q + 1 := by
  have hjk : j < k := by
    by_contra hn
    have hh : 2 ^ k ≤ 2 ^ j := Nat.pow_le_pow_right (by decide) (by omega)
    have hh' := Nat.mul_le_mul_right u hh
    omega
  have hgap : j + 2 ≤ k := by
    by_contra hn
    have he : k = j + 1 := by omega
    rw [he, pow_succ] at hq
    have hdouble : q + 1 = 2 * (p + 1) := by rw [hq, hp]; ring
    omega
  have hh : 2 ^ (j + 2) ≤ 2 ^ k := Nat.pow_le_pow_right (by decide) hgap
  calc
    4 * (p + 1) = 2 ^ (j + 2) * u := by rw [hp, pow_add]; ring
    _ ≤ 2 ^ k * u := Nat.mul_le_mul_right u hh
    _ = q + 1 := hq.symm

theorem head_tail (Q H : Finset ℕ) (β : ℕ → ℚ) (X : ℕ)
    (hX : 4 ≤ X) (hβ1 : ∀ p ∈ Q ∪ H, 1 ≤ β p)
    (hβG : ∀ p ∈ Q, β p ≤ generic p)
    (hhead : ∀ p ∈ Q, p + 1 < X → p ∈ H)
    (hspace : ∀ p ∈ Q, ∀ q ∈ Q, p < q → 4 * (p + 1) ≤ q + 1) :
    ∏ p ∈ Q, β p ≤ (∏ p ∈ H, β p) *
      (3 * (X : ℚ) / (3 * (X : ℚ) - 8)) := by
  classical
  let small := Q.filter (fun p => p + 1 < X)
  let large := Q.filter (fun p => ¬ p + 1 < X)
  have hsplit : (∏ p ∈ small, β p) * (∏ p ∈ large, β p) = ∏ p ∈ Q, β p :=
    Finset.prod_filter_mul_prod_filter_not Q (fun p => p + 1 < X) β
  have hs : small ⊆ H := fun p hp => hhead p (Finset.mem_filter.mp hp).1
    (Finset.mem_filter.mp hp).2
  have hsmall : ∏ p ∈ small, β p ≤ ∏ p ∈ H, β p :=
    Finset.prod_le_prod_of_subset_of_one_le hs
      (fun p hp => (zero_le_one.trans (hβ1 p (Finset.mem_union_left _ (Finset.mem_filter.mp hp).1))))
      (fun p hp _ => hβ1 p (Finset.mem_union_right _ hp))
  have hlarge : ∏ p ∈ large, β p ≤ 3 * (X : ℚ) / (3 * (X : ℚ) - 8) := by
    refine (Finset.prod_le_prod (g := generic)
      (fun p hp => zero_le_one.trans (hβ1 p (Finset.mem_union_left _ (Finset.mem_filter.mp hp).1)))
      (fun p hp => hβG p (Finset.mem_filter.mp hp).1)).trans ?_
    exact quad_tail large.card large X rfl hX
      (fun p hp => Nat.le_of_not_gt (Finset.mem_filter.mp hp).2)
      (fun p hp q hq => hspace p (Finset.mem_filter.mp hp).1 q (Finset.mem_filter.mp hq).1)
  rw [← hsplit]
  exact mul_le_mul hsmall hlarge
    (Finset.prod_nonneg fun p hp => zero_le_one.trans
      (hβ1 p (Finset.mem_union_left _ (Finset.mem_filter.mp hp).1)))
    (Finset.prod_nonneg fun p hp => zero_le_one.trans
      (hβ1 p (Finset.mem_union_right _ hp)))

theorem of_fibers (L : Finset ℕ) (f : ℕ → ℕ) (β : ℕ → ℚ) (w : ℕ → ℚ) (D : ℚ)
    (hβ : ∀ p ∈ L, 0 ≤ β p)
    (hw : ∀ u ∈ L.image f, 0 ≤ w u)
    (hfiber : ∀ u ∈ L.image f, ∏ p ∈ L.filter (fun p => f p = u), β p ≤ 1 + w u)
    (hbudget : ∑ u ∈ L.image f, w u ≤ D) (hD : D < 1) :
    ∏ p ∈ L, β p ≤ 1 / (1 - D) := by
  classical
  rw [← Finset.prod_fiberwise_of_maps_to (g := f) (t := L.image f)
    (fun p hp => Finset.mem_image_of_mem f hp)]
  refine (Finset.prod_le_prod
    (fun u _ => Finset.prod_nonneg fun p hp => hβ p (Finset.mem_filter.mp hp).1)
    hfiber).trans ?_
  have hprod := one_sub_sum_mul_prod_le (L.image f) w hw
  have hnonneg : 0 ≤ ∏ u ∈ L.image f, (1 + w u) :=
    Finset.prod_nonneg fun u hu => by linarith [hw u hu]
  rw [le_div_iff₀ (by linarith)]
  have hfactor : 1 - D ≤ 1 - ∑ u ∈ L.image f, w u := by linarith
  calc
    (∏ u ∈ L.image f, (1 + w u)) * (1 - D) ≤
        (1 - ∑ u ∈ L.image f, w u) * ∏ u ∈ L.image f, (1 + w u) := by
      rw [mul_comm (∏ u ∈ L.image f, (1 + w u))]
      exact mul_le_mul_of_nonneg_right hfactor hnonneg
    _ ≤ 1 := hprod


end Erdos1052.WeightedFiber

open scoped BigOperators

namespace Erdos1052.WeightedFiber

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1.Erdos1052C7

theorem composite_mass (N U : Finset ℕ) (hN : ∀ p ∈ N, p.Prime)
    (hU : ∀ u ∈ U, u ≠ 0 ∧ u ≠ 1 ∧ u ∉ N ∧
      ∀ p : ℕ, p.Prime → p ∣ u → p ∈ N) :
    ∑ u ∈ U, 1 / (u : ℚ) ≤ (∏ p ∈ N, (p : ℚ) / ((p : ℚ) - 1)) -
      1 - ∑ p ∈ N, 1 / (p : ℚ) := by
  classical
  have h1N : 1 ∉ N := fun h => Nat.not_prime_one (hN 1 h)
  have h1U : 1 ∉ U := fun h => (hU 1 h).2.1 rfl
  have hd : Disjoint N U := Finset.disjoint_left.mpr fun p hp hu => (hU p hu).2.2.1 hp
  have hs := smooth_recip N hN (insert 1 (N ∪ U)) (fun u hu => by
    rcases Finset.mem_insert.mp hu with he | hu
    · subst u
      exact ⟨one_ne_zero, fun p hp hdiv => False.elim (hp.ne_one (Nat.dvd_one.mp hdiv))⟩
    rcases Finset.mem_union.mp hu with hn | hu
    · exact ⟨(hN u hn).ne_zero, fun p hp hdiv => by
        have he := (Nat.prime_dvd_prime_iff_eq hp (hN u hn)).mp hdiv
        simpa [he] using hn⟩
    · exact ⟨(hU u hu).1, (hU u hu).2.2.2⟩)
  have h1union : 1 ∉ N ∪ U := by simp [h1N, h1U]
  rw [Finset.sum_insert h1union, Finset.sum_union hd] at hs
  simp only [Nat.cast_one, div_one] at hs
  linarith

theorem weight_sum_le (N U : Finset ℕ) (w : ℕ → ℚ) (C : ℚ)
    (hC : 0 ≤ C) (hN : ∀ p ∈ N, p.Prime)
    (hU : ∀ u ∈ U, u ≠ 0 ∧ u ≠ 1 ∧ ∀ p : ℕ, p.Prime → p ∣ u → p ∈ N)
    (hNw : ∀ p ∈ N, 0 ≤ w p)
    (hUw : ∀ u ∈ U, u ∉ N → w u ≤ C * (1 / (u : ℚ))) :
    ∑ u ∈ U, w u ≤ (∑ p ∈ N, w p) +
      C * ((∏ p ∈ N, (p : ℚ) / ((p : ℚ) - 1)) - 1 - ∑ p ∈ N, 1 / (p : ℚ)) := by
  classical
  rw [← Finset.sum_filter_add_sum_filter_not U (fun u => u ∈ N) w]
  apply add_le_add
  · exact Finset.sum_le_sum_of_subset_of_nonneg (fun u hu => (Finset.mem_filter.mp hu).2)
      (fun u hu _ => hNw u hu)
  · have ht := composite_mass N (U.filter (fun u => u ∉ N)) hN (fun u hu => by
      obtain ⟨hmem, hnot⟩ := Finset.mem_filter.mp hu
      exact ⟨(hU u hmem).1, (hU u hmem).2.1, hnot, (hU u hmem).2.2⟩)
    calc
      (∑ u ∈ U with u ∉ N, w u) ≤ ∑ u ∈ U with u ∉ N, C * (1 / (u : ℚ)) :=
        Finset.sum_le_sum fun u hu => hUw u (Finset.mem_filter.mp hu).1 (Finset.mem_filter.mp hu).2
      _ = C * (∑ u ∈ U with u ∉ N, 1 / (u : ℚ)) := by rw [Finset.mul_sum]
      _ ≤ _ := mul_le_mul_of_nonneg_left ht hC


theorem decomposed_mass (A B q : ℚ) (hq : 1 < q) :
    A * (q / (q - 1)) - 1 - (B + 1 / q) =
      (A - 1 - B) + (A - 1) / (q - 1) + 1 / (q * (q - 1)) := by
  have hn : q ≠ 0 := by linarith
  have hd : q - 1 ≠ 0 := by linarith
  field_simp
  ring

theorem mass_antitone (A B q r : ℚ) (hA : 1 ≤ A) (hq : 1 < q) (hqr : q ≤ r) :
    A * (r / (r - 1)) - 1 - (B + 1 / r) ≤
      A * (q / (q - 1)) - 1 - (B + 1 / q) := by
  rw [decomposed_mass A B r (hq.trans_le hqr), decomposed_mass A B q hq]
  have h1 := div_le_div_of_nonneg_left (sub_nonneg.mpr hA) (by linarith : 0 < q - 1)
    (by linarith : q - 1 ≤ r - 1)
  have h2 := one_div_le_one_div_of_le (by positivity : 0 < q * (q - 1))
    (mul_le_mul hqr (by linarith : q - 1 ≤ r - 1) (by linarith) (by linarith))
  linarith


end Erdos1052.WeightedFiber

open scoped BigOperators

namespace Erdos1052.WeightedFiber

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1.Erdos1052C7
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1.Erdos1052C11

theorem high_fourth_budget (q : ℕ) (hq : 5800 ≤ q)
    (N U : Finset ℕ) (hN : N = {q, 65537, 414721, 44479210368001})
    (hqF : q ≠ 65537) (hqM : q ≠ 414721) (hqL : q ≠ 44479210368001)
    (hprime : ∀ p ∈ N, p.Prime)
    (hU : ∀ u ∈ U, u ≠ 0 ∧ u ≠ 1 ∧ ∀ r : ℕ, r.Prime → r ∣ u → r ∈ N) :
    ∑ u ∈ U, (if u % 3 = 1 then 4 / (3 * (u : ℚ) - 4) else 2 / (3 * (u : ℚ) - 2)) ≤
      49 / 200000 := by
  classical
  let w (u : ℕ) : ℚ := if u % 3 = 1 then 4 / (3 * (u : ℚ) - 4) else 2 / (3 * (u : ℚ) - 2)
  let C : ℚ := (4 / 3) * (3 * 3931 / (3 * 3931 - 4))
  let V := insert 65537 U
  let W := V.erase 65537
  change ∑ u ∈ U, w u ≤ _
  have hF : 65537 ∈ N := by rw [hN]; simp
  have hV : ∀ u ∈ V, u ≠ 0 ∧ u ≠ 1 ∧ ∀ r : ℕ, r.Prime → r ∣ u → r ∈ N := by
    intro u hu
    rcases Finset.mem_insert.mp hu with h | h
    · subst u
      refine ⟨by decide, by decide, fun r hr hd => ?_⟩
      have he := (Nat.prime_dvd_prime_iff_eq hr (hprime _ hF)).mp hd
      simpa [he] using hF
    · exact hU u h
  have hVge (u : ℕ) (hu : u ∈ V) : 3931 ≤ u := by
    have hmem := (hV u hu).2.2 u.minFac (Nat.minFac_prime (hV u hu).2.1) (Nat.minFac_dvd u)
    have hl := Nat.minFac_le (Nat.pos_of_ne_zero (hV u hu).1)
    simp only [hN, Finset.mem_insert, Finset.mem_singleton] at hmem
    omega
  have hWsub : W ⊆ V := Finset.erase_subset ..
  have hWsum : ∑ u ∈ W, w u ≤ C * ∑ u ∈ W, 1 / (u : ℚ) := by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun u hu => xw_le (c := 3931) (by decide) (hVge u (hWsub hu))
  have hUV : ∑ u ∈ U, w u ≤ ∑ u ∈ V, w u := by
    refine Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_insert 65537 U) ?_
    intro u hu _
    have hge : (3931 : ℚ) ≤ u := by exact_mod_cast hVge u hu
    unfold w
    split_ifs <;> exact div_nonneg (by norm_num) (by linarith)
  have hFV : 65537 ∈ V := by simp [V]
  have hFW : 65537 ∉ W := Finset.notMem_erase 65537 V
  have h1V : 1 ∉ V := fun h => (hV 1 h).2.1 rfl
  have hs := smooth_recip N hprime (insert 1 V) (fun u hu => by
    rcases Finset.mem_insert.mp hu with h | h
    · subst u
      exact ⟨one_ne_zero, fun r hr hd => False.elim (hr.ne_one (Nat.dvd_one.mp hd))⟩
    · exact ⟨(hV u h).1, (hV u h).2.2⟩)
  have hsplit (f : ℕ → ℚ) : ∑ u ∈ V, f u = f 65537 + ∑ u ∈ W, f u := by
    rw [← Finset.insert_erase hFV, Finset.sum_insert hFW]
  rw [Finset.sum_insert h1V, hsplit] at hs
  simp only [Nat.cast_one, div_one] at hs
  have hq' : (5800 : ℚ) ≤ q := by exact_mod_cast hq
  have hf : (q : ℚ) / ((q : ℚ) - 1) ≤ 5800 / 5799 := by
    rw [div_le_div_iff₀ (by linarith) (by norm_num)]
    linarith
  have hprod : ∏ p ∈ N, (p : ℚ) / ((p : ℚ) - 1) ≤
      (5800 / 5799 : ℚ) * (65537 / 65536) * (414721 / 414720) *
        (44479210368001 / 44479210368000) := by
    rw [hN, Finset.prod_insert (by simpa using And.intro hqF (And.intro hqM hqL))]
    rw [Finset.prod_insert (by decide : 65537 ∉ ({414721, 44479210368001} : Finset ℕ))]
    rw [Finset.prod_insert (by decide : 414721 ∉ ({44479210368001} : Finset ℕ)),
      Finset.prod_singleton]
    calc
      _ ≤ (5800 / 5799 : ℚ) * ((65537 / 65536) * ((414721 / 414720) *
          (44479210368001 / 44479210368000))) := by
        have hco : (0 : ℚ) ≤ (65537 / 65536) * ((414721 / 414720) *
          (44479210368001 / 44479210368000)) := by norm_num
        have he : ((65537 : ℕ) : ℚ) / (((65537 : ℕ) : ℚ) - 1) *
            (((414721 : ℕ) : ℚ) / (((414721 : ℕ) : ℚ) - 1) *
            (((44479210368001 : ℕ) : ℚ) / (((44479210368001 : ℕ) : ℚ) - 1))) =
            (65537 / 65536 : ℚ) * ((414721 / 414720) *
            (44479210368001 / 44479210368000)) := by norm_num
        rw [he]
        exact mul_le_mul_of_nonneg_right hf hco
      _ = _ := by ring
  have hmass : ∑ u ∈ W, 1 / (u : ℚ) ≤
      (5800 / 5799 : ℚ) * (65537 / 65536) * (414721 / 414720) *
        (44479210368001 / 44479210368000) - 1 - 1 / 65537 := by
    linarith [hs.trans hprod]
  rw [hsplit] at hUV
  have hscalar := mul_le_mul_of_nonneg_left hmass (by norm_num [C] : 0 ≤ C)
  have hFweight : w 65537 = 2 / (3 * 65537 - 2) := by norm_num [w]
  rw [hFweight] at hUV
  linarith [hUV, hWsum.trans hscalar, show (2 : ℚ) / (3 * 65537 - 2) +
    C * ((5800 / 5799) * (65537 / 65536) * (414721 / 414720) *
      (44479210368001 / 44479210368000) - 1 - 1 / 65537) ≤ 49 / 200000 by norm_num [C]]


end Erdos1052.WeightedFiber

namespace Erdos1052.FourthCertificate

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1.Erdos1052C9
open Erdos1052.PathEnvelope

theorem trial_of_prime {p : ℕ} (hp : p.Prime) (h : 2017 < p) :
    passesTrial p = true := by
  unfold passesTrial
  apply List.all_eq_true.mpr
  intro d hd
  have hsmall : trialDivisors.all (fun x => decide (2 ≤ x ∧ x ≤ 2017)) = true := by decide
  have hs : decide (2 ≤ d ∧ d ≤ 2017) = true := List.all_eq_true.mp hsmall d hd
  obtain ⟨hd2, hdl⟩ := of_decide_eq_true hs
  simp only [bne_iff_ne, ne_eq]
  intro hz
  rcases (Nat.dvd_prime hp).mp (Nat.dvd_of_mod_eq_zero hz) with hs | hs <;> omega

def children (p : ℕ) : List ℕ :=
  ([1, 3, 5, 7].map fun j => 2 ^ j * p - 1).filter passesTrial

def cutoff (p : ℕ) : ℕ := 512 * p - 1

theorem path_eq (d p : ℕ) : pathWeight d p = weight children cutoff d p := by
  induction d generalizing p with
  | zero => rfl
  | succ d ih =>
    simp only [pathWeight, weight, children, cutoff]
    have he : (children p).map (pathWeight d) =
        (children p).map (weight children cutoff d) := List.map_congr_left fun q _ => ih q
    exact congrArg (fun l => (1 + 1 / (p : ℚ)) * l.foldl max (generic (512 * p - 1))) he

theorem child_size (c : ℕ) (hc : 2 ≤ c) (p : ℕ) (hp : p ∈ children c) :
    2 * c ≤ p + 1 := by
  have hm := (List.mem_filter.mp hp).1
  obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hm
  have hj1 : 1 ≤ j := by simp at hj; omega
  have hm : 2 ^ 1 ≤ 2 ^ j := Nat.pow_le_pow_right (by decide) hj1
  have := Nat.mul_le_mul_right c hm
  omega

theorem cutoff_size (c : ℕ) (_ : 2 ≤ c) : 2 * c ≤ cutoff c + 1 := by
  unfold cutoff
  omega

theorem parent_mem_or_large {c p : ℕ} (hc : c.Prime) (hcg : 3931 ≤ c)
    (hp : p.Prime) (hp2 : p ≠ 2) (hc3 : c % 3 = 1) (hp3 : p % 3 = 1)
    (hd : c ∣ p + 1)
    (hother : ∀ r : ℕ, r.Prime → r ≠ 2 → r ∣ p + 1 → 3931 ≤ r) :
    p ∈ children c ∨ cutoff c ≤ p := by
  by_cases hbig : cutoff c ≤ p
  · exact Or.inr hbig
  left
  have hcop : Nat.Coprime 2 c := by
    apply Nat.coprime_two_left.mpr
    rcases hc.eq_two_or_odd with h | h
    · omega
    · exact Nat.odd_iff.mpr h
  obtain ⟨e, m, hodd, he⟩ := split_odd hp hp2 hcop hd
  have hm : m = 1 := by
    by_contra hn
    obtain ⟨r, k, hr, hr2, hm, hk⟩ := odd_prime_factor hodd hn
    have hrd : r ∣ p + 1 := ⟨2 * c * (2 ^ e * k), by rw [he, hm]; ring⟩
    have hrge := hother r hr hr2 hrd
    have hrm : r ≤ m := by rw [hm]; exact Nat.le_mul_of_pos_right _ hk
    have hlarge : 256 ≤ 2 ^ e * m := by
      have hh := Nat.le_mul_of_pos_left m (Nat.one_le_two_pow (n := e))
      omega
    have hmul := Nat.mul_le_mul_left (2 * c) hlarge
    have hs : 2 * c * 256 = 512 * c := by ring
    unfold cutoff at hbig
    omega
  have heq : p + 1 = 2 * c * 2 ^ e := by simpa [hm] using he
  have he8 : e < 8 := by
    by_contra hn
    have hh : 2 ^ 8 ≤ 2 ^ e := Nat.pow_le_pow_right (by decide) (by omega)
    have hmul := Nat.mul_le_mul_left (2 * c) hh
    have hs : 2 * c * 2 ^ 8 = 512 * c := by ring
    unfold cutoff at hbig
    omega
  have hpgt : 2017 < p := by
    have hh := two_mul_le hc (by omega : c ≠ 2) hp hp2 hd
    omega
  refine List.mem_filter.mpr ⟨?_, trial_of_prime hp hpgt⟩
  have hpure : p = 2 ^ (e + 1) * c - 1 := by
    have hh : 2 ^ (e + 1) * c = 2 * c * 2 ^ e := by rw [pow_succ]; ring
    omega
  interval_cases e <;> norm_num at hpure heq
  · exact List.mem_map.mpr ⟨1, by simp, hpure.symm⟩
  · omega
  · exact List.mem_map.mpr ⟨3, by simp, hpure.symm⟩
  · omega
  · exact List.mem_map.mpr ⟨5, by simp, hpure.symm⟩
  · omega
  · exact List.mem_map.mpr ⟨7, by simp, hpure.symm⟩
  · omega

theorem pruned_step {c p : ℕ} (hc : c.Prime) (hcg : 3931 ≤ c)
    (hp : p.Prime) (hp2 : p ≠ 2) (hc3 : c % 3 = 1) (hp3 : p % 3 = 1)
    (hd : c ∣ p + 1)
    (hother : ∀ r : ℕ, r.Prime → r ≠ 2 → r ∣ p + 1 → 3931 ≤ r) :
    (1 + 1 / (c : ℚ)) * pathWeight 2 p ≤ pathWeight 2 c := by
  rw [path_eq, path_eq]
  have hcp := two_mul_le hc (by omega : c ≠ 2) hp hp2 hd
  have hpge : 2 ≤ p := by omega
  rcases parent_mem_or_large hc hcg hp hp2 hc3 hp3 hd hother with hm | hl
  · exact (mul_le_mul_of_nonneg_left
      (weight_antitone_succ child_size cutoff_size 1 hpge) (by positivity)).trans
      (weight_step_of_child hm)
  · exact (mul_le_mul_of_nonneg_left
      (weight_bounds child_size cutoff_size 2 hpge).2 (by positivity)).trans
      (weight_step_of_tail (by unfold cutoff; omega) hl)

def capped (β : ℕ → ℚ) (p : ℕ) : ℚ :=
  if 3931 ≤ p then min (β p) (pathWeight 2 p) else β p

theorem capped_le (β : ℕ → ℚ) (p : ℕ) : capped β p ≤ β p := by
  unfold capped
  split <;> simp

theorem capped_bounds (β : ℕ → ℚ) {p : ℕ} (hp : 2 ≤ p)
    (hβ : 1 + 1 / (p : ℚ) ≤ β p ∧ β p ≤ generic p) :
    1 + 1 / (p : ℚ) ≤ capped β p ∧ capped β p ≤ generic p := by
  refine ⟨?_, (capped_le β p).trans hβ.2⟩
  unfold capped
  split
  · rw [le_min_iff, path_eq]
    exact ⟨hβ.1, (weight_bounds child_size cutoff_size 2 hp).1⟩
  · exact hβ.1

theorem capped_step {β : ℕ → ℚ} {p c : ℕ}
    (hp : p.Prime) (hp2 : p ≠ 2) (hc : c.Prime) (hc2 : c ≠ 2)
    (hd : c ∣ p + 1)
    (hβ : (1 + 1 / (c : ℚ)) * β p ≤ β c)
    (hp5 : 3 ∣ p + 1 → p = 5) (hc5 : 3 ∣ c + 1 → c = 5)
    (hother : 3931 ≤ c → ∀ r : ℕ, r.Prime → r ≠ 2 → r ∣ p + 1 → 3931 ≤ r) :
    (1 + 1 / (c : ℚ)) * capped β p ≤ capped β c := by
  have hpos : 0 ≤ 1 + 1 / (c : ℚ) := by positivity
  have hold := (mul_le_mul_of_nonneg_left (capped_le β p) hpos).trans hβ
  by_cases hcg : 3931 ≤ c
  · have hcp := two_mul_le hc hc2 hp hp2 hd
    have hpg : 3931 ≤ p := by omega
    have mod_three (n : ℕ) (hn : n.Prime) (hg : 3931 ≤ n)
        (h : 3 ∣ n + 1 → n = 5) : n % 3 = 1 := by
      have hneq : n ≠ 3 := by omega
      have hn3 : ¬ 3 ∣ n := fun hd =>
        hneq ((Nat.prime_dvd_prime_iff_eq (by norm_num : Nat.Prime 3) hn).mp hd).symm
      have hn2 : ¬ 3 ∣ n + 1 := fun hd => by have he := h hd; omega
      omega
    have hpw : capped β p ≤ pathWeight 2 p := by simp [capped, hpg]
    have hs := pruned_step hc hcg hp hp2 (mod_three c hc hcg hc5) (mod_three p hp hpg hp5)
      hd (hother hcg)
    simpa [capped, hcg, le_min_iff] using
      And.intro hold ((mul_le_mul_of_nonneg_left hpw hpos).trans hs)
  · simpa [capped, hcg] using hold



end Erdos1052.FourthCertificate

open scoped BigOperators

namespace Erdos1052.FourthCertificate

open Erdos1052.WeightedFiber
open Erdos1052.PathEnvelope

private def exponents (u : ℕ) : List ℕ :=
  if u % 3 != 1 then [2, 4, 6, 8, 10] else [1, 3, 5, 7, 9]

private def leafCutoff (u : ℕ) : ℕ :=
  (if u % 3 != 1 then 4096 else 2048) * u

private theorem small_exponent {u k p : ℕ} (_hu : 3931 ≤ u) (_hu3 : u % 3 ≠ 0)
    (hk : 1 ≤ k) (he : p + 1 = 2 ^ k * u) (hm : (p + 1) % 3 = 2)
    (hcut : p + 1 < leafCutoff u) : k ∈ exponents u := by
  by_cases hu1 : u % 3 = 1
  · simp [exponents, hu1]
    have hk11 : k < 11 := by
      by_contra hn
      have hp : 2 ^ 11 ≤ 2 ^ k := Nat.pow_le_pow_right (by decide) (by omega)
      have hh := Nat.mul_le_mul_right u hp
      simp [leafCutoff, hu1] at hcut
      norm_num at hh
      omega
    interval_cases k <;> norm_num at he ⊢ <;> omega
  · simp [exponents, hu1]
    have hk12 : k < 12 := by
      by_contra hn
      have hp : 2 ^ 12 ≤ 2 ^ k := Nat.pow_le_pow_right (by decide) (by omega)
      have hh := Nat.mul_le_mul_right u hp
      simp [leafCutoff, hu1] at hcut
      norm_num at hh
      omega
    interval_cases k <;> norm_num at he ⊢ <;> omega

theorem bounded_fiber {u : ℕ} (hu : 3931 ≤ u) (hu3 : u % 3 ≠ 0) (Q : Finset ℕ)
    (hQ : ∀ p ∈ Q, p.Prime ∧ (p + 1) % 3 = 2 ∧ ∃ k, 1 ≤ k ∧ p + 1 = 2 ^ k * u) :
    ∏ p ∈ Q, pathWeight 2 p ≤ 1 + leafIncrement u := by
  classical
  let raw := (exponents u).map (fun j => 2 ^ j * u - 1)
  let H := raw.filter passesTrial
  have size (j : ℕ) (hj : j ∈ exponents u) : 1 ≤ j := by
    unfold exponents at hj
    split_ifs at hj <;> simp at hj <;> omega
  have hraw : raw.Nodup := by
    have hpow : Function.Injective (fun j : ℕ => 2 ^ j * u - 1) := by
      intro a b h
      change 2 ^ a * u - 1 = 2 ^ b * u - 1 at h
      have hm (j : ℕ) : 1 ≤ 2 ^ j * u := by
        have hp : 1 ≤ 2 ^ j := Nat.one_le_two_pow
        exact (by omega : 1 ≤ u).trans (Nat.le_mul_of_pos_left u hp)
      have heq : 2 ^ a * u = 2 ^ b * u := by
        have := hm a
        have := hm b
        omega
      exact (Nat.pow_right_injective (by decide : 1 < (2 : ℕ)))
        (Nat.eq_of_mul_eq_mul_right (by omega : 0 < u) heq)
    apply List.Nodup.map hpow
    unfold exponents
    split <;> decide
  have hH : H.Nodup := hraw.filter _
  have hsize (p : ℕ) (hp : p ∈ Q ∪ H.toFinset) : 2 ≤ p := by
    rcases Finset.mem_union.mp hp with hp | hp
    · exact (hQ p hp).1.two_le
    have hh := (List.mem_filter.mp (List.mem_toFinset.mp hp)).1
    obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hh
    have h2 := Nat.mul_le_mul_right u (Nat.pow_le_pow_right (by decide : 0 < 2) (size j hj))
    omega
  have hX : 4 ≤ leafCutoff u := by unfold leafCutoff; split <;> omega
  have hmain := head_tail Q H.toFinset (pathWeight 2) (leafCutoff u) hX
    (fun p hp => by
      rw [path_eq]
      exact le_trans (by linarith [show (0 : ℚ) ≤ 1 / (p : ℚ) by positivity] : 1 ≤ 1 + 1 / (p : ℚ))
        (weight_bounds child_size cutoff_size 2 (hsize p hp)).1)
    (fun p hp => by
      rw [path_eq]
      exact (weight_bounds child_size cutoff_size 2 (hQ p hp).1.two_le).2)
    (fun p hp hsmall => by
      obtain ⟨hprime, hmod, k, hk, he⟩ := hQ p hp
      have hh := Nat.mul_le_mul_right u (Nat.pow_le_pow_right (by decide : 0 < 2) hk)
      have hgt : 2017 < p := by omega
      apply List.mem_toFinset.mpr
      apply List.mem_filter.mpr
      exact ⟨List.mem_map.mpr ⟨k, small_exponent hu hu3 hk he hmod hsmall, by omega⟩,
        trial_of_prime hprime hgt⟩)
    (fun p hp q hq hlt => by
      obtain ⟨_, hp3, j, _, he⟩ := hQ p hp
      obtain ⟨_, hq3, k, _, hf⟩ := hQ q hq
      exact spacing he hf hp3 hq3 hlt)
  rw [List.prod_toFinset _ hH] at hmain
  change _ ≤ 1 + ((H.map (pathWeight 2)).prod *
    (3 * (leafCutoff u : ℚ) / (3 * (leafCutoff u : ℚ) - 8)) - 1)
  linarith


end Erdos1052.FourthCertificate

open scoped BigOperators

namespace Erdos1052.FourthCertificate

open Erdos1052.WeightedFiber
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1.Erdos1052C11

def replacement (q u : ℕ) : ℚ :=
  if u = q ∨ u = 65537 ∨ u = 414721 then leafIncrement u
  else if u % 3 = 1 then 4 / (3 * (u : ℚ) - 4) else 2 / (3 * (u : ℚ) - 2)

theorem small_fourth_budget {q : ℕ} (hlo : 3931 ≤ q) (hhi : q < 5800)
    (N U : Finset ℕ) (hN : N = {q, 65537, 414721, 44479210368001})
    (hprime : ∀ p ∈ N, p.Prime)
    (hU : ∀ u ∈ U, u ≠ 0 ∧ u ≠ 1 ∧ ∀ p : ℕ, p.Prime → p ∣ u → p ∈ N) :
    ∑ u ∈ U, replacement q u ≤ 49 / 200000 := by
  classical
  have hq : q.Prime := hprime q (by rw [hN]; simp)
  have hodd : q % 2 = 1 := by
    rcases hq.eq_two_or_odd with h | h
    · omega
    · exact h
  have hF : 65537 ∈ N := by rw [hN]; simp
  have hM : 414721 ∈ N := by rw [hN]; simp
  have hqF : q ≠ 65537 := by omega
  have hqM : q ≠ 414721 := by omega
  have hqL : q ≠ 44479210368001 := by omega
  have hq' : (3931 : ℚ) ≤ q := by exact_mod_cast hlo
  have hm (a : ℕ) (ha : a ∈ N) : q ≤ a := by
    simp only [hN, Finset.mem_insert, Finset.mem_singleton] at ha
    omega
  have nonnegLeaf (u : ℕ) (hu : u ∈ N) : 0 ≤ leafIncrement u := by
    have hbig := hlo.trans (hm u hu)
    have h3 : u % 3 ≠ 0 := by
      intro h
      have he := (Nat.prime_dvd_prime_iff_eq (by norm_num : Nat.Prime 3) (hprime u hu)).mp
        (Nat.dvd_of_mod_eq_zero h)
      omega
    have h := bounded_fiber hbig h3 ∅ (by simp)
    simp only [Finset.prod_empty] at h
    linarith
  let C : ℚ := 4 * (q : ℚ) / (3 * (q : ℚ) - 4)
  have hC : 0 ≤ C := div_nonneg (by positivity) (by linarith)
  have hbound := weight_sum_le N U (replacement q) C hC hprime hU
    (fun u hu => by
      unfold replacement
      split
      · exact nonnegLeaf u hu
      · have hu' : (3931 : ℚ) ≤ u := by exact_mod_cast hlo.trans (hm u hu)
        split_ifs <;> exact div_nonneg (by norm_num) (by linarith))
    (fun u hu hn => by
      have hnot : ¬ (u = q ∨ u = 65537 ∨ u = 414721) := by
        intro h
        apply hn
        rw [hN]
        rcases h with rfl | rfl | rfl <;> simp
      have hge : q ≤ u := (hm u.minFac ((hU u hu).2.2 _ (Nat.minFac_prime (hU u hu).2.1)
        (Nat.minFac_dvd u))).trans (Nat.minFac_le (Nat.pos_of_ne_zero (hU u hu).1))
      rw [replacement, if_neg hnot]
      have h := xw_le (show 2 ≤ q by omega) hge
      convert h using 1 <;> unfold C <;> field_simp <;> ring)
  have hn0 : q ∉ ({65537, 414721, 44479210368001} : Finset ℕ) := by
    simp [hqF, hqM, hqL]
  have hn1 : 65537 ∉ ({414721, 44479210368001} : Finset ℕ) := by decide
  have hn2 : 414721 ∉ ({44479210368001} : Finset ℕ) := by decide
  rw [hN, Finset.sum_insert hn0, Finset.sum_insert hn1, Finset.sum_insert hn2,
    Finset.sum_singleton, Finset.prod_insert hn0, Finset.prod_insert hn1,
    Finset.prod_insert hn2, Finset.prod_singleton, Finset.sum_insert hn0,
    Finset.sum_insert hn1, Finset.sum_insert hn2, Finset.sum_singleton] at hbound
  have he : replacement q 44479210368001 = 4 / (3 * (44479210368001 : ℚ) - 4) := by
    simp [replacement, Ne.symm hqL]
  have hself : replacement q q = leafIncrement q := by simp [replacement]
  have hf' : replacement q 65537 = leafIncrement 65537 := by simp [replacement]
  have hm' : replacement q 414721 = leafIncrement 414721 := by simp [replacement]
  rw [he, hself, hf', hm'] at hbound
  have hbudget : ∑ u ∈ U, replacement q u ≤ budget q := by
    unfold budget compositeReciprocals support
    simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil,
      List.sum_cons, List.sum_nil, mul_one, add_zero]
    convert hbound using 1 <;> dsimp [C] <;> ring
  exact hbudget.trans (screen hlo hhi hodd (trial_of_prime hq (by omega))).le


end Erdos1052.FourthCertificate

open scoped BigOperators

namespace Erdos1052.FourthCertificate

open Erdos1052.WeightedFiber
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1.Erdos1052C11

theorem fourth_leaves {q : ℕ} (hlo : 3931 ≤ q) (N L : Finset ℕ)
    (hN : N = {q, 65537, 414721, 44479210368001})
    (hqF : q ≠ 65537) (hqM : q ≠ 414721) (hqL : q ≠ 44479210368001)
    (hp : ∀ p ∈ N, p.Prime)
    (hLprime : ∀ p ∈ L, p.Prime)
    (hL : ∀ p ∈ L, 2 ∣ p + 1 ∧ (p + 1) % 3 = 2 ∧
      (p + 1) / 2 ^ (p + 1).factorization 2 ≠ 1 ∧
      ∀ r : ℕ, r.Prime → r ≠ 2 → r ∣ p + 1 → r ∈ N)
    (β : ℕ → ℚ)
    (hβ : ∀ p ∈ L, 0 ≤ β p ∧ β p ≤ generic p)
    (hβpath : ∀ p ∈ L, 3931 ≤ p → β p ≤ pathWeight 2 p) :
    ∏ p ∈ L, β p ≤ 1 / (1 - 49 / 200000) := by
  classical
  have hNge (p : ℕ) (hp : p ∈ N) : 3931 ≤ p := by
    simp only [hN, Finset.mem_insert, Finset.mem_singleton] at hp
    omega
  by_cases hhi : q < 5800
  swap
  · refine (Finset.prod_le_prod (fun p hp => (hβ p hp).1) (fun p hp => (hβ p hp).2)).trans ?_
    exact nleaf3 (fun p hm => ⟨hp p hm, (by decide : 2100 ≤ 3931).trans (hNge p hm)⟩)
      (49 / 200000) (by norm_num)
      (fun U hU => high_fourth_budget q (by omega) N U hN hqF hqM hqL hp hU) L hL
  let oddPart (p : ℕ) := (p + 1) / 2 ^ (p + 1).factorization 2
  have hfact (p : ℕ) (hp : p ∈ L) :
      1 ≤ (p + 1).factorization 2 ∧ p + 1 = 2 ^ (p + 1).factorization 2 * oddPart p :=
    ⟨Nat.prime_two.factorization_pos_of_dvd (by omega) (hL p hp).1,
      (Nat.ordProj_mul_ordCompl_eq_self (p + 1) 2).symm⟩
  let U := L.image oddPart
  have hU (u : ℕ) (hu : u ∈ U) :
      u ≠ 0 ∧ u ≠ 1 ∧ ∀ p : ℕ, p.Prime → p ∣ u → p ∈ N := by
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hu
    have h0 : p + 1 ≠ 0 := by omega
    refine ⟨(Nat.ordCompl_pos 2 h0).ne', (hL p hp).2.2.1, fun r hr hd => ?_⟩
    have hodd := Nat.not_dvd_ordCompl Nat.prime_two h0
    have hr2 : r ≠ 2 := by rintro rfl; exact hodd hd
    exact (hL p hp).2.2.2 r hr hr2 (hd.trans (Nat.ordCompl_dvd (p + 1) 2))
  have hUge (u : ℕ) (hu : u ∈ U) : 3931 ≤ u :=
    (hNge _ ((hU u hu).2.2 _ (Nat.minFac_prime (hU u hu).2.1) (Nat.minFac_dvd u))).trans
      (Nat.minFac_le (Nat.pos_of_ne_zero (hU u hu).1))
  have hU3 (u : ℕ) (hu : u ∈ U) : u % 3 ≠ 0 := by
    intro h
    have hmem := (hU u hu).2.2 3 (by norm_num) (Nat.dvd_of_mod_eq_zero h)
    have hs := hNge 3 hmem
    omega
  apply of_fibers L oddPart β (replacement q) (49 / 200000)
    (fun p hp => (hβ p hp).1) _ _ (small_fourth_budget hlo hhi N U hN hp hU) (by norm_num)
  · intro u hu
    have hge : (3931 : ℚ) ≤ u := by exact_mod_cast hUge u hu
    unfold replacement
    split
    · have hh := bounded_fiber (hUge u hu) (hU3 u hu) ∅ (by simp)
      simp only [Finset.prod_empty] at hh
      linarith
    · split_ifs <;> exact div_nonneg (by norm_num) (by linarith)
  · intro u hu
    have hF (p : ℕ) (hp : p ∈ L.filter (fun p => oddPart p = u)) :
        p.Prime ∧ (p + 1) % 3 = 2 ∧ ∃ k, 1 ≤ k ∧ p + 1 = 2 ^ k * u := by
      obtain ⟨hpL, he⟩ := Finset.mem_filter.mp hp
      obtain ⟨hk, hf⟩ := hfact p hpL
      exact ⟨hLprime p hpL, (hL p hpL).2.1, _, hk, he ▸ hf⟩
    unfold replacement
    split
    · refine (Finset.prod_le_prod
        (fun p hp => (hβ p (Finset.mem_filter.mp hp).1).1) (fun p hp => ?_)).trans
        (bounded_fiber (hUge u hu) (hU3 u hu) _ hF)
      obtain ⟨_, _, k, hk, he⟩ := hF p hp
      have hg := hUge u hu
      have hh := Nat.mul_le_mul_right u (Nat.pow_le_pow_right (by decide : 0 < 2) hk)
      exact hβpath p (Finset.mem_filter.mp hp).1 (by omega)
    · refine (Finset.prod_le_prod
        (fun p hp => (hβ p (Finset.mem_filter.mp hp).1).1)
        (fun p hp => (hβ p (Finset.mem_filter.mp hp).1).2)).trans ?_
      exact fiber3 ((by decide : 3 ≤ 3931).trans (hUge u hu)) (hU3 u hu) _
        (fun p hp => (hF p hp).2)


end Erdos1052.FourthCertificate

open scoped BigOperators

namespace Erdos1052.WeightedFiber

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1 hiding H1 H2
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1 hiding H1 H2 H3
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1.Erdos1052C7
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1.Erdos1052C11

theorem masterWeighted {m K K' : ℕ} {N P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (hN : ∀ z ∈ N, z.Prime ∧ 128 ≤ z ∧ N.card + 3 ≤ z)
    (hK : ∀ c : ℕ, c.Prime → c ∣ K → c ∈ N)
    (hKr : (K' : ℚ) / K ≤ 1 + 1 / (2097 * 2100))
    (hNb : ∀ z ∈ N, 2100 ≤ z) (D : ℚ) (hD1 : D < 1)
    (E : (2 ^ m + 1) * K' * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * K * ∏ p ∈ P, p) (hm : 20 ≤ m)
    (T3 : ∀ p ∈ P, 3 ∣ p + 1 → p = 5)
    (β : ℕ → ℚ)
    (hD : ∀ L : Finset ℕ, L ⊆ P →
      (∀ q ∈ L, 2 ∣ q + 1 ∧ (q + 1) % 3 = 2 ∧
        (q + 1) / 2 ^ (q + 1).factorization 2 ≠ 1 ∧
        ∀ c : ℕ, c.Prime → c ≠ 2 → c ∣ q + 1 → c ∈ N) →
      ∏ q ∈ L, β q ≤ 1 / (1 - D))
    (hB : ∀ p ∈ P, 1 + 1 / (p : ℚ) ≤ β p ∧ β p ≤ ((p : ℚ) + 1) / ((p : ℚ) - 1))
    (h4 : ∀ p ∈ P, ∀ c ∈ P, c ∣ p + 1 →
        (∀ c' : ℕ, c'.Prime → c' ≠ 2 → c' ∉ N → c' ∣ p + 1 → c ≤ c') →
        β c ≠ ((c : ℚ) + 1) / ((c : ℚ) - 1) → (1 + 1 / (c : ℚ)) * β p ≤ β c)
    (h1 : 1 ≤ β 3 ∧ 1 ≤ β 7 ∧ 1 ≤ β 31 ∧ 1 ≤ β 127) (h8 : 1 ≤ β 8191)
    (hfin : 1048577 / 1048576 * (β 3 * β 7 * β 31 * β 127) * (β 8191 * (32768 / 32767)) *
      ((1 + 1 / (2097 * 2100)) * (1 / (1 - D))) < 2) :
    False := by
  obtain ⟨S1, -, S2, -, -, -, -, -⟩ := facts hP hK E
  obtain ⟨g, hg⟩ := exists_child N
  have hK0 : 0 < K := K_pos hN hK
  have hpos : ∀ p ∈ P, 0 < p := fun p hp => (hP p hp).1.pos
  have hβpos : ∀ p ∈ P, 0 < β p := fun p hp => by
    have h0 : (0 : ℚ) ≤ 1 / (p : ℚ) := by positivity
    linarith [(hB p hp).1]
  have hg1 : ∀ p ∈ P, g p ∈ P → g p ≠ 1 := fun p _ h h1 => by
    have := (hP _ h).1
    rw [h1] at this
    exact Nat.not_prime_one this
  have hgP : ∀ p ∈ P, g p ≠ 1 → g p ∈ P := fun p hp h =>
    S1 _ ((hg p).2.2.1 h).1 ((hg p).2.2.1 h).2.1 ((hg p).2.2.1 h).2.2 p hp (hg p).1
  have hpath := path_bound g β P.card P rfl hpos
    (fun p hp h => by
      have hc := (hg p).2.2.1 (hg1 p hp h)
      have := two_mul_le hc.1 hc.2.1 (hP p hp).1 (hP p hp).2 (hg p).1
      have := hc.1.two_le
      omega)
    (fun p hp p' hp' h he => by
      have hc := (hg p).2.2.1 (hg1 p hp h)
      exact S2 _ hc.1 hc.2.1 hc.2.2 p hp p' hp' (hg p).1 (he ▸ (hg p').1))
    (fun p hp => (hB p hp).1)
    (fun p hp h => by
      have hc := (hg p).2.2.1 (hg1 p hp h)
      by_cases hsp : β (g p) = (((g p : ℕ) : ℚ) + 1) / (((g p : ℕ) : ℚ) - 1)
      · rw [hsp]
        have h0 : (0 : ℚ) ≤ 1 + 1 / ((g p : ℕ) : ℚ) := by positivity
        exact (mul_le_mul_of_nonneg_left (hB p hp).2 h0).trans
          (B_step hc.1.two_le (two_mul_le hc.1 hc.2.1 (hP p hp).1 (hP p hp).2 (hg p).1))
      · exact h4 p hp (g p) h (hg p).1 (hg p).2.2.2 hsp)
  -- a path starts at a prime q such that every odd prime factor of q + 1 lies in N
  have hleaf : ∀ q ∈ P.filter (fun q => g q ∉ P),
      ∀ c : ℕ, c.Prime → c ≠ 2 → c ∣ q + 1 → c ∈ N := fun q hq => by
    obtain ⟨hqP, hgq⟩ := Finset.mem_filter.mp hq
    by_cases h : g q = 1
    · exact (hg q).2.1 h
    · exact absurd (hgP q hqP h) hgq
  have hLP : ∀ q ∈ P.filter (fun q => g q ∉ P), q ∈ P := fun q hq => (Finset.mem_filter.mp hq).1
  have hsplit := Finset.prod_filter_mul_prod_filter_not (P.filter (fun q => g q ∉ P))
    (fun q => (q + 1) / 2 ^ (q + 1).factorization 2 ≠ 1) β
  have hs0 : (0 : ℚ) ≤ (N.card : ℚ) := Nat.cast_nonneg _
  have hzleaves : ∏ q ∈ (P.filter (fun q => g q ∉ P)).filter
        (fun q => (q + 1) / 2 ^ (q + 1).factorization 2 ≠ 1), β q ≤
      1 / (1 - D) := by
    refine hD _ (fun q hq => hLP q (Finset.mem_filter.mp hq).1) (fun q hq => ?_)
    obtain ⟨hqL, hne⟩ := Finset.mem_filter.mp hq
    have hqP := hP q (hLP q hqL)
    have h2 : 2 ∣ q + 1 := by
      rcases hqP.1.eq_two_or_odd with h | h
      · exact absurd h hqP.2
      · omega
    have hn3 : ¬ 3 ∣ q + 1 := fun h3 => by
      have := T3 q (hLP q hqL) h3
      have h3N := hleaf q hqL 3 (by norm_num) (by norm_num) h3
      have := hNb 3 h3N
      omega
    have hq3 : ¬ 3 ∣ q := fun h3 => by
      have hq3' : q = 3 := ((Nat.prime_dvd_prime_iff_eq (by norm_num) hqP.1).mp h3).symm
      apply hne
      subst hq3'
      have hd : (3 + 1) / 2 ^ (3 + 1).factorization 2 ∣ 4 := Nat.ordCompl_dvd (3 + 1) 2
      have hodd : ¬ 2 ∣ (3 + 1) / 2 ^ (3 + 1).factorization 2 :=
        Nat.not_dvd_ordCompl Nat.prime_two (by norm_num)
      have hle := Nat.le_of_dvd (by norm_num) hd
      generalize (3 + 1) / 2 ^ (3 + 1).factorization 2 = d at hd hodd hle
      interval_cases d <;> omega
    exact ⟨h2, by omega, hne, hleaf q hqL⟩
  have hmleaves : ∏ q ∈ (P.filter (fun q => g q ∉ P)).filter
        (fun q => ¬ (q + 1) / 2 ^ (q + 1).factorization 2 ≠ 1), β q ≤
      (β 3 * β 7 * β 31 * β 127) * (β 8191 * (32768 / 32767)) := by
    refine mersenne_bound11 β _ (fun q hq => (hP q (hLP q (Finset.mem_filter.mp hq).1)).1)
      (fun q hq => ?_)
      (fun q hq => ⟨hβpos q (hLP q (Finset.mem_filter.mp hq).1),
        (hB q (hLP q (Finset.mem_filter.mp hq).1)).2⟩) h1 h8
    obtain ⟨hqL, hzd⟩ := Finset.mem_filter.mp hq
    have h1' : (q + 1) / 2 ^ (q + 1).factorization 2 = 1 := not_not.mp hzd
    have hmul := Nat.ordProj_mul_ordCompl_eq_self (q + 1) 2
    rw [h1', mul_one] at hmul
    exact ⟨(q + 1).factorization 2, hmul.symm⟩
  have hM0 : (0 : ℚ) ≤ (β 3 * β 7 * β 31 * β 127) * (β 8191 * (32768 / 32767)) := by
    obtain ⟨a, b, c, d⟩ := h1
    have h3 : (0 : ℚ) ≤ β 3 := by linarith
    have h7 : (0 : ℚ) ≤ β 7 := by linarith
    have h31 : (0 : ℚ) ≤ β 31 := by linarith
    have h127 : (0 : ℚ) ≤ β 127 := by linarith
    have h8' : (0 : ℚ) ≤ β 8191 := by linarith
    positivity
  have hNL0 : (0 : ℚ) ≤ 1 / (1 - D) := div_nonneg zero_le_one (by linarith)
  have hprodL : ∏ q ∈ P.filter (fun q => g q ∉ P), β q ≤
      (1 / (1 - D)) *
        ((β 3 * β 7 * β 31 * β 127) * (β 8191 * (32768 / 32767))) := by
    rw [← hsplit]
    refine mul_le_mul hzleaves hmleaves ?_ hNL0
    exact Finset.prod_nonneg fun q hq =>
      (hβpos q (hLP q (Finset.mem_filter.mp hq).1)).le
  have hKq : (0 : ℚ) < K := by exact_mod_cast hK0
  have hEq : (1 + 1 / (2 : ℚ) ^ m) * ((K' : ℚ) / K) * ∏ p ∈ P, (1 + 1 / (p : ℚ)) = 2 := by
    have hY : (0 : ℚ) < ∏ p ∈ P, (p : ℚ) :=
      Finset.prod_pos fun p hp => by exact_mod_cast hpos p hp
    have hcast : ((2 : ℚ) ^ m + 1) * K' * ∏ p ∈ P, ((p : ℚ) + 1) =
        2 ^ (m + 1) * K * ∏ p ∈ P, (p : ℚ) := by
      have h := congrArg (Nat.cast : ℕ → ℚ) E
      push_cast at h
      exact h
    have e : ∏ p ∈ P, (1 + 1 / (p : ℚ)) = (∏ p ∈ P, ((p : ℚ) + 1)) / ∏ p ∈ P, (p : ℚ) := by
      rw [← Finset.prod_div_distrib]
      refine Finset.prod_congr rfl fun p hp => ?_
      have : (0 : ℚ) < p := by exact_mod_cast hpos p hp
      field_simp
    have h2 : (0 : ℚ) < (2 : ℚ) ^ m := by positivity
    rw [e]
    field_simp
    rw [pow_succ] at hcast
    linarith
  have hT : 1 + 1 / (2 : ℚ) ^ m ≤ 1048577 / 1048576 := by
    have h2 : (2 : ℚ) ^ 20 ≤ (2 : ℚ) ^ m := pow_le_pow_right₀ (by norm_num) hm
    have : 1 / (2 : ℚ) ^ m ≤ 1 / (2 : ℚ) ^ 20 := one_div_le_one_div_of_le (by positivity) h2
    norm_num at this ⊢
    linarith
  have hKr0 : (0 : ℚ) ≤ (K' : ℚ) / K := div_nonneg (Nat.cast_nonneg _) hKq.le
  have hA : (1 + 1 / (2 : ℚ) ^ m) * ((K' : ℚ) / K) ≤ 1048577 / 1048576 * (1 + 1 / (2097 * 2100)) :=
    mul_le_mul hT hKr hKr0 (by norm_num)
  have hC := mul_le_mul hA (hpath.trans hprodL)
    (Finset.prod_nonneg fun p _ => by positivity) (by norm_num)
  have e2 : 1048577 / 1048576 * (1 + 1 / (2097 * 2100)) *
      ((1 / (1 - D)) *
        ((β 3 * β 7 * β 31 * β 127) * (β 8191 * (32768 / 32767)))) =
      1048577 / 1048576 * (β 3 * β 7 * β 31 * β 127) * (β 8191 * (32768 / 32767)) *
      ((1 + 1 / (2097 * 2100)) * (1 / (1 - D))) := by ring
  rw [hEq, e2] at hC
  linarith


end Erdos1052.WeightedFiber

open scoped BigOperators

namespace Erdos1052.WeightedFiber

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1 hiding H1 H2
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1 hiding H1 H2 H3
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1.Erdos1052C7
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1.Erdos1052C11
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1.Erdos1052C16
open Erdos1052.TerminalBounds

theorem node_out_weights {m K K' : ℕ} {N P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (hN : ∀ z ∈ N, z.Prime ∧ 128 ≤ z ∧ N.card + 3 ≤ z)
    (hK : ∀ c : ℕ, c.Prime → c ∣ K → c ∈ N)
    (hKr : (K' : ℚ) / K ≤ 1 + 1 / (2097 * 2100)) (hKK1 : K ≤ K')
    (hNz : ∀ z ∈ N, 3151 ≤ z)
    (E : (2 ^ m + 1) * K' * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * K * ∏ p ∈ P, p) (hm : 20 ≤ m)
    (T3 : ∀ p ∈ P, 3 ∣ p + 1 → p = 5) (T5 : ∀ p ∈ P, 5 ∣ p + 1 → p = 19)
    (hcat : ∀ q ∈ P, q < 1899 →
      q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31 ∨ q = 223 ∨ q = 991 ∨ q = 1783)
    (m3 : 3 ∈ P) (m5 : 5 ∈ P) (m7 : 7 ∈ P) (m19 : 19 ∈ P) (m31 : 31 ∈ P)
    (h223 : 223 ∈ P) (h991 : 991 ∈ P) (h1783 : 1783 ∈ P) (h607 : 607 ∉ P) (h7927 : 7927 ∉ P) :
    ∃ β : ℕ → ℚ,
      (∀ p ∈ P, 1 + 1 / (p : ℚ) ≤ β p ∧ β p ≤ ((p : ℚ) + 1) / ((p : ℚ) - 1)) ∧
      (∀ p ∈ P, ∀ c ∈ P, c ∣ p + 1 →
        (∀ r : ℕ, r.Prime → r ≠ 2 → r ∉ N → r ∣ p + 1 → c ≤ r) →
        β c ≠ ((c : ℚ) + 1) / ((c : ℚ) - 1) → (1 + 1 / (c : ℚ)) * β p ≤ β c) ∧
      (1 ≤ β 3 ∧ 1 ≤ β 7 ∧ 1 ≤ β 31 ∧ 1 ≤ β 127) ∧ 1 ≤ β 8191 ∧
      1048577 / 1048576 * (β 3 * β 7 * β 31 * β 127) * (β 8191 * (32768 / 32767)) *
        ((1 + 1 / (2097 * 2100)) * (1 / (1 - 49 / 200000))) < 2 := by
  have hNb : ∀ z ∈ N, 2100 ≤ z := fun z hz => (by decide : 2100 ≤ 3151).trans (hNz z hz)
  have hs : ∀ q ∈ P, q < 152 → q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31 := by
    intro q hq hlt
    have hcl := hcat q hq (by omega)
    omega
  obtain ⟨S1, S5, S2, S3, S4a, S4b, S6, S7⟩ := facts hP hK E
  have h127 : 127 ∉ P := fun h => by
    have := hs 127 h (by norm_num)
    omega
  have T7 : ∀ p ∈ P, 7 ∣ p + 1 → p = 223 := fun p hp hd =>
    S2 7 (by norm_num) (by norm_num) (big_notMem hNb (by norm_num)) p hp 223 h223 hd (by norm_num)
  have T31 : ∀ p ∈ P, 31 ∣ p + 1 → p = 991 := fun p hp hd =>
    S2 31 (by norm_num) (by norm_num) (big_notMem hNb (by norm_num)) p hp 991 h991 hd (by norm_num)
  have T223 : ∀ p ∈ P, 223 ∣ p + 1 → p = 1783 := fun p hp hd =>
    S2 223 (by norm_num) (by norm_num) (big_notMem hNb (by norm_num)) p hp 1783 h1783 hd (by norm_num)
  have hA : ({3, 5, 7, 19, 31, 223, 991, 1783} : Finset ℕ) ⊆ P := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact m3
    · exact m5
    · exact m7
    · exact m19
    · exact m31
    · exact h223
    · exact h991
    · exact h1783
  have gap : ∀ q ∈ P, q ≠ 3 → q ≠ 5 → q ≠ 7 → q ≠ 19 → q ≠ 31 → q ≠ 223 → 920 ≤ q := by
    intro q hq e3 e5 e7 e19 e31 e223
    by_cases e991 : q = 991
    · omega
    by_cases e1783 : q = 1783
    · omega
    have hqA : q ∉ ({3, 5, 7, 19, 31, 223, 991, 1783} : Finset ℕ) := by
      simp only [Finset.mem_insert, Finset.mem_singleton]
      tauto
    have h := S_abund hP (K_pos hN hK) hKK1 E (Finset.insert_subset hq hA)
    rw [Finset.prod_insert hqA, Finset.prod_insert hqA] at h
    have e1 : ∏ p ∈ ({3, 5, 7, 19, 31, 223, 991, 1783} : Finset ℕ), (p + 1) = 48711975567360 := by decide
    have e2 : ∏ p ∈ ({3, 5, 7, 19, 31, 223, 991, 1783} : Finset ℕ), p = 24368817447555 := by decide
    rw [e1, e2] at h
    omega
  -- an odd prime factor r of p + 1 (p ∈ P): either r ∈ N (so r ≥ 2100) or r ∈ P
  have fac : ∀ p ∈ P, ∀ r : ℕ, r.Prime → r ≠ 2 → r ∣ p + 1 →
      2100 ≤ r ∨ (r ∉ N ∧ (r = 3 ∨ r = 5 ∨ r = 7 ∨ r = 19 ∨ r = 31 ∨ r = 223 ∨ 920 ≤ r)) := by
    intro p hp r hr hr2 hrd
    by_cases hrN : r ∈ N
    · exact Or.inl (hNb r hrN)
    · right
      refine ⟨hrN, ?_⟩
      have hrP := S1 r hr hr2 hrN p hp hrd
      by_cases e3 : r = 3
      · exact Or.inl e3
      by_cases e5 : r = 5
      · exact Or.inr (Or.inl e5)
      by_cases e7 : r = 7
      · exact Or.inr (Or.inr (Or.inl e7))
      by_cases e19 : r = 19
      · exact Or.inr (Or.inr (Or.inr (Or.inl e19)))
      by_cases e31 : r = 31
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl e31))))
      by_cases e223 : r = 223
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl e223)))))
      exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (gap r hrP e3 e5 e7 e19 e31 e223))))))
  obtain ⟨β, hβ⟩ : ∃ β : ℕ → ℚ, ∀ p : ℕ, β p =
      if p = 3 then 4 / 3 * (6 / 5 * (20 / 19 * (37658 / 37656))) else
      if p = 5 then 6 / 5 * (20 / 19 * (37658 / 37656)) else
      if p = 19 then 20 / 19 * (37658 / 37656) else
      if p = 7 then 8 / 7 * (224 / 223 * (1784 / 1783 * (228224 / 228222))) else
      if p = 223 then 224 / 223 * (1784 / 1783 * (228224 / 228222)) else
      if p = 1783 then 1784 / 1783 * (228224 / 228222) else
      if p = 31 then 32 / 31 * (992 / 991 * (2029568 / 2029566)) else
      if p = 991 then 992 / 991 * (2029568 / 2029566) else
      if p = 8191 then 8192 / 8191 * (16382 / 16381 * (1048384 / 1048382)) else
      if p = 16381 then 16382 / 16381 * (1048384 / 1048382) else
      if p = 127 then 1 else
      ((p : ℚ) + 1) / ((p : ℚ) - 1) := ⟨_, fun _ => rfl⟩
  have b3 : β 3 = 4 / 3 * (6 / 5 * (20 / 19 * (37658 / 37656))) := by rw [hβ]; norm_num
  have b5 : β 5 = 6 / 5 * (20 / 19 * (37658 / 37656)) := by rw [hβ]; norm_num
  have b19 : β 19 = 20 / 19 * (37658 / 37656) := by rw [hβ]; norm_num
  have b7 : β 7 = 8 / 7 * (224 / 223 * (1784 / 1783 * (228224 / 228222))) := by rw [hβ]; norm_num
  have b223 : β 223 = 224 / 223 * (1784 / 1783 * (228224 / 228222)) := by rw [hβ]; norm_num
  have b1783 : β 1783 = 1784 / 1783 * (228224 / 228222) := by rw [hβ]; norm_num
  have b31 : β 31 = 32 / 31 * (992 / 991 * (2029568 / 2029566)) := by rw [hβ]; norm_num
  have b991 : β 991 = 992 / 991 * (2029568 / 2029566) := by rw [hβ]; norm_num
  have b8191 : β 8191 = 8192 / 8191 * (16382 / 16381 * (1048384 / 1048382)) := by rw [hβ]; norm_num
  have b16381 : β 16381 = 16382 / 16381 * (1048384 / 1048382) := by rw [hβ]; norm_num
  have b127 : β 127 = 1 := by rw [hβ]; norm_num
  have bd : ∀ c : ℕ, c ≠ 3 → c ≠ 5 → c ≠ 19 → c ≠ 7 → c ≠ 223 → c ≠ 1783 → c ≠ 31 → c ≠ 991 → c ≠ 8191 → c ≠ 16381 → c ≠ 127 →
      β c = ((c : ℚ) + 1) / ((c : ℚ) - 1) :=
    fun c e3 e5 e19 e7 e223 e1783 e31 e991 e8191 e16381 e127 => by
      rw [hβ, if_neg e3, if_neg e5, if_neg e19, if_neg e7, if_neg e223, if_neg e1783, if_neg e31, if_neg e991, if_neg e8191, if_neg e16381, if_neg e127]
  have hB : ∀ p ∈ P, 1 + 1 / (p : ℚ) ≤ β p ∧ β p ≤ ((p : ℚ) + 1) / ((p : ℚ) - 1) := by
    intro p hp
    by_cases e3 : p = 3
    · subst e3; rw [b3]; norm_num
    by_cases e5 : p = 5
    · subst e5; rw [b5]; norm_num
    by_cases e19 : p = 19
    · subst e19; rw [b19]; norm_num
    by_cases e7 : p = 7
    · subst e7; rw [b7]; norm_num
    by_cases e223 : p = 223
    · subst e223; rw [b223]; norm_num
    by_cases e1783 : p = 1783
    · subst e1783; rw [b1783]; norm_num
    by_cases e31 : p = 31
    · subst e31; rw [b31]; norm_num
    by_cases e991 : p = 991
    · subst e991; rw [b991]; norm_num
    by_cases e8191 : p = 8191
    · subst e8191; rw [b8191]; norm_num
    by_cases e16381 : p = 16381
    · subst e16381; rw [b16381]; norm_num
    by_cases e127 : p = 127
    · subst e127; exact absurd hp h127
    rw [bd p e3 e5 e19 e7 e223 e1783 e31 e991 e8191 e16381 e127]; exact ⟨one_add_le_B (hP p hp).1.two_le, le_refl _⟩
  -- every odd prime factor of p + 1 that is not in N is at least c, and the ones in N are ≥ 2100
  have hmin2100 : ∀ p ∈ P, ∀ c : ℕ, 2100 ≤ c →
      (∀ c' : ℕ, c'.Prime → c' ≠ 2 → c' ∉ N → c' ∣ p + 1 → c ≤ c') →
      ∀ r : ℕ, r.Prime → r ≠ 2 → r ∣ p + 1 → 2100 ≤ r := fun p _ c hc hmin r hr hr2 hrd =>
    if hrN : r ∈ N then hNb r hrN else le_trans hc (hmin r hr hr2 hrN hrd)
  refine ⟨β, hB, ?_, ?_, ?_, ?_⟩
  · intro p hp c hc hd hmin hne
    by_cases e3 : c = 3
    · subst e3
      obtain rfl : p = 5 := T3 p hp hd
      rw [b3, b5]; norm_num
    by_cases e5 : c = 5
    · subst e5
      obtain rfl : p = 19 := T5 p hp hd
      rw [b5, b19]; norm_num
    by_cases e19 : c = 19
    · subst e19
      have hge : 37657 ≤ p := parent_floor (hP p hp).1 (hP p hp).2
        (by decide : Nat.Coprime 2 19) hd
        (S4b 19 (by norm_num) (by norm_num) (big_notMem hNb (by norm_num)) p hp)
        (by decide : 37657 + 1 ≤ 2 * 19 * 991) (fun r hr hr2 hr19 hrd => by
          by_cases hrN : r ∈ N
          · exact (by decide : 991 ≤ 3151).trans (hNz r hrN)
          have hrP := S1 r hr hr2 hrN p hp hrd
          have hrmin := hmin r hr hr2 hrN hrd
          by_contra hlt
          rcases hcat r hrP (by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> try omega
          · have he := T31 p hp hrd
            norm_num [he] at hd
          · have he := T223 p hp hrd
            norm_num [he] at hd
        ) (fun e he => (by decide : 37657 ≤ 67753).trans
          (pure_parent_19 (hP p hp).1
            (fun heq => by have hc := hcat p hp (by omega); omega)
            (fun heq => by have hc := hcat p hp (by omega); omega)
            (fun heq => h607 (heq ▸ hp)) he))
      rw [b19]
      exact step_ge (t := 37657) (by norm_num) hge (hB p hp).2 (by norm_num)
    by_cases e7 : c = 7
    · subst e7
      obtain rfl : p = 223 := T7 p hp hd
      rw [b7, b223]; norm_num
    by_cases e223 : c = 223
    · subst e223
      obtain rfl : p = 1783 := T223 p hp hd
      rw [b223, b1783]; norm_num
    by_cases e1783 : c = 1783
    · subst e1783
      have hge : 228223 ≤ p := T1783w (hP p hp).1 hd
        (S4b 1783 (by norm_num) (by norm_num) (big_notMem hNb (by norm_num)) p hp)
        (fun r hr hr2 hrd => if hrN : r ∈ N then by have := hNb r hrN; omega
          else hmin r hr hr2 hrN hrd)
      rw [b1783]
      exact step_ge (t := 228223) (by norm_num) hge (hB p hp).2 (by norm_num)
    by_cases e31 : c = 31
    · subst e31
      obtain rfl : p = 991 := T31 p hp hd
      rw [b31, b991]; norm_num
    by_cases e991 : c = 991
    · subst e991
      have hge : 2029567 ≤ p := parent_floor (hP p hp).1 (hP p hp).2
        (by decide : Nat.Coprime 2 991) hd
        (S4b 991 (by norm_num) (by norm_num) (big_notMem hNb (by norm_num)) p hp)
        (by decide : 2029567 + 1 ≤ 2 * 991 * 1783) (fun r hr hr2 hr991 hrd => by
          by_cases hrN : r ∈ N
          · exact (by decide : 1783 ≤ 3151).trans (hNz r hrN)
          have hrP := S1 r hr hr2 hrN p hp hrd
          have hrmin := hmin r hr hr2 hrN hrd
          by_contra hlt
          have hc := hcat r hrP (by omega)
          omega) (fun e he => pure_parent_991 (hP p hp).1 (fun h => h7927 (h ▸ hp)) he)
      rw [b991]
      exact step_ge (t := 2029567) (by norm_num) hge (hB p hp).2 (by norm_num)
    by_cases e8191 : c = 8191
    · subst e8191
      rcases T8191z (hP p hp).1 hd (hmin2100 p hp 8191 (by norm_num) hmin) with rfl | rfl | hge
      · rw [b8191, b16381]; norm_num
      · rw [b8191, bd 262111 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
        norm_num
      · rw [b8191]
        exact step_ge (t := 524223) (by norm_num) hge (hB p hp).2 (by norm_num)
    by_cases e16381 : c = 16381
    · subst e16381
      have hge : 1048383 ≤ p := T16381z (hP p hp).1 hd (hmin2100 p hp 16381 (by norm_num) hmin)
      rw [b16381]
      exact step_ge (t := 1048383) (by norm_num) hge (hB p hp).2 (by norm_num)
    by_cases e127 : c = 127
    · subst e127
      exact absurd hc h127
    exact absurd (bd c e3 e5 e19 e7 e223 e1783 e31 e991 e8191 e16381 e127) hne
  · rw [b3, b7, b31, b127]; norm_num
  · rw [b8191]; norm_num
  · rw [b3, b7, b31, b127, b8191]; norm_num

end Erdos1052.WeightedFiber

open scoped BigOperators

namespace Erdos1052.WeightedFiber

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1 hiding H1 H2
open Erdos1052.PathEnvelope
open Erdos1052.FourthCertificate hiding generic

theorem node_out_fourth {m K K' q : ℕ} {N P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (hN : ∀ z ∈ N, z.Prime ∧ 128 ≤ z ∧ N.card + 3 ≤ z)
    (hshape : N = {q, 65537, 414721, 44479210368001})
    (hlo : 3931 ≤ q) (hqF : q ≠ 65537) (hqM : q ≠ 414721) (hqL : q ≠ 44479210368001)
    (hK : ∀ c : ℕ, c.Prime → c ∣ K → c ∈ N)
    (hKr : (K' : ℚ) / K ≤ 1 + 1 / (2097 * 2100)) (hKK1 : K ≤ K')
    (E : (2 ^ m + 1) * K' * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * K * ∏ p ∈ P, p)
    (hm : 20 ≤ m)
    (T3 : ∀ p ∈ P, 3 ∣ p + 1 → p = 5) (T5 : ∀ p ∈ P, 5 ∣ p + 1 → p = 19)
    (hcat : ∀ q ∈ P, q < 1899 →
      q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31 ∨ q = 223 ∨ q = 991 ∨ q = 1783)
    (m3 : 3 ∈ P) (m5 : 5 ∈ P) (m7 : 7 ∈ P) (m19 : 19 ∈ P) (m31 : 31 ∈ P)
    (h223 : 223 ∈ P) (h991 : 991 ∈ P) (h1783 : 1783 ∈ P) (h607 : 607 ∉ P) (h7927 : 7927 ∉ P) :
    False := by
  have hNge (p : ℕ) (hp : p ∈ N) : 3931 ≤ p := by
    simp only [hshape, Finset.mem_insert, Finset.mem_singleton] at hp
    omega
  obtain ⟨β, hb, hs, hm0, h8191, hfin⟩ := node_out_weights hP hN hK hKr hKK1
    (fun p hp => (by decide : 3151 ≤ 3931).trans (hNge p hp))
    E hm T3 T5 hcat m3 m5 m7 m19 m31 h223 h991 h1783 h607 h7927
  let γ := capped β
  have hg (p : ℕ) (hp : p ∈ P) : 1 + 1 / (p : ℚ) ≤ γ p ∧ γ p ≤ generic p :=
    capped_bounds β (hP p hp).1.two_le (hb p hp)
  have gsmall : γ 3 = β 3 ∧ γ 7 = β 7 ∧ γ 31 = β 31 ∧ γ 127 = β 127 := by
    norm_num [γ, capped]
  have g8191 : 1 ≤ γ 8191 := by
    have hl := (weight_bounds child_size cutoff_size 2 (by decide : 2 ≤ 8191)).1
    have h1 : (1 : ℚ) ≤ 1 + 1 / 8191 := by norm_num
    dsimp [γ]
    rw [capped, if_pos (by decide), le_min_iff, path_eq]
    exact ⟨h8191, h1.trans hl⟩
  refine masterWeighted hP hN hK hKr
    (fun p hp => (by decide : 2100 ≤ 3931).trans (hNge p hp))
    (49 / 200000) (by norm_num) E hm T3 γ ?_ hg ?_ ?_ g8191 ?_
  · intro L hLP hL
    refine fourth_leaves hlo N L hshape hqF hqM hqL
      (fun p hp => (hN p hp).1) (fun p hp => (hP p (hLP hp)).1) hL γ ?_ ?_
    · intro p hp
      have hg' := hg p (hLP hp)
      exact ⟨(by positivity : 0 ≤ 1 + 1 / (p : ℚ)).trans hg'.1, hg'.2⟩
    · intro p _ hpg
      simp [γ, capped, hpg]
  · intro p hp c hc hd hmin _
    have hold : (1 + 1 / (c : ℚ)) * β p ≤ β c := by
      by_cases he : β c = generic c
      · rw [he]
        exact (mul_le_mul_of_nonneg_left (hb p hp).2 (by positivity)).trans
          (B_step (hP c hc).1.two_le (two_mul_le (hP c hc).1 (hP c hc).2 (hP p hp).1 (hP p hp).2 hd))
      · exact hs p hp c hc hd hmin he
    exact capped_step (hP p hp).1 (hP p hp).2 (hP c hc).1 (hP c hc).2 hd hold
      (T3 p hp) (T3 c hc) (fun hcge r hr hr2 hrd => by
        by_cases hrN : r ∈ N
        · exact hNge r hrN
        · exact hcge.trans (hmin r hr hr2 hrN hrd))
  · rcases gsmall with ⟨a,b,c,d⟩
    simpa only [a,b,c,d] using hm0
  · rcases gsmall with ⟨a,b,c,d⟩
    rw [a,b,c,d]
    have hbase : (0 : ℚ) ≤ 1048577 / 1048576 * (β 3 * β 7 * β 31 * β 127) := by
      obtain ⟨h3,h7,h31,h127⟩ := hm0
      exact mul_nonneg (by norm_num) (mul_nonneg
        (mul_nonneg (mul_nonneg (by linarith) (by linarith)) (by linarith)) (by linarith))
    exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
        (capped_le β 8191) (by norm_num)) hbase) (by norm_num)) hfin


end Erdos1052.WeightedFiber

open scoped BigOperators

namespace Erdos1052.TerminalBounds
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1 hiding H1 H2
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1 hiding H1 H2 H3
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1.Erdos1052C7
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1.Erdos1052C9
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1.Erdos1052C11
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1.Erdos1052C16

open Erdos1052.WeightedFiber

theorem fourth_interval {q : ℕ} (hq : 7 ≤ q)
    (hcap : (((65537 : ℚ) + 1) / (65537 - 6)) * (((414721 : ℚ) + 1) / (414721 - 6)) *
      (((44479210368001 : ℚ) + 1) / (44479210368001 - 6)) *
      (((q : ℚ) + 1) / ((q : ℚ) - 6)) ≤ 2101 / 2097)
    (hfloor : 2501 / 2500 < (1 + 5 / (65537 : ℚ)) * (1 + 5 / (414721 : ℚ)) *
      (1 + 5 / (44479210368001 : ℚ)) * (1 + 5 / (q : ℚ))) :
    3931 ≤ q ∧ q ≤ 16045 := by
  have h7 : (7 : ℚ) ≤ q := by exact_mod_cast hq
  have h0 : (0 : ℚ) < q := by linarith
  have hden : 0 < (q : ℚ) - 6 := by linarith
  have hcap' := mul_le_mul_of_nonneg_right hcap hden.le
  rw [mul_assoc, div_mul_cancel₀ _ hden.ne'] at hcap'
  have hfloor' := mul_lt_mul_of_pos_right hfloor h0
  have hm : (1 + 5 / (q : ℚ)) * (q : ℚ) = (q : ℚ) + 5 := by
    rw [add_mul, one_mul, div_mul_cancel₀ _ h0.ne']
  have hr : (1 + 5 / (65537 : ℚ)) * (1 + 5 / (414721 : ℚ)) *
      (1 + 5 / (44479210368001 : ℚ)) * (1 + 5 / (q : ℚ)) * (q : ℚ) =
      (1 + 5 / (65537 : ℚ)) * (1 + 5 / (414721 : ℚ)) *
      (1 + 5 / (44479210368001 : ℚ)) * ((q : ℚ) + 5) := by
    rw [mul_assoc, hm]
  rw [hr] at hfloor'
  norm_num at hcap' hfloor'
  have hlow : (3930 : ℚ) < q := by linarith
  have hhigh : (q : ℚ) < 16046 := by linarith
  have hlo : 3930 < q := by exact_mod_cast hlow
  have hhi : q < 16046 := by exact_mod_cast hhigh
  omega

theorem four_impossible_of_not_simple
    {n : ℕ} {S : Finset ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n)
    (hadm1 : ∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z)
    (hadm2 : ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097)
    (hcard : S.card = 4) (hF : 65537 ^ 2 ∣ n) (hM : 414721 ^ 2 ∣ n)
    (ha32 : padicValNat 2 n % 32 = 16) (ha5 : 5 ∣ padicValNat 2 n)
    (hthick : 2501 / 2500 < ∏ z ∈ S, (1 + 5 / (z : ℚ)))
    (hout : ¬ 7927 ∣ n ∨ 7927 ∈ S)
    (h3 : 3 ∣ n) (h5 : 5 ∣ n) (h7 : 7 ∣ n) (h19 : 19 ∣ n) (h31 : 31 ∣ n)
    (h223 : 223 ∣ n) (h991 : 991 ∣ n) (h1783 : 1783 ∣ n)
    (hm : 48 ≤ padicValNat 2 n)
    (hsmall : ∀ q, q.Prime → q ∣ n → q < 1899 →
      q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31 ∨ q = 223 ∨ q = 991 ∨ q = 1783) :
    False := by
  have h2 : 2 ∣ n := dvd_of_one_le_padicValNat (p := 2) (n := n)
    ((by decide : 1 ≤ 48).trans hm)
  have hNS : ∀ z ∈ S, z.Prime ∧ 128 ≤ z ∧ S.card + 3 ≤ z :=
    fun z hz => ⟨((hS z).mp hz).1, hadm1 z hz⟩
  have hNb := adm_ge_2100 hNS hadm2
  have hY := adm_hY hNS hadm2
  obtain ⟨K, K', P, hP, hK, hKK1, hKr0, E, hmem⟩ := setup7 h hS h2
  have hKr : (K' : ℚ) / K ≤ 1 + 1 / (2097 * 2100) :=
    hKr0.trans (kk_bound subset_rfl hNb hY)
  obtain ⟨_, _, S2, _, _, _, _, _⟩ := facts hP hK E
  have mem (q : ℕ) (hq : q.Prime) (hqn : q ∣ n) (hlt : q < 2100) (hq2 : q ≠ 2) : q ∈ P :=
    (hmem q).mpr ⟨hq, hq2, hqn, big_notMem hNb hlt⟩
  have m3 := mem 3 (by norm_num) h3 (by norm_num) (by norm_num)
  have m5 := mem 5 (by norm_num) h5 (by norm_num) (by norm_num)
  have m7 := mem 7 (by norm_num) h7 (by norm_num) (by norm_num)
  have m19 := mem 19 (by norm_num) h19 (by norm_num) (by norm_num)
  have m31 := mem 31 (by norm_num) h31 (by norm_num) (by norm_num)
  have m223 := mem 223 (by norm_num) h223 (by norm_num) (by norm_num)
  have m991 := mem 991 (by norm_num) h991 (by norm_num) (by norm_num)
  have m1783 := mem 1783 (by norm_num) h1783 (by norm_num) (by norm_num)
  have T3 : ∀ p ∈ P, 3 ∣ p + 1 → p = 5 := fun p hp hd =>
    S2 3 (by norm_num) (by norm_num) (big_notMem hNb (by norm_num)) p hp 5 m5 hd (by norm_num)
  have T5 : ∀ p ∈ P, 5 ∣ p + 1 → p = 19 := fun p hp hd =>
    S2 5 (by norm_num) (by norm_num) (big_notMem hNb (by norm_num)) p hp 19 m19 hd (by norm_num)
  have hcat : ∀ q ∈ P, q < 1899 →
      q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31 ∨ q = 223 ∨ q = 991 ∨ q = 1783 := by
    intro q hq hlt
    obtain ⟨hqp, hq2, hqn, _⟩ := (hmem q).mp hq
    exact (hsmall q hqp hqn hlt).resolve_left hq2
  have n607 : 607 ∉ P := by
    intro hx
    obtain ⟨hp, _, hd, _⟩ := (hmem 607).mp hx
    have hc := hsmall 607 hp hd (by norm_num)
    norm_num at hc
  have n7927 : 7927 ∉ P := by
    intro hp
    have hx := (hmem 7927).mp hp
    rcases hout with hn | hn
    · exact hn hx.2.2.1
    · exact hx.2.2.2 hn
  have h61 : ¬ 61 ∣ n := by
    intro h61
    have hh := hsmall 61 (by norm_num) h61 (by decide)
    norm_num at hh
  have hL := force_large_prime h hS hadm1 hadm2 ha32 ha5 h61
  have hFmem := (hS 65537).mpr
    ⟨OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R2.prime_65537, by decide, hF⟩
  have hMmem := (hS 414721).mpr
    ⟨OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R2.prime_414721, by decide, hM⟩
  let fixed : Finset ℕ := {65537, 414721, 44479210368001}
  have hfixed : fixed ⊆ S := by
    intro p hp
    simp only [fixed, Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl | rfl <;> assumption
  have hfixed3 : fixed.card = 3 := by decide
  have hex : (S \ fixed).card = 1 := by rw [Finset.card_sdiff_of_subset hfixed, hcard, hfixed3]
  obtain ⟨q, hq⟩ := Finset.card_eq_one.mp hex
  have hqd : q ∈ S \ fixed := by rw [hq]; simp
  obtain ⟨hqs, hqnot⟩ := Finset.mem_sdiff.mp hqd
  have hshape : S = {q, 65537, 414721, 44479210368001} := by
    have hu := Finset.sdiff_union_of_subset hfixed
    rw [hq, Finset.singleton_union] at hu
    exact hu.symm
  have hne : q ∉ ({65537, 414721, 44479210368001} : Finset ℕ) := hqnot
  have h1 : 65537 ∉ ({414721, 44479210368001} : Finset ℕ) := by decide
  have h2 : 414721 ∉ ({44479210368001} : Finset ℕ) := by decide
  have hq7 : 7 ≤ q := by have hh := (hadm1 q hqs).2; rwa [hcard] at hh
  have hc := hadm2
  rw [hcard, hshape, Finset.prod_insert hne, Finset.prod_insert h1, Finset.prod_insert h2,
    Finset.prod_singleton] at hc
  rw [hshape, Finset.prod_insert hne, Finset.prod_insert h1, Finset.prod_insert h2,
    Finset.prod_singleton] at hthick
  have ⟨hlo, _⟩ := fourth_interval hq7
    (by convert hc using 1 <;> ring)
    (by convert hthick using 1 <;> ring)
  exact node_out_fourth hP hNS hshape hlo
    (fun he => hqnot (by simp [fixed, he]))
    (fun he => hqnot (by simp [fixed, he]))
    (fun he => hqnot (by simp [fixed, he]))
    hK hKr hKK1 E ((by decide : 20 ≤ 48).trans hm) T3 T5 hcat
    m3 m5 m7 m19 m31 m223 m991 m1783 n607 n7927


end Erdos1052.TerminalBounds

namespace Erdos1052.HigherCertificate

open FourthCertificate

/-- Each pair gives an integer lower bound on scaled reciprocal cost and an
upper bound on the scaled leaf increment. -/
def pairs5 : List (ℕ × ℕ) :=
  [(33348, 8619), (33400, 16806), (33433, 17998), (33507, 39908),
   (41010, 46322), (43470, 49652), (44397, 52530), (55205, 64949),
   (61865, 65323), (63275, 72124), (65002, 76109), (80554, 78831),
   (84217, 84452), (91726, 92175), (95292, 99205), (96955, 119838),
   (122189, 129535), (135062, 156348), (146327, 175561), (202265, 192265)]

def pairs6 : List (ℕ × ℕ) :=
  [(33350, 8619), (33401, 16806), (33434, 17998), (33508, 39908),
   (41012, 46322), (43472, 49652), (44399, 52530), (55208, 64949),
   (61869, 65323), (63279, 72124), (65006, 76109), (80560, 78831),
   (84224, 84452), (91734, 92175), (95301, 99205), (96964, 119838),
   (122204, 129535), (135080, 156348), (146348, 175561)]

def scale : ℕ := 1000000000

/-- The integer ceiling of the uniform bound for all remaining large primes. -/
def tail (rem n : ℕ) : ℕ :=
  min ((n * (4 * scale) + 89995) / 89996)
    ((120000 * (rem + n) + 89995) / 89996)

def maxScore (pairs : List (ℕ × ℕ)) : ℕ → ℕ → ℕ
  | 0, _ => 0
  | n + 1, rem =>
    pairs.foldl (fun best (c,w) =>
      if c ≤ rem then max best (w + maxScore pairs n (rem - c)) else best) (tail rem (n + 1))

set_option maxRecDepth 100000 in
theorem maxScore5 : maxScore pairs5 2 220732 + 4106 = 255776 := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem maxScore6 : maxScore pairs6 3 194240 + 4106 = 244200 := by
  decide +kernel

end Erdos1052.HigherCertificate

open scoped BigOperators

namespace Erdos1052.HigherCertificate

theorem fold_bound {values : List (ℕ × ℕ)} {cap b : ℕ} (gain : ℕ → ℕ → ℕ) :
    b ≤ values.foldl (fun best (c,w) =>
      if c ≤ cap then max best (gain c w) else best) b := by
  induction values generalizing b with
  | nil => exact le_rfl
  | cons x xs ih =>
    simp only [List.foldl_cons]
    have h : b ≤ if x.1 ≤ cap then max b (gain x.1 x.2) else b := by
      split_ifs
      · exact le_max_left _ _
      · exact le_rfl
    exact h.trans ih

theorem fold_bound_of_mem {values : List (ℕ × ℕ)} {cap b c w : ℕ}
    (gain : ℕ → ℕ → ℕ) (hm : (c,w) ∈ values) (hc : c ≤ cap) :
    gain c w ≤ values.foldl (fun best (c,w) =>
      if c ≤ cap then max best (gain c w) else best) b := by
  induction values generalizing b with
  | nil => simp at hm
  | cons x xs ih =>
    rcases List.mem_cons.mp hm with rfl | hx
    · simp only [List.foldl_cons, if_pos hc]
      exact (le_max_right _ _).trans (fold_bound gain)
    · simp only [List.foldl_cons]
      exact ih hx

theorem tail_first (n : ℕ) :
    (n : ℚ) * (4 * scale) / 89996 ≤ ((n * (4 * scale) + 89995) / 89996 : ℕ) := by
  have h (z : ℕ) : z ≤ 89996 * ((z + 89995) / 89996) := by omega
  have h' := h (n * (4 * scale))
  apply (div_le_iff₀ (by norm_num : (0 : ℚ) < 89996)).2
  have hh : ((n * (4 * scale) : ℕ) : ℚ) ≤
      ((89996 * ((n * (4 * scale) + 89995) / 89996) : ℕ) : ℚ) := by exact_mod_cast h'
  push_cast at hh
  linarith

theorem tail_second (rem n : ℕ) :
    120000 * ((rem : ℚ) + n) / 89996 ≤
      ((120000 * (rem + n) + 89995) / 89996 : ℕ) := by
  have h : 120000 * (rem + n) ≤ 89996 * ((120000 * (rem + n) + 89995) / 89996) := by omega
  apply (div_le_iff₀ (by norm_num : (0 : ℚ) < 89996)).2
  have hh : ((120000 * (rem+n) : ℕ) : ℚ) ≤
      ((89996 * ((120000 * (rem+n) + 89995) / 89996) : ℕ) : ℚ) := by exact_mod_cast h
  push_cast at hh
  linarith

theorem optimize (pairs : List (ℕ × ℕ)) (C W : ℕ → ℚ) (A : Finset ℕ)
    (hCn : ∀ a, 0 ≤ C a) (n rem : ℕ) (hcard : A.card = n)
    (hcost : ∑ a ∈ A, C a < (rem : ℚ) + 1)
    (hpoint : ∀ a ∈ A,
      (W a ≤ 4 * scale / 89996 ∧ W a ≤ 120000 / 89996 * C a) ∨
      ∃ pair ∈ pairs, (pair.1 : ℚ) ≤ C a ∧ W a ≤ pair.2) :
    ∑ a ∈ A, W a ≤ maxScore pairs n rem := by
  classical
  induction n generalizing A rem with
  | zero =>
    rw [Finset.card_eq_zero.mp hcard]
    simp [maxScore]
  | succ n ih =>
    by_cases htail : ∀ a ∈ A, W a ≤ 4 * scale / 89996 ∧ W a ≤ 120000 / 89996 * C a
    · have hfirst := Finset.sum_le_sum (fun a ha => (htail a ha).1)
      rw [Finset.sum_const, nsmul_eq_mul, hcard] at hfirst
      have hsecond := Finset.sum_le_sum (fun a ha => (htail a ha).2)
      rw [← Finset.mul_sum] at hsecond
      have hr : (rem : ℚ) + 1 ≤ (rem : ℚ) + (n + 1 : ℕ) := by push_cast; linarith
      have hr' := (mul_le_mul_of_nonneg_left (hcost.le.trans hr)
        (by norm_num : (0 : ℚ) ≤ 120000 / 89996))
      change _ ≤ (↑(maxScore pairs (n + 1) rem) : ℚ)
      have ht : tail rem (n+1) ≤ maxScore pairs (n+1) rem :=
        fold_bound (fun c w => w + maxScore pairs n (rem - c))
      refine le_trans ?_ (show (tail rem (n+1) : ℚ) ≤ _ by exact_mod_cast ht)
      rw [tail, Nat.cast_min]
      apply le_min
      · have hh : (∑ a ∈ A, W a) ≤ ((n+1 : ℕ) : ℚ) * (4 * scale) / 89996 := by
          simpa only [div_eq_mul_inv, mul_assoc] using hfirst
        exact hh.trans (tail_first (n+1))
      · have hh : 120000 / 89996 * ((rem : ℚ) + (n+1 : ℕ)) ≤
            ((120000 * (rem + (n+1)) + 89995) / 89996 : ℕ) := by
          simpa only [div_eq_mul_inv, mul_assoc, mul_left_comm, mul_comm] using tail_second rem (n+1)
        exact hsecond.trans (hr'.trans hh)
    · obtain ⟨a, hbad⟩ := not_forall.mp htail
      obtain ⟨ha, hnot⟩ := Classical.not_imp.mp hbad
      obtain ⟨⟨c,w⟩, hm, hc, hw⟩ := (hpoint a ha).resolve_left hnot
      have hErase := Finset.sum_erase_add A C ha
      have hnonneg : 0 ≤ ∑ x ∈ A.erase a, C x := Finset.sum_nonneg (fun x _ => hCn x)
      have hcr : c ≤ rem := by
        have hlt : (c : ℚ) < (rem : ℚ) + 1 := by linarith
        have hh : c < rem + 1 := by exact_mod_cast hlt
        omega
      have hRem : ∑ x ∈ A.erase a, C x < ((rem - c : ℕ) : ℚ) + 1 := by
        rw [Nat.cast_sub hcr]
        linarith
      have hCard : (A.erase a).card = n := by
        rw [Finset.card_erase_of_mem ha, hcard]
        omega
      have hsmall := ih (A.erase a) (rem-c) hCard hRem
        (fun x hx => hpoint x (Finset.mem_of_mem_erase hx))
      have hW := Finset.sum_erase_add A W ha
      have hgain : ∑ x ∈ A, W x ≤ (w : ℚ) + maxScore pairs n (rem - c) := by
        linarith
      refine hgain.trans ?_
      exact_mod_cast (fold_bound_of_mem (b := tail rem (n+1))
        (fun c w => w + maxScore pairs n (rem-c)) hm hcr)


end Erdos1052.HigherCertificate

namespace Erdos1052.HigherCertificate

open FourthCertificate

def precision : ℕ := 100000000000000000000

def divUp (n d : ℕ) : ℕ := (n + d - 1) / d

theorem le_divUp_mul (n d : ℕ) (hd : 0 < d) : n ≤ divUp n d * d := by
  unfold divUp
  have h1 := Nat.div_add_mod (n + d - 1) d
  have h2 := Nat.mod_lt (n + d - 1) hd
  rw [Nat.mul_comm] at h1
  omega

theorem le_divUp (n d : ℕ) (hd : 0 < d) : (n : ℚ) / d ≤ divUp n d := by
  apply (div_le_iff₀ (by exact_mod_cast hd)).mpr
  exact_mod_cast le_divUp_mul n d hd

def roundedGeneric (p : ℕ) : ℕ := precision + divUp (2 * precision) (p-1)

def roundedPath : ℕ → ℕ → ℕ
  | 0, p => roundedGeneric p
  | depth + 1, p =>
    let candidates := [1, 3, 5, 7].map fun j => 2 ^ j * p - 1
    let bounds := (candidates.filter passesTrial).map (roundedPath depth)
    divUp ((p + 1) * bounds.foldl max (roundedGeneric (512 * p - 1))) p

def roundedProduct (l : List ℕ) : ℕ :=
  l.foldl (fun a b => divUp (a*b) precision) precision

def roundedLeaf (u : ℕ) : ℕ :=
  let evenStart := u % 3 != 1
  let powers := if evenStart then [2, 4, 6, 8, 10] else [1, 3, 5, 7, 9]
  let cutoff : ℕ := (if evenStart then 4096 else 2048) * u
  let candidates := (powers.map fun j => 2 ^ j * u - 1).filter passesTrial
  divUp (3 * cutoff * roundedProduct (candidates.map (roundedPath 2))) (3 * cutoff - 8) -
    precision

theorem generic_round {p : ℕ} (hp : 2 ≤ p) :
    (precision : ℚ) * generic p ≤ roundedGeneric p := by
  have hdiv := le_divUp (2 * precision) (p-1) (by omega)
  have hq : (2 : ℚ) ≤ p := by exact_mod_cast hp
  have he : (precision : ℚ) * generic p = precision + (2 * (precision : ℚ)) / ((p : ℚ) - 1) := by
    unfold generic
    have hd : (p : ℚ) - 1 ≠ 0 := by linarith
    field_simp [hd]
    ring
  rw [he, roundedGeneric, Nat.cast_add]
  push_cast [Nat.cast_sub (by omega : 1 ≤ p)] at hdiv
  linarith

theorem fold_max_round (l : List ℕ) (f : ℕ → ℚ) (g : ℕ → ℕ) (a : ℚ) (b : ℕ)
    (hab : (precision : ℚ) * a ≤ b)
    (hf : ∀ p ∈ l, (precision : ℚ) * f p ≤ g p) :
    (precision : ℚ) * (l.map f).foldl max a ≤ (l.map g).foldl max b := by
  induction l generalizing a b with
  | nil => exact hab
  | cons p l ih =>
    simp only [List.map_cons, List.foldl_cons]
    apply ih
    · rw [Nat.cast_max, mul_max_of_nonneg _ _ (by positivity)]
      exact max_le_max hab (hf p (by simp))
    · exact fun q hq => hf q (List.mem_cons_of_mem _ hq)

theorem rounded_path (d : ℕ) {p : ℕ} (hp : 2 ≤ p) :
    (precision : ℚ) * pathWeight d p ≤ roundedPath d p := by
  induction d generalizing p with
  | zero => exact generic_round hp
  | succ d ih =>
    let L := (([1,3,5,7].map fun j => 2 ^ j * p - 1).filter passesTrial)
    let A := (L.map (pathWeight d)).foldl max (generic (512*p-1))
    let B := (L.map (roundedPath d)).foldl max (roundedGeneric (512*p-1))
    change (precision : ℚ) * ((1 + 1 / (p : ℚ)) * A) ≤ divUp ((p+1)*B) p
    have hB : (precision : ℚ) * A ≤ B :=
      fold_max_round L _ _ _ _ (generic_round (by omega)) (fun q hq => by
        obtain ⟨j, hj, rfl⟩ := List.mem_map.mp (List.mem_filter.mp hq).1
        have hj' : 1 ≤ j := by simp at hj; omega
        have hh := Nat.mul_le_mul_right p (Nat.pow_le_pow_right (by decide : 0 < 2) hj')
        exact ih (by omega))
    have hq : (0 : ℚ) < p := by exact_mod_cast (show 0 < p by omega)
    have hdiv := le_divUp ((p+1)*B) p (by omega)
    push_cast at hdiv
    have he : 1 + 1 / (p : ℚ) = ((p : ℚ) + 1) / p := by
      field_simp
    rw [he]
    calc
      _ = (((p : ℚ) + 1) / p) * ((precision : ℚ) * A) := by ring
      _ ≤ (((p : ℚ) + 1) / p) * (B : ℚ) :=
        mul_le_mul_of_nonneg_left hB (by positivity)
      _ ≤ _ := by
        rw [div_mul_eq_mul_div]
        exact hdiv

theorem rounded_product_aux (L : List ℕ) (f : ℕ → ℚ) (g : ℕ → ℕ) (a : ℚ) (b : ℕ)
    (ha : 0 ≤ a) (hab : (precision : ℚ) * a ≤ b)
    (hf : ∀ p ∈ L, 0 ≤ f p ∧ (precision : ℚ) * f p ≤ g p) :
    (precision : ℚ) * (a * (L.map f).prod) ≤
      (L.map g).foldl (fun a b => divUp (a*b) precision) b := by
  induction L generalizing a b with
  | nil => simpa using hab
  | cons p L ih =>
    simp only [List.map_cons, List.prod_cons, List.foldl_cons]
    rw [← mul_assoc a]
    obtain ⟨hfn,hfr⟩ := hf p (by simp)
    apply ih (a * f p) (divUp (b * g p) precision) (mul_nonneg ha hfn) _ (fun q hq => hf q (List.mem_cons_of_mem _ hq))
    have hdiv := le_divUp (b * g p) precision (by decide)
    push_cast at hdiv
    refine le_trans ?_ hdiv
    have hprec : 0 < (precision : ℚ) := by decide
    apply (le_div_iff₀ hprec).mpr
    calc
      _ = ((precision : ℚ) * a) * ((precision : ℚ) * f p) := by ring
      _ ≤ _ := mul_le_mul hab hfr (by positivity) (by positivity)

theorem rounded_leaf {u : ℕ} (hu : 2 ≤ u) :
    (precision : ℚ) * leafIncrement u ≤ roundedLeaf u := by
  let evenStart := u % 3 != 1
  let powers : List ℕ := if evenStart then [2, 4, 6, 8, 10] else [1, 3, 5, 7, 9]
  let cutoff : ℕ := (if evenStart then 4096 else 2048) * u
  let L := (powers.map fun j => 2 ^ j * u - 1).filter passesTrial
  let A := (L.map (pathWeight 2)).prod
  let B := roundedProduct (L.map (roundedPath 2))
  change (precision : ℚ) * (A * (3 * (cutoff : ℚ) / (3 * (cutoff : ℚ) - 8)) - 1) ≤
    (divUp (3 * cutoff * B) (3 * cutoff - 8) - precision : ℕ)
  have hc : 8 < 3 * cutoff := by dsimp [cutoff]; split <;> omega
  have hcq : (8 : ℚ) < 3 * cutoff := by exact_mod_cast hc
  have hB : (precision : ℚ) * A ≤ B := by
    have h := rounded_product_aux L (pathWeight 2) (roundedPath 2) 1 precision
      zero_le_one (by simp) (fun p hp => by
        obtain ⟨j, hj, rfl⟩ := List.mem_map.mp (List.mem_filter.mp hp).1
        have hj' : 1 ≤ j := by
          dsimp [powers] at hj
          split_ifs at hj <;> simp at hj <;> omega
        have hh := Nat.mul_le_mul_right u (Nat.pow_le_pow_right (by decide : 0 < 2) hj')
        have hp : 2 ≤ 2 ^ j * u - 1 := by omega
        have hn := (PathEnvelope.weight_bounds child_size cutoff_size 2 hp).1
        rw [← path_eq] at hn
        exact ⟨(by positivity : (0 : ℚ) ≤ 1 + 1 / ((2 ^ j * u - 1 : ℕ) : ℚ)).trans hn,
          rounded_path 2 hp⟩)
    simpa [A, B, roundedProduct] using h
  have hdiv := le_divUp (3 * cutoff * B) (3 * cutoff - 8) (by omega)
  push_cast [Nat.cast_sub (by omega : 8 ≤ 3 * cutoff)] at hdiv
  have hM : (precision : ℚ) * A * (3 * (cutoff : ℚ) / (3 * (cutoff : ℚ) - 8)) ≤
      divUp (3 * cutoff * B) (3 * cutoff - 8) := by
    apply le_trans (mul_le_mul_of_nonneg_right hB (div_nonneg (by positivity) (by linarith)))
    simpa only [div_eq_mul_inv, mul_assoc, mul_left_comm, mul_comm] using hdiv
  have hsub := Nat.sub_le_iff_le_add.mp (le_rfl (a := divUp (3 * cutoff * B) (3 * cutoff - 8) - precision))
  have hsub' : (divUp (3 * cutoff * B) (3 * cutoff - 8) : ℚ) ≤
      ((divUp (3 * cutoff * B) (3 * cutoff - 8) - precision : ℕ) : ℚ) + precision := by
    exact_mod_cast hsub
  linarith


end Erdos1052.HigherCertificate

namespace Erdos1052.HigherCertificate

open FourthCertificate

def roundedCovered (pairs : List (ℕ × ℕ)) (k p : ℕ) : Bool :=
  if p < 30000 ∧ passesTrial p = true then
    pairs.reverse.any fun (c,w) =>
      decide (c * (p - k - 2) ≤ scale) &&
        decide (scale * roundedLeaf p ≤ precision * w)
  else true

def roundedChunk (pairs : List (ℕ × ℕ)) (k first block : ℕ) : Bool :=
  (List.range 32).all fun i => roundedCovered pairs k (first + 2 * (32 * block + i))

theorem of_rounded_chunk {pairs : List (ℕ × ℕ)} {k first blocks p : ℕ}
    (hchunks : ∀ j < blocks, roundedChunk pairs k first j = true)
    (hp2 : 2 ≤ p) (hfirst : first ≤ p) (hlast : p < first + 64 * blocks)
    (hodd : p % 2 = 1) (hbase : first % 2 = 1) (hhi : p < 30000)
    (htrial : passesTrial p = true) :
    ∃ pair ∈ pairs, pair.1 * (p - k - 2) ≤ scale ∧
      leafIncrement p ≤ (pair.2 : ℚ) / scale := by
  let i := (p - first) / 2
  let j := i / 32
  let s := i % 32
  have hp : p = first + 2 * (32 * j + s) := by
    dsimp [i, j, s]
    omega
  have hj : j < blocks := by dsimp [i, j]; omega
  have hs : s < 32 := Nat.mod_lt _ (by decide)
  have hh := List.all_eq_true.mp (hchunks j hj) s (List.mem_range.mpr hs)
  change roundedCovered pairs k (first + 2 * (32 * j + s)) = true at hh
  rw [← hp] at hh
  have hh' : ∃ pair ∈ pairs, pair.1 * (p - k - 2) ≤ scale ∧
      scale * roundedLeaf p ≤ precision * pair.2 := by
    simpa [roundedCovered, hhi, htrial, List.any_eq_true] using hh
  obtain ⟨pair, hm, hc, hw⟩ := hh'
  refine ⟨pair, hm, hc, ?_⟩
  have hw' : (scale : ℚ) * roundedLeaf p ≤ (precision : ℚ) * pair.2 := by exact_mod_cast hw
  have hr := mul_le_mul_of_nonneg_left (rounded_leaf hp2) (show 0 ≤ (scale : ℚ) by positivity)
  apply (le_div_iff₀ (by decide : 0 < (scale : ℚ))).mpr
  apply le_of_mul_le_mul_left _ (show 0 < (precision : ℚ) by decide)
  calc
    _ = (scale : ℚ) * ((precision : ℚ) * leafIncrement p) := by ring
    _ ≤ _ := hr.trans hw'

end Erdos1052.HigherCertificate

open scoped BigOperators

namespace Erdos1052.HigherCertificate

def fixed : Finset ℕ := {65537, 414721, 44479210368001}
def reciprocal (k p : ℕ) : ℚ := 1 / ((p : ℚ) - k - 2)
def atom (k p : ℕ) : ℚ := ((p : ℚ) + 1) / ((p : ℚ) - k - 2)

theorem atom_eq (k p : ℕ) (hp : k + 3 ≤ p) :
    atom k p = 1 + ((k : ℚ) + 3) * reciprocal k p := by
  have hh : (k : ℚ) + 3 ≤ p := by exact_mod_cast hp
  have hd : (p : ℚ) - k - 2 ≠ 0 := by linarith
  unfold atom reciprocal
  field_simp
  ring

theorem sum_le_product (A : Finset ℕ) (x : ℕ → ℚ) (hx : ∀ p ∈ A, 0 ≤ x p) :
    1 + ∑ p ∈ A, x p ≤ ∏ p ∈ A, (1 + x p) := by
  classical
  induction A using Finset.induction_on with
  | empty => simp
  | @insert p A hp ih =>
    rw [Finset.sum_insert hp, Finset.prod_insert hp]
    have hxp := hx p (Finset.mem_insert_self p A)
    have hxA : ∀ y ∈ A, 0 ≤ x y := fun y hy => hx y (Finset.mem_insert_of_mem hy)
    have hs : 0 ≤ ∑ y ∈ A, x y := Finset.sum_nonneg hxA
    calc
      _ ≤ (1 + x p) * (1 + ∑ y ∈ A, x y) := by nlinarith
      _ ≤ _ := mul_le_mul_of_nonneg_left (ih hxA) (by linarith)

theorem admit_sum (k : ℕ) (A : Finset ℕ) (hk : ∀ p ∈ A, k + 3 ≤ p) :
    1 + ((k : ℚ) + 3) * (∑ p ∈ A, reciprocal k p) ≤ ∏ p ∈ A, atom k p := by
  rw [Finset.mul_sum]
  exact (sum_le_product A (fun p => ((k : ℚ) + 3) * reciprocal k p) (fun p hp => by
    have hh : (k : ℚ) + 3 ≤ p := by exact_mod_cast hk p hp
    exact mul_nonneg (by positivity) (div_nonneg (by norm_num) (by linarith)))).trans_eq
      (Finset.prod_congr rfl fun p hp => (atom_eq k p (hk p hp)).symm)

theorem cost_caps {k : ℕ} (hk : k = 5 ∨ k = 6) (S : Finset ℕ) (hfixed : fixed ⊆ S)
    (hmin : ∀ p ∈ S, k + 3 ≤ p) (hadm : ∏ p ∈ S, atom k p ≤ 2101 / 2097) :
    (∀ p ∈ S, (if k = 5 then 4538 else 5157) ≤ p) ∧
    (∑ p ∈ S \ fixed, reciprocal k p) <
      (if k = 5 then 220733 else 194241) / (1000000000 : ℚ) ∧
    (∑ p ∈ S, 1 / ((p : ℚ) - 1)) ≤ 1 / (4000 : ℚ) := by
  classical
  have hprod := Finset.prod_sdiff hfixed (f := atom k)
  have hR := admit_sum k (S \ fixed) (fun p hp => hmin p (Finset.mem_sdiff.mp hp).1)
  have hcost : ∑ p ∈ S \ fixed, reciprocal k p <
      (if k = 5 then 220733 else 194241) / (1000000000 : ℚ) := by
    rw [← hprod] at hadm
    rcases hk with rfl | rfl
    · have hf : ∏ p ∈ fixed, atom 5 p =
          (65538 / 65530) * (414722 / 414714) * (44479210368002 / 44479210367994 : ℚ) := by
        unfold fixed
        rw [Finset.prod_insert (by decide), Finset.prod_insert (by decide), Finset.prod_singleton]
        norm_num [atom]
      rw [hf] at hadm
      norm_num at hadm hR ⊢
      linarith
    · have hf : ∏ p ∈ fixed, atom 6 p =
          (65538 / 65529) * (414722 / 414713) * (44479210368002 / 44479210367993 : ℚ) := by
        unfold fixed
        rw [Finset.prod_insert (by decide), Finset.prod_insert (by decide), Finset.prod_singleton]
        norm_num [atom]
      rw [hf] at hadm
      norm_num at hadm hR ⊢
      linarith
  have hpos (p : ℕ) (hp : p ∈ S) : 0 ≤ reciprocal k p := by
    have hh : (k : ℚ) + 3 ≤ p := by exact_mod_cast hmin p hp
    exact div_nonneg (by norm_num) (by linarith)
  refine ⟨?_, hcost, ?_⟩
  · intro p hp
    by_cases h : p ∈ fixed
    · have he : p = 65537 ∨ p = 414721 ∨ p = 44479210368001 := by
        simpa [fixed] using h
      rcases hk with rfl | rfl <;> simp <;> omega
    · have hps : p ∈ S \ fixed := Finset.mem_sdiff.mpr ⟨hp, h⟩
      have hsingle := Finset.single_le_sum (f := reciprocal k)
        (fun q hq => hpos q (Finset.mem_sdiff.mp hq).1) hps
      have hsmall := hsingle.trans_lt hcost
      have hpq : (k : ℚ) + 3 ≤ p := by exact_mod_cast hmin p hp
      unfold reciprocal at hsmall
      have hden : 0 < (p : ℚ) - k - 2 := by linarith
      have hlo := (div_lt_iff₀ hden).mp hsmall
      rcases hk with rfl | rfl
      · norm_num at hlo ⊢
        by_contra hp
        have hh : (p : ℚ) ≤ 4537 := by exact_mod_cast (show p ≤ 4537 by omega)
        linarith
      · norm_num at hlo ⊢
        by_contra hp
        have hh : (p : ℚ) ≤ 5156 := by exact_mod_cast (show p ≤ 5156 by omega)
        linarith
  · have h := (admit_sum k S hmin).trans hadm
    have hh := Finset.sum_le_sum (s := S) (fun (p : ℕ) hp => show 1 / ((p : ℚ) - 1) ≤ reciprocal k p from by
      have hpq : (k : ℚ) + 3 ≤ p := by exact_mod_cast hmin p hp
      exact one_div_le_one_div_of_le (by linarith) (by linarith))
    refine hh.trans ?_
    rcases hk with rfl | rfl <;> norm_num at h ⊢ <;> linarith


end Erdos1052.HigherCertificate

namespace Erdos1052.HigherCertificate

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1.Erdos1052C7

theorem composites_small (S : Finset ℕ) (hmin : ∀ p ∈ S, 4538 ≤ p)
    (hsum : (∑ p ∈ S, 1 / ((p : ℚ) - 1)) ≤ 1 / 4000) :
    (4 * 4538 / (3 * 4538 - 4) : ℚ) *
      ((∏ p ∈ S, (p : ℚ) / ((p : ℚ) - 1)) - 1 -
        ∑ p ∈ S, 1 / (p : ℚ)) ≤ 1 / 5000000 := by
  let x (p : ℕ) : ℚ := 1 / ((p : ℚ) - 1)
  let X := ∑ p ∈ S, x p
  let P := ∏ p ∈ S, (p : ℚ) / ((p : ℚ) - 1)
  let Y := ∑ p ∈ S, 1 / (p : ℚ)
  change _ * (P - 1 - Y) ≤ _
  change X ≤ _ at hsum
  have hpos (p : ℕ) (hp : p ∈ S) : (4538 : ℚ) ≤ p := by exact_mod_cast (hmin p hp)
  have hn (p : ℕ) (hp : p ∈ S) : 0 ≤ x p := div_nonneg (by norm_num) (by linarith [hpos p hp])
  have hX : 0 ≤ X := Finset.sum_nonneg hn
  have hfac : (∏ p ∈ S, (1 + x p)) = P := Finset.prod_congr rfl fun p hp => by
    dsimp [x]
    have hd : (p : ℚ) - 1 ≠ 0 := by linarith [hpos p hp]
    field_simp
    ring
  have hP := one_sub_sum_mul_prod_le S x hn
  change (1-X) * _ ≤ 1 at hP
  rw [hfac] at hP
  have hXX : X * X ≤ (1 / 4000 : ℚ) * (1 / 4000) :=
    mul_le_mul hsum hsum hX (by norm_num)
  have he : (1-X) * (P - 1 - X) ≤ (1-X) * (1 / (4000 * 3999) : ℚ) := by
    nlinarith [mul_le_mul_of_nonneg_left hsum (show (0 : ℚ) ≤ 1 / (4000 * 3999) by norm_num)]
  have hPX := le_of_mul_le_mul_left he (show 0 < 1-X by linarith)
  have hsub : X - Y ≤ X / 4538 := by
    dsimp [X, Y]
    rw [← Finset.sum_sub_distrib, div_eq_mul_one_div (∑ p ∈ S, x p), Finset.sum_mul]
    apply Finset.sum_le_sum
    intro p hp
    have hq : (p : ℚ) ≠ 0 := by linarith [hpos p hp]
    have hd : (p : ℚ) - 1 ≠ 0 := by linarith [hpos p hp]
    have ee : x p - 1 / (p : ℚ) = x p * (1 / (p : ℚ)) := by
      dsimp [x]
      field_simp
      ring
    rw [ee]
    exact mul_le_mul_of_nonneg_left (one_div_le_one_div_of_le (by norm_num) (hpos p hp)) (hn p hp)
  have hsub' : X - Y ≤ (1 / 4000 : ℚ) / 4538 :=
    hsub.trans (div_le_div_of_nonneg_right hsum (by norm_num))
  linarith


end Erdos1052.HigherCertificate

open scoped BigOperators

namespace Erdos1052.HigherCertificate

open FourthCertificate WeightedFiber
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1.Erdos1052C11

def sharpen (S : Finset ℕ) (u : ℕ) : Prop :=
  u ∈ S ∧ (u < 30000 ∨ u = 65537 ∨ u = 414721)

instance (S : Finset ℕ) (u : ℕ) : Decidable (sharpen S u) :=
  inferInstanceAs (Decidable (_ ∧ (_ ∨ _ ∨ _)))

def weight (S : Finset ℕ) (u : ℕ) : ℚ :=
  if sharpen S u then leafIncrement u
  else if u % 3 = 1 then 4 / (3 * (u : ℚ) - 4) else 2 / (3 * (u : ℚ) - 2)

theorem weight_nonneg (S : Finset ℕ) {u : ℕ} (hu : 4538 ≤ u) (h3 : u % 3 ≠ 0) :
    0 ≤ weight S u := by
  rw [weight]
  split
  · have hh := bounded_fiber (show 3931 ≤ u by omega) h3 ∅ (by simp)
    simp only [Finset.prod_empty] at hh
    linarith
  · have hh : (4538 : ℚ) ≤ u := by exact_mod_cast hu
    split_ifs <;> apply div_nonneg <;> linarith

theorem pointwise_large (k : ℕ) (S : Finset ℕ) {u : ℕ} (hu : 30000 ≤ u)
    (hk : k + 3 ≤ u) (h : ¬ sharpen S u) :
    (scale : ℚ) * weight S u ≤ 4 * scale / 89996 ∧
    (scale : ℚ) * weight S u ≤ 120000 / 89996 * ((scale : ℚ) * reciprocal k u) := by
  have hu' : (30000 : ℚ) ≤ u := by exact_mod_cast hu
  have hk' : (k : ℚ) + 3 ≤ u := by exact_mod_cast hk
  have hle := xw_le (by decide : 2 ≤ 30000) hu
  have hcoef : 4 / 3 * (3 * ((30000 : ℕ) : ℚ) / (3 * ((30000 : ℕ) : ℚ) - 4)) =
      (120000 / 89996 : ℚ) := by norm_num
  rw [hcoef] at hle
  have hkn : (0 : ℚ) ≤ k := by positivity
  have hrecip : 1 / (u : ℚ) ≤ reciprocal k u :=
    one_div_le_one_div_of_le (by linarith) (by linarith)
  rw [weight, if_neg h]
  have hle' := mul_le_mul_of_nonneg_left hle (show (0 : ℚ) ≤ scale by positivity)
  rw [← mul_assoc] at hle'
  refine ⟨hle'.trans ?_, hle'.trans ?_⟩
  · have h1 := one_div_le_one_div_of_le (by norm_num : (0 : ℚ) < 30000) hu'
    refine (mul_le_mul_of_nonneg_left h1
      (show (0 : ℚ) ≤ (scale : ℚ) * (120000 / 89996) by positivity)).trans_eq ?_
    ring
  · refine (mul_le_mul_of_nonneg_left hrecip
      (show (0 : ℚ) ≤ (scale : ℚ) * (120000 / 89996) by positivity)).trans_eq ?_
    ring

theorem pointwise_table (k : ℕ) (S : Finset ℕ) (pairs : List (ℕ × ℕ)) {u : ℕ}
    (hu : u ∈ S) (hsmall : u < 30000) (hk : k + 3 ≤ u)
    (hcover : ∃ pair ∈ pairs, pair.1 * (u - k - 2) ≤ scale ∧
      leafIncrement u ≤ (pair.2 : ℚ) / scale) :
    ∃ pair ∈ pairs, (pair.1 : ℚ) ≤ (scale : ℚ) * reciprocal k u ∧
      (scale : ℚ) * weight S u ≤ pair.2 := by
  obtain ⟨pair, hm, hc, hw⟩ := hcover
  have hk' : (k : ℚ) + 3 ≤ u := by exact_mod_cast hk
  have hd : 0 < (u : ℚ) - k - 2 := by linarith
  have hh : (pair.1 : ℚ) * ((u : ℚ) - k - 2) ≤ scale := by
    have hh : (pair.1 : ℚ) * ((u - k - 2 : ℕ) : ℚ) ≤ scale := by exact_mod_cast hc
    rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)] at hh
    simpa using hh
  refine ⟨pair, hm, ?_, ?_⟩
  · rw [reciprocal, mul_one_div]
    exact (le_div_iff₀ hd).mpr hh
  · rw [weight, if_pos (show sharpen S u from ⟨hu, Or.inl hsmall⟩)]
    have hh := (le_div_iff₀ (show (0 : ℚ) < scale by decide)).mp hw
    linarith

theorem fixed_cost (S : Finset ℕ) (hfixed : fixed ⊆ S) :
    ∑ p ∈ fixed, weight S p + 1 / 5000000 ≤ (4106 : ℚ) / scale := by
  have hf : 65537 ∈ S := hfixed (by decide)
  have hm : 414721 ∈ S := hfixed (by decide)
  unfold fixed
  rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]
  have h₁ : weight S 65537 = leafIncrement 65537 := by simp [weight, sharpen, hf]
  have h₂ : weight S 414721 = leafIncrement 414721 := by simp [weight, sharpen, hm]
  have h₃ : weight S 44479210368001 = 4 / (3 * (44479210368001 : ℚ) - 4) := by
    simp [weight, sharpen]
  rw [h₁, h₂, h₃]
  decide +kernel

theorem budget (k rem extra bound low : ℕ) (pairs : List (ℕ × ℕ)) (S U : Finset ℕ)
    (hfixed : fixed ⊆ S) (hcard : S.card = k) (hmin : ∀ p ∈ S, k + 3 ≤ p)
    (hlo : ∀ p ∈ S, low ≤ p) (h4538 : 4538 ≤ low)
    (hprime : ∀ p ∈ S, p.Prime)
    (hcost : (∑ p ∈ S \ fixed, reciprocal k p) < ((rem : ℚ) + 1) / scale)
    (hsum : (∑ p ∈ S, 1 / ((p : ℚ) - 1)) ≤ 1 / 4000)
    (hcover : ∀ u, low ≤ u → u < 30000 → u.Prime →
      ∃ pair ∈ pairs, pair.1 * (u - k - 2) ≤ scale ∧
        leafIncrement u ≤ (pair.2 : ℚ) / scale)
    (hcount : k - 3 = extra) (hmax : maxScore pairs extra rem + 4106 ≤ bound)
    (hU : ∀ u ∈ U, u ≠ 0 ∧ u ≠ 1 ∧ ∀ p : ℕ, p.Prime → p ∣ u → p ∈ S) :
    ∑ u ∈ U, weight S u ≤ (bound : ℚ) / scale := by
  classical
  have hL (p : ℕ) (hp : p ∈ S) : 4538 ≤ p := h4538.trans (hlo p hp)
  have hUlower (u : ℕ) (hu : u ∈ U) : 4538 ≤ u :=
    (hL _ ((hU u hu).2.2 _ (Nat.minFac_prime (hU u hu).2.1) (Nat.minFac_dvd u))).trans
      (Nat.minFac_le (Nat.pos_of_ne_zero (hU u hu).1))
  have h3 (p : ℕ) (hp : p ∈ S) : p % 3 ≠ 0 := by
    intro h
    have he := (Nat.prime_dvd_prime_iff_eq (by norm_num : Nat.Prime 3) (hprime p hp)).mp
      (Nat.dvd_of_mod_eq_zero h)
    have h' := hL p hp
    omega
  have hweights := weight_sum_le S U (weight S) (4 * 4538 / (3 * 4538 - 4))
    (by norm_num) hprime hU (fun p hp => weight_nonneg S (hL p hp) (h3 p hp))
    (fun u hu hnot => by
      have ht := xw_le (show 2 ≤ 4538 by decide) (hUlower u hu)
      have hcoef : 4 / 3 * (3 * ((4538 : ℕ) : ℚ) / (3 * ((4538 : ℕ) : ℚ) - 4)) =
          (4 * 4538 / (3 * 4538 - 4) : ℚ) := by norm_num
      rw [hcoef] at ht
      simpa [weight, sharpen, hnot] using ht)
  have hcomp := composites_small S hL hsum
  have hsplit := Finset.sum_sdiff hfixed (f := weight S)
  have hf := fixed_cost S hfixed
  have hcd : (S \ fixed).card = extra := by
    rw [Finset.card_sdiff_of_subset hfixed, hcard, show fixed.card = 3 by decide, hcount]
  let C (u : ℕ) : ℚ := if u ∈ S then (scale : ℚ) * reciprocal k u else 0
  let W (u : ℕ) : ℚ := (scale : ℚ) * weight S u
  have hc (u : ℕ) : 0 ≤ C u := by
    dsimp [C]
    split
    · rename_i hm
      have hh : (k : ℚ) + 3 ≤ u := by exact_mod_cast hmin u hm
      exact mul_nonneg (by positivity) (div_nonneg (by norm_num) (by linarith))
    · exact le_rfl
  have hC (u : ℕ) (hu : u ∈ S \ fixed) : C u = (scale : ℚ) * reciprocal k u :=
    if_pos (Finset.mem_sdiff.mp hu).1
  have hcost' : ∑ u ∈ S \ fixed, C u < (rem : ℚ) + 1 := by
    rw [Finset.sum_congr rfl hC, ← Finset.mul_sum]
    have hh := (lt_div_iff₀ (show (0 : ℚ) < scale by decide)).mp hcost
    linarith
  have hs := optimize pairs C W (S \ fixed) hc extra rem hcd hcost' (fun u hu => by
    obtain ⟨hm, hn⟩ := Finset.mem_sdiff.mp hu
    rw [hC u hu]
    by_cases hsmall : u < 30000
    · exact Or.inr (pointwise_table k S pairs hm hsmall (hmin u hm)
        (hcover u (hlo u hm) hsmall (hprime u hm)))
    · exact Or.inl (pointwise_large k S (by omega) (hmin u hm) (by
        rintro ⟨_, he | he | he⟩
        · exact hsmall he
        · exact hn (by simp [fixed, he])
        · exact hn (by simp [fixed, he]))))
  change ∑ u ∈ S \ fixed, (scale : ℚ) * weight S u ≤ _ at hs
  rw [← Finset.mul_sum] at hs
  have hrem : (∑ u ∈ S \ fixed, weight S u) ≤ (maxScore pairs extra rem : ℚ) / scale := by
    apply (le_div_iff₀ (show (0 : ℚ) < scale by decide)).mpr
    simpa [mul_comm] using hs
  have hmax' : (maxScore pairs extra rem : ℚ) + 4106 ≤ bound := by exact_mod_cast hmax
  norm_num [scale] at hweights hcomp hf hrem ⊢
  linarith


end Erdos1052.HigherCertificate

open scoped BigOperators

namespace Erdos1052.WeightedFiber

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1

theorem small_mersenne_tail {q k : ℕ} (hp : q.Prime) (hk : q + 1 = 2 ^ k)
    (hlo : 131071 ≤ q) (hhi : q < 8388607) : q = 131071 ∨ q = 524287 := by
  have h17 : 17 ≤ k := by
    by_contra h
    have hh : 2 ^ k ≤ 2 ^ 16 := Nat.pow_le_pow_right (by decide) (by omega)
    norm_num at hh
    omega
  have h23 : k < 23 := by
    by_contra h
    have hh : 2 ^ 23 ≤ 2 ^ k := Nat.pow_le_pow_right (by decide) (by omega)
    norm_num at hh
    omega
  interval_cases k <;> norm_num at hk
  · exact Or.inl (by omega)
  · have he : q = 262143 := by omega
    norm_num [he] at hp
  · exact Or.inr (by omega)
  · have he : q = 1048575 := by omega
    norm_num [he] at hp
  · have he : q = 2097151 := by omega
    norm_num [he] at hp
  · have he : q = 4194303 := by omega
    norm_num [he] at hp

theorem mersenne_tail_budget (L : Finset ℕ) (hP : ∀ q ∈ L, q.Prime)
    (hM : ∀ q ∈ L, ∃ k, q + 1 = 2 ^ k) (hmin : ∀ q ∈ L, 131071 ≤ q) :
    ∏ q ∈ L, (((q : ℚ) + 1) / ((q : ℚ) - 1)) ≤
      (131072 / 131070 : ℚ) * (524288 / 524286) * (8388608 / 8388604) := by
  classical
  let B (q : ℕ) : ℚ := ((q : ℚ) + 1) / ((q : ℚ) - 1)
  let S := L.filter (fun q => q < 8388607)
  let T := L.filter (fun q => ¬ q < 8388607)
  change (∏ q ∈ L, B q) ≤ _
  have hs : S ⊆ ({131071, 524287} : Finset ℕ) := by
    intro q hq
    obtain ⟨hm, hlt⟩ := Finset.mem_filter.mp hq
    obtain ⟨k, hk⟩ := hM q hm
    simpa only [Finset.mem_insert, Finset.mem_singleton] using small_mersenne_tail (hP q hm) hk (hmin q hm) hlt
  have hB (q : ℕ) (hq : 2 ≤ q) : 1 ≤ B q := by
    have hq' : (2 : ℚ) ≤ q := by exact_mod_cast hq
    dsimp [B]
    rw [le_div_iff₀ (by linarith)]
    linarith
  have hprodS : ∏ q ∈ S, B q ≤ (131072 / 131070 : ℚ) * (524288 / 524286) := by
    have h := Finset.prod_le_prod_of_subset_of_one_le (f := B) hs
      (fun q hq => zero_le_one.trans (hB q (by have := hmin q (Finset.mem_filter.mp hq).1; omega)))
      (fun q hq _ => hB q (by simp at hq; omega))
    rw [Finset.prod_insert (by decide), Finset.prod_singleton] at h
    norm_num [B] at h ⊢
    exact h
  have hprodT : ∏ q ∈ T, B q ≤ (8388608 / 8388604 : ℚ) := by
    have h := tail_bound T.card T 8388607 rfl (by decide)
      (fun q hq => Nat.le_of_not_gt (Finset.mem_filter.mp hq).2) (fun p hp q hq hpq => by
        obtain ⟨j, hj⟩ := hM p (Finset.mem_filter.mp hp).1
        obtain ⟨k, hk⟩ := hM q (Finset.mem_filter.mp hq).1
        have hjk : j < k := by
          by_contra hn
          have hle : 2 ^ k ≤ 2 ^ j := Nat.pow_le_pow_right (by decide) (by omega)
          omega
        have hpow : 2 ^ (j + 1) ≤ 2 ^ k := Nat.pow_le_pow_right (by decide) (by omega)
        rw [pow_succ] at hpow
        omega)
    have he : (((8388607 : ℕ) : ℚ) + 1) / (((8388607 : ℕ) : ℚ) - 3) =
        (8388608 / 8388604 : ℚ) := by norm_num
    rw [he] at h
    exact h
  have hsplit : (∏ q ∈ S, B q) * (∏ q ∈ T, B q) = ∏ q ∈ L, B q :=
    Finset.prod_filter_mul_prod_filter_not L (fun q => q < 8388607) B
  rw [← hsplit]
  exact mul_le_mul hprodS hprodT
    (Finset.prod_nonneg fun q hq => zero_le_one.trans
      (hB q (by have := hmin q (Finset.mem_filter.mp hq).1; omega))) (by norm_num)


end Erdos1052.WeightedFiber

open scoped BigOperators

namespace Erdos1052.WeightedFiber

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1 hiding H1 H2
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1 hiding H1 H2 H3
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1.Erdos1052C7
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1.Erdos1052C11

def sharperMersenneFactor : ℚ :=
  (131072 / 131070) * (524288 / 524286) * (8388608 / 8388604)

theorem mersenne_bound_sharper (β : ℕ → ℚ) (L : Finset ℕ) (hLp : ∀ q ∈ L, q.Prime)
    (hLm : ∀ q ∈ L, ∃ k, q + 1 = 2 ^ k)
    (hLβ : ∀ q ∈ L, 0 < β q ∧ β q ≤ ((q : ℚ) + 1) / ((q : ℚ) - 1))
    (h1 : 1 ≤ β 3 ∧ 1 ≤ β 7 ∧ 1 ≤ β 31 ∧ 1 ≤ β 127) (h8 : 1 ≤ β 8191) :
    ∏ q ∈ L, β q ≤ (β 3 * β 7 * β 31 * β 127) * (β 8191 * sharperMersenneFactor) := by
  have hsplit := Finset.prod_filter_mul_prod_filter_not L (fun q => q < 8191) β
  have hsmall : ∏ q ∈ L.filter (fun q => q < 8191), β q ≤ β 3 * β 7 * β 31 * β 127 := by
    have hsub : L.filter (fun q => q < 8191) ⊆ ({3, 7, 31, 127} : Finset ℕ) := by
      intro q hq
      obtain ⟨hqL, hlt⟩ := Finset.mem_filter.mp hq
      obtain ⟨k, hk⟩ := hLm q hqL
      have := mersenne_small (hLp q hqL) hk hlt
      simp only [Finset.mem_insert, Finset.mem_singleton]
      exact this
    have h := Finset.prod_le_prod_of_subset_of_one_le (f := β) hsub
      (fun i hi => (hLβ i (Finset.mem_filter.mp hi).1).1.le) (fun i hi _ => by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hi
      rcases hi with rfl | rfl | rfl | rfl
      · exact h1.1
      · exact h1.2.1
      · exact h1.2.2.1
      · exact h1.2.2.2)
    have e : ∏ q ∈ ({3, 7, 31, 127} : Finset ℕ), β q = β 3 * β 7 * β 31 * β 127 := by
      rw [Finset.prod_insert (by decide), Finset.prod_insert (by decide),
        Finset.prod_insert (by decide), Finset.prod_singleton]
      ring
    rwa [e] at h
  have hmemT : ∀ q ∈ L.filter (fun q => ¬ q < 8191), q ∈ L ∧ 8191 ≤ q := fun q hq => by
    obtain ⟨h1, h2⟩ := Finset.mem_filter.mp hq
    exact ⟨h1, by omega⟩
  have hsplit2 := Finset.prod_filter_mul_prod_filter_not (L.filter (fun q => ¬ q < 8191))
    (fun q => q < 131071) β
  have hmid : ∏ q ∈ (L.filter (fun q => ¬ q < 8191)).filter (fun q => q < 131071), β q ≤
      β 8191 := by
    have hsub : (L.filter (fun q => ¬ q < 8191)).filter (fun q => q < 131071) ⊆ {8191} := by
      intro q hq
      obtain ⟨hqL2, hlt⟩ := Finset.mem_filter.mp hq
      obtain ⟨hqL, hge⟩ := hmemT q hqL2
      obtain ⟨k, hk⟩ := hLm q hqL
      have := mersenne_small7 (hLp q hqL) hk hlt
      rw [Finset.mem_singleton]
      omega
    have h := Finset.prod_le_prod_of_subset_of_one_le (f := β) hsub
      (fun i hi => (hLβ i (hmemT i (Finset.mem_filter.mp hi).1).1).1.le)
      (fun i hi _ => by rw [Finset.mem_singleton.mp hi]; exact h8)
    rwa [Finset.prod_singleton] at h
  have htail : ∏ q ∈ (L.filter (fun q => ¬ q < 8191)).filter (fun q => ¬ q < 131071), β q ≤
      sharperMersenneFactor := by
    have hmemT2 : ∀ q ∈ (L.filter (fun q => ¬ q < 8191)).filter (fun q => ¬ q < 131071),
        q ∈ L ∧ 131071 ≤ q := fun q hq => by
      obtain ⟨h1, h2⟩ := Finset.mem_filter.mp hq
      exact ⟨(hmemT q h1).1, by omega⟩
    have hle : ∏ q ∈ (L.filter (fun q => ¬ q < 8191)).filter (fun q => ¬ q < 131071), β q ≤
        ∏ q ∈ (L.filter (fun q => ¬ q < 8191)).filter (fun q => ¬ q < 131071),
          (((q : ℚ) + 1) / ((q : ℚ) - 1)) :=
      Finset.prod_le_prod (fun q hq => (hLβ q (hmemT2 q hq).1).1.le)
        (fun q hq => (hLβ q (hmemT2 q hq).1).2)
    exact hle.trans (mersenne_tail_budget _
      (fun q hq => hLp q (hmemT2 q hq).1)
      (fun q hq => hLm q (hmemT2 q hq).1)
      (fun q hq => (hmemT2 q hq).2))
  have hnn1 : (0 : ℚ) ≤ ∏ q ∈ L.filter (fun q => ¬ q < 8191), β q :=
    Finset.prod_nonneg fun q hq => (hLβ q (hmemT q hq).1).1.le
  have hnnA : (0 : ℚ) ≤ ∏ q ∈ (L.filter (fun q => ¬ q < 8191)).filter (fun q => q < 131071), β q :=
    Finset.prod_nonneg fun q hq => (hLβ q (hmemT q (Finset.mem_filter.mp hq).1).1).1.le
  have hnnB : (0 : ℚ) ≤ ∏ q ∈ (L.filter (fun q => ¬ q < 8191)).filter (fun q => ¬ q < 131071), β q :=
    Finset.prod_nonneg fun q hq => (hLβ q (hmemT q (Finset.mem_filter.mp hq).1).1).1.le
  have hM : (0 : ℚ) ≤ β 3 * β 7 * β 31 * β 127 := by
    obtain ⟨a, b, c, d⟩ := h1
    have h3 : (0 : ℚ) ≤ β 3 := by linarith
    have h7 : (0 : ℚ) ≤ β 7 := by linarith
    have h31 : (0 : ℚ) ≤ β 31 := by linarith
    have h127 : (0 : ℚ) ≤ β 127 := by linarith
    positivity
  rw [← hsplit, ← hsplit2]
  exact mul_le_mul hsmall (mul_le_mul hmid htail hnnB (by linarith))
    (mul_nonneg hnnA hnnB) hM

theorem masterWeightedSharper {m K K' : ℕ} {N P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (hN : ∀ z ∈ N, z.Prime ∧ 128 ≤ z ∧ N.card + 3 ≤ z)
    (hK : ∀ c : ℕ, c.Prime → c ∣ K → c ∈ N)
    (hKr : (K' : ℚ) / K ≤ 1 + 1 / (2097 * 2100))
    (hNb : ∀ z ∈ N, 2100 ≤ z) (D : ℚ) (hD1 : D < 1)
    (E : (2 ^ m + 1) * K' * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * K * ∏ p ∈ P, p) (hm : 20 ≤ m)
    (T3 : ∀ p ∈ P, 3 ∣ p + 1 → p = 5)
    (β : ℕ → ℚ)
    (hD : ∀ L : Finset ℕ, L ⊆ P →
      (∀ q ∈ L, 2 ∣ q + 1 ∧ (q + 1) % 3 = 2 ∧
        (q + 1) / 2 ^ (q + 1).factorization 2 ≠ 1 ∧
        ∀ c : ℕ, c.Prime → c ≠ 2 → c ∣ q + 1 → c ∈ N) →
      ∏ q ∈ L, β q ≤ 1 / (1 - D))
    (hB : ∀ p ∈ P, 1 + 1 / (p : ℚ) ≤ β p ∧ β p ≤ ((p : ℚ) + 1) / ((p : ℚ) - 1))
    (h4 : ∀ p ∈ P, ∀ c ∈ P, c ∣ p + 1 →
        (∀ c' : ℕ, c'.Prime → c' ≠ 2 → c' ∉ N → c' ∣ p + 1 → c ≤ c') →
        β c ≠ ((c : ℚ) + 1) / ((c : ℚ) - 1) → (1 + 1 / (c : ℚ)) * β p ≤ β c)
    (h1 : 1 ≤ β 3 ∧ 1 ≤ β 7 ∧ 1 ≤ β 31 ∧ 1 ≤ β 127) (h8 : 1 ≤ β 8191)
    (hfin : 1048577 / 1048576 * (β 3 * β 7 * β 31 * β 127) * (β 8191 * sharperMersenneFactor) *
      ((1 + 1 / (2097 * 2100)) * (1 / (1 - D))) < 2) :
    False := by
  obtain ⟨S1, -, S2, -, -, -, -, -⟩ := facts hP hK E
  obtain ⟨g, hg⟩ := exists_child N
  have hK0 : 0 < K := K_pos hN hK
  have hpos : ∀ p ∈ P, 0 < p := fun p hp => (hP p hp).1.pos
  have hβpos : ∀ p ∈ P, 0 < β p := fun p hp => by
    have h0 : (0 : ℚ) ≤ 1 / (p : ℚ) := by positivity
    linarith [(hB p hp).1]
  have hg1 : ∀ p ∈ P, g p ∈ P → g p ≠ 1 := fun p _ h h1 => by
    have := (hP _ h).1
    rw [h1] at this
    exact Nat.not_prime_one this
  have hgP : ∀ p ∈ P, g p ≠ 1 → g p ∈ P := fun p hp h =>
    S1 _ ((hg p).2.2.1 h).1 ((hg p).2.2.1 h).2.1 ((hg p).2.2.1 h).2.2 p hp (hg p).1
  have hpath := path_bound g β P.card P rfl hpos
    (fun p hp h => by
      have hc := (hg p).2.2.1 (hg1 p hp h)
      have := two_mul_le hc.1 hc.2.1 (hP p hp).1 (hP p hp).2 (hg p).1
      have := hc.1.two_le
      omega)
    (fun p hp p' hp' h he => by
      have hc := (hg p).2.2.1 (hg1 p hp h)
      exact S2 _ hc.1 hc.2.1 hc.2.2 p hp p' hp' (hg p).1 (he ▸ (hg p').1))
    (fun p hp => (hB p hp).1)
    (fun p hp h => by
      have hc := (hg p).2.2.1 (hg1 p hp h)
      by_cases hsp : β (g p) = (((g p : ℕ) : ℚ) + 1) / (((g p : ℕ) : ℚ) - 1)
      · rw [hsp]
        have h0 : (0 : ℚ) ≤ 1 + 1 / ((g p : ℕ) : ℚ) := by positivity
        exact (mul_le_mul_of_nonneg_left (hB p hp).2 h0).trans
          (B_step hc.1.two_le (two_mul_le hc.1 hc.2.1 (hP p hp).1 (hP p hp).2 (hg p).1))
      · exact h4 p hp (g p) h (hg p).1 (hg p).2.2.2 hsp)
  -- a path starts at a prime q such that every odd prime factor of q + 1 lies in N
  have hleaf : ∀ q ∈ P.filter (fun q => g q ∉ P),
      ∀ c : ℕ, c.Prime → c ≠ 2 → c ∣ q + 1 → c ∈ N := fun q hq => by
    obtain ⟨hqP, hgq⟩ := Finset.mem_filter.mp hq
    by_cases h : g q = 1
    · exact (hg q).2.1 h
    · exact absurd (hgP q hqP h) hgq
  have hLP : ∀ q ∈ P.filter (fun q => g q ∉ P), q ∈ P := fun q hq => (Finset.mem_filter.mp hq).1
  have hsplit := Finset.prod_filter_mul_prod_filter_not (P.filter (fun q => g q ∉ P))
    (fun q => (q + 1) / 2 ^ (q + 1).factorization 2 ≠ 1) β
  have hs0 : (0 : ℚ) ≤ (N.card : ℚ) := Nat.cast_nonneg _
  have hzleaves : ∏ q ∈ (P.filter (fun q => g q ∉ P)).filter
        (fun q => (q + 1) / 2 ^ (q + 1).factorization 2 ≠ 1), β q ≤
      1 / (1 - D) := by
    refine hD _ (fun q hq => hLP q (Finset.mem_filter.mp hq).1) (fun q hq => ?_)
    obtain ⟨hqL, hne⟩ := Finset.mem_filter.mp hq
    have hqP := hP q (hLP q hqL)
    have h2 : 2 ∣ q + 1 := by
      rcases hqP.1.eq_two_or_odd with h | h
      · exact absurd h hqP.2
      · omega
    have hn3 : ¬ 3 ∣ q + 1 := fun h3 => by
      have := T3 q (hLP q hqL) h3
      have h3N := hleaf q hqL 3 (by norm_num) (by norm_num) h3
      have := hNb 3 h3N
      omega
    have hq3 : ¬ 3 ∣ q := fun h3 => by
      have hq3' : q = 3 := ((Nat.prime_dvd_prime_iff_eq (by norm_num) hqP.1).mp h3).symm
      apply hne
      subst hq3'
      have hd : (3 + 1) / 2 ^ (3 + 1).factorization 2 ∣ 4 := Nat.ordCompl_dvd (3 + 1) 2
      have hodd : ¬ 2 ∣ (3 + 1) / 2 ^ (3 + 1).factorization 2 :=
        Nat.not_dvd_ordCompl Nat.prime_two (by norm_num)
      have hle := Nat.le_of_dvd (by norm_num) hd
      generalize (3 + 1) / 2 ^ (3 + 1).factorization 2 = d at hd hodd hle
      interval_cases d <;> omega
    exact ⟨h2, by omega, hne, hleaf q hqL⟩
  have hmleaves : ∏ q ∈ (P.filter (fun q => g q ∉ P)).filter
        (fun q => ¬ (q + 1) / 2 ^ (q + 1).factorization 2 ≠ 1), β q ≤
      (β 3 * β 7 * β 31 * β 127) * (β 8191 * sharperMersenneFactor) := by
    refine mersenne_bound_sharper β _ (fun q hq => (hP q (hLP q (Finset.mem_filter.mp hq).1)).1)
      (fun q hq => ?_)
      (fun q hq => ⟨hβpos q (hLP q (Finset.mem_filter.mp hq).1),
        (hB q (hLP q (Finset.mem_filter.mp hq).1)).2⟩) h1 h8
    obtain ⟨hqL, hzd⟩ := Finset.mem_filter.mp hq
    have h1' : (q + 1) / 2 ^ (q + 1).factorization 2 = 1 := not_not.mp hzd
    have hmul := Nat.ordProj_mul_ordCompl_eq_self (q + 1) 2
    rw [h1', mul_one] at hmul
    exact ⟨(q + 1).factorization 2, hmul.symm⟩
  have hM0 : (0 : ℚ) ≤ (β 3 * β 7 * β 31 * β 127) * (β 8191 * sharperMersenneFactor) := by
    obtain ⟨a, b, c, d⟩ := h1
    have h3 : (0 : ℚ) ≤ β 3 := by linarith
    have h7 : (0 : ℚ) ≤ β 7 := by linarith
    have h31 : (0 : ℚ) ≤ β 31 := by linarith
    have h127 : (0 : ℚ) ≤ β 127 := by linarith
    have h8' : (0 : ℚ) ≤ β 8191 := by linarith
    unfold sharperMersenneFactor
    positivity
  have hNL0 : (0 : ℚ) ≤ 1 / (1 - D) := div_nonneg zero_le_one (by linarith)
  have hprodL : ∏ q ∈ P.filter (fun q => g q ∉ P), β q ≤
      (1 / (1 - D)) *
        ((β 3 * β 7 * β 31 * β 127) * (β 8191 * sharperMersenneFactor)) := by
    rw [← hsplit]
    refine mul_le_mul hzleaves hmleaves ?_ hNL0
    exact Finset.prod_nonneg fun q hq =>
      (hβpos q (hLP q (Finset.mem_filter.mp hq).1)).le
  have hKq : (0 : ℚ) < K := by exact_mod_cast hK0
  have hEq : (1 + 1 / (2 : ℚ) ^ m) * ((K' : ℚ) / K) * ∏ p ∈ P, (1 + 1 / (p : ℚ)) = 2 := by
    have hY : (0 : ℚ) < ∏ p ∈ P, (p : ℚ) :=
      Finset.prod_pos fun p hp => by exact_mod_cast hpos p hp
    have hcast : ((2 : ℚ) ^ m + 1) * K' * ∏ p ∈ P, ((p : ℚ) + 1) =
        2 ^ (m + 1) * K * ∏ p ∈ P, (p : ℚ) := by
      have h := congrArg (Nat.cast : ℕ → ℚ) E
      push_cast at h
      exact h
    have e : ∏ p ∈ P, (1 + 1 / (p : ℚ)) = (∏ p ∈ P, ((p : ℚ) + 1)) / ∏ p ∈ P, (p : ℚ) := by
      rw [← Finset.prod_div_distrib]
      refine Finset.prod_congr rfl fun p hp => ?_
      have : (0 : ℚ) < p := by exact_mod_cast hpos p hp
      field_simp
    have h2 : (0 : ℚ) < (2 : ℚ) ^ m := by positivity
    rw [e]
    field_simp
    rw [pow_succ] at hcast
    linarith
  have hT : 1 + 1 / (2 : ℚ) ^ m ≤ 1048577 / 1048576 := by
    have h2 : (2 : ℚ) ^ 20 ≤ (2 : ℚ) ^ m := pow_le_pow_right₀ (by norm_num) hm
    have : 1 / (2 : ℚ) ^ m ≤ 1 / (2 : ℚ) ^ 20 := one_div_le_one_div_of_le (by positivity) h2
    norm_num at this ⊢
    linarith
  have hKr0 : (0 : ℚ) ≤ (K' : ℚ) / K := div_nonneg (Nat.cast_nonneg _) hKq.le
  have hA : (1 + 1 / (2 : ℚ) ^ m) * ((K' : ℚ) / K) ≤ 1048577 / 1048576 * (1 + 1 / (2097 * 2100)) :=
    mul_le_mul hT hKr hKr0 (by norm_num)
  have hC := mul_le_mul hA (hpath.trans hprodL)
    (Finset.prod_nonneg fun p _ => by positivity) (by norm_num)
  have e2 : 1048577 / 1048576 * (1 + 1 / (2097 * 2100)) *
      ((1 / (1 - D)) *
        ((β 3 * β 7 * β 31 * β 127) * (β 8191 * sharperMersenneFactor))) =
      1048577 / 1048576 * (β 3 * β 7 * β 31 * β 127) * (β 8191 * sharperMersenneFactor) *
      ((1 + 1 / (2097 * 2100)) * (1 / (1 - D))) := by ring
  rw [hEq, e2] at hC
  linarith


end Erdos1052.WeightedFiber

open scoped BigOperators

namespace Erdos1052.WeightedFiber

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1 hiding H1 H2
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1 hiding H1 H2 H3
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1.Erdos1052C7
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1.Erdos1052C11
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1.Erdos1052C16
open Erdos1052.TerminalBounds

theorem node_out_weights_sharper {m K K' : ℕ} {N P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (hN : ∀ z ∈ N, z.Prime ∧ 128 ≤ z ∧ N.card + 3 ≤ z)
    (hK : ∀ c : ℕ, c.Prime → c ∣ K → c ∈ N)
    (hKr : (K' : ℚ) / K ≤ 1 + 1 / (2097 * 2100)) (hKK1 : K ≤ K')
    (hNz : ∀ z ∈ N, 3151 ≤ z)
    (E : (2 ^ m + 1) * K' * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * K * ∏ p ∈ P, p) (hm : 20 ≤ m)
    (T3 : ∀ p ∈ P, 3 ∣ p + 1 → p = 5) (T5 : ∀ p ∈ P, 5 ∣ p + 1 → p = 19)
    (hcat : ∀ q ∈ P, q < 1899 →
      q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31 ∨ q = 223 ∨ q = 991 ∨ q = 1783)
    (m3 : 3 ∈ P) (m5 : 5 ∈ P) (m7 : 7 ∈ P) (m19 : 19 ∈ P) (m31 : 31 ∈ P)
    (h223 : 223 ∈ P) (h991 : 991 ∈ P) (h1783 : 1783 ∈ P) (h607 : 607 ∉ P) (h7927 : 7927 ∉ P) :
    ∃ β : ℕ → ℚ,
      (∀ p ∈ P, 1 + 1 / (p : ℚ) ≤ β p ∧ β p ≤ ((p : ℚ) + 1) / ((p : ℚ) - 1)) ∧
      (∀ p ∈ P, ∀ c ∈ P, c ∣ p + 1 →
        (∀ r : ℕ, r.Prime → r ≠ 2 → r ∉ N → r ∣ p + 1 → c ≤ r) →
        β c ≠ ((c : ℚ) + 1) / ((c : ℚ) - 1) → (1 + 1 / (c : ℚ)) * β p ≤ β c) ∧
      (1 ≤ β 3 ∧ 1 ≤ β 7 ∧ 1 ≤ β 31 ∧ 1 ≤ β 127) ∧ 1 ≤ β 8191 ∧
      1048577 / 1048576 * (β 3 * β 7 * β 31 * β 127) * (β 8191 * sharperMersenneFactor) *
        ((1 + 1 / (2097 * 2100)) * (1 / (1 - 257 / 1000000))) < 2 := by
  have hNb : ∀ z ∈ N, 2100 ≤ z := fun z hz => (by decide : 2100 ≤ 3151).trans (hNz z hz)
  have hs : ∀ q ∈ P, q < 152 → q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31 := by
    intro q hq hlt
    have hcl := hcat q hq (by omega)
    omega
  obtain ⟨S1, S5, S2, S3, S4a, S4b, S6, S7⟩ := facts hP hK E
  have h127 : 127 ∉ P := fun h => by
    have := hs 127 h (by norm_num)
    omega
  have T7 : ∀ p ∈ P, 7 ∣ p + 1 → p = 223 := fun p hp hd =>
    S2 7 (by norm_num) (by norm_num) (big_notMem hNb (by norm_num)) p hp 223 h223 hd (by norm_num)
  have T31 : ∀ p ∈ P, 31 ∣ p + 1 → p = 991 := fun p hp hd =>
    S2 31 (by norm_num) (by norm_num) (big_notMem hNb (by norm_num)) p hp 991 h991 hd (by norm_num)
  have T223 : ∀ p ∈ P, 223 ∣ p + 1 → p = 1783 := fun p hp hd =>
    S2 223 (by norm_num) (by norm_num) (big_notMem hNb (by norm_num)) p hp 1783 h1783 hd (by norm_num)
  have hA : ({3, 5, 7, 19, 31, 223, 991, 1783} : Finset ℕ) ⊆ P := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact m3
    · exact m5
    · exact m7
    · exact m19
    · exact m31
    · exact h223
    · exact h991
    · exact h1783
  have gap : ∀ q ∈ P, q ≠ 3 → q ≠ 5 → q ≠ 7 → q ≠ 19 → q ≠ 31 → q ≠ 223 → 920 ≤ q := by
    intro q hq e3 e5 e7 e19 e31 e223
    by_cases e991 : q = 991
    · omega
    by_cases e1783 : q = 1783
    · omega
    have hqA : q ∉ ({3, 5, 7, 19, 31, 223, 991, 1783} : Finset ℕ) := by
      simp only [Finset.mem_insert, Finset.mem_singleton]
      tauto
    have h := S_abund hP (K_pos hN hK) hKK1 E (Finset.insert_subset hq hA)
    rw [Finset.prod_insert hqA, Finset.prod_insert hqA] at h
    have e1 : ∏ p ∈ ({3, 5, 7, 19, 31, 223, 991, 1783} : Finset ℕ), (p + 1) = 48711975567360 := by decide
    have e2 : ∏ p ∈ ({3, 5, 7, 19, 31, 223, 991, 1783} : Finset ℕ), p = 24368817447555 := by decide
    rw [e1, e2] at h
    omega
  -- an odd prime factor r of p + 1 (p ∈ P): either r ∈ N (so r ≥ 2100) or r ∈ P
  have fac : ∀ p ∈ P, ∀ r : ℕ, r.Prime → r ≠ 2 → r ∣ p + 1 →
      2100 ≤ r ∨ (r ∉ N ∧ (r = 3 ∨ r = 5 ∨ r = 7 ∨ r = 19 ∨ r = 31 ∨ r = 223 ∨ 920 ≤ r)) := by
    intro p hp r hr hr2 hrd
    by_cases hrN : r ∈ N
    · exact Or.inl (hNb r hrN)
    · right
      refine ⟨hrN, ?_⟩
      have hrP := S1 r hr hr2 hrN p hp hrd
      by_cases e3 : r = 3
      · exact Or.inl e3
      by_cases e5 : r = 5
      · exact Or.inr (Or.inl e5)
      by_cases e7 : r = 7
      · exact Or.inr (Or.inr (Or.inl e7))
      by_cases e19 : r = 19
      · exact Or.inr (Or.inr (Or.inr (Or.inl e19)))
      by_cases e31 : r = 31
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl e31))))
      by_cases e223 : r = 223
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl e223)))))
      exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (gap r hrP e3 e5 e7 e19 e31 e223))))))
  obtain ⟨β, hβ⟩ : ∃ β : ℕ → ℚ, ∀ p : ℕ, β p =
      if p = 3 then 4 / 3 * (6 / 5 * (20 / 19 * (37658 / 37656))) else
      if p = 5 then 6 / 5 * (20 / 19 * (37658 / 37656)) else
      if p = 19 then 20 / 19 * (37658 / 37656) else
      if p = 7 then 8 / 7 * (224 / 223 * (1784 / 1783 * (228224 / 228222))) else
      if p = 223 then 224 / 223 * (1784 / 1783 * (228224 / 228222)) else
      if p = 1783 then 1784 / 1783 * (228224 / 228222) else
      if p = 31 then 32 / 31 * (992 / 991 * (2029568 / 2029566)) else
      if p = 991 then 992 / 991 * (2029568 / 2029566) else
      if p = 8191 then 8192 / 8191 * (16382 / 16381 * (1048384 / 1048382)) else
      if p = 16381 then 16382 / 16381 * (1048384 / 1048382) else
      if p = 127 then 1 else
      ((p : ℚ) + 1) / ((p : ℚ) - 1) := ⟨_, fun _ => rfl⟩
  have b3 : β 3 = 4 / 3 * (6 / 5 * (20 / 19 * (37658 / 37656))) := by rw [hβ]; norm_num
  have b5 : β 5 = 6 / 5 * (20 / 19 * (37658 / 37656)) := by rw [hβ]; norm_num
  have b19 : β 19 = 20 / 19 * (37658 / 37656) := by rw [hβ]; norm_num
  have b7 : β 7 = 8 / 7 * (224 / 223 * (1784 / 1783 * (228224 / 228222))) := by rw [hβ]; norm_num
  have b223 : β 223 = 224 / 223 * (1784 / 1783 * (228224 / 228222)) := by rw [hβ]; norm_num
  have b1783 : β 1783 = 1784 / 1783 * (228224 / 228222) := by rw [hβ]; norm_num
  have b31 : β 31 = 32 / 31 * (992 / 991 * (2029568 / 2029566)) := by rw [hβ]; norm_num
  have b991 : β 991 = 992 / 991 * (2029568 / 2029566) := by rw [hβ]; norm_num
  have b8191 : β 8191 = 8192 / 8191 * (16382 / 16381 * (1048384 / 1048382)) := by rw [hβ]; norm_num
  have b16381 : β 16381 = 16382 / 16381 * (1048384 / 1048382) := by rw [hβ]; norm_num
  have b127 : β 127 = 1 := by rw [hβ]; norm_num
  have bd : ∀ c : ℕ, c ≠ 3 → c ≠ 5 → c ≠ 19 → c ≠ 7 → c ≠ 223 → c ≠ 1783 → c ≠ 31 → c ≠ 991 → c ≠ 8191 → c ≠ 16381 → c ≠ 127 →
      β c = ((c : ℚ) + 1) / ((c : ℚ) - 1) :=
    fun c e3 e5 e19 e7 e223 e1783 e31 e991 e8191 e16381 e127 => by
      rw [hβ, if_neg e3, if_neg e5, if_neg e19, if_neg e7, if_neg e223, if_neg e1783, if_neg e31, if_neg e991, if_neg e8191, if_neg e16381, if_neg e127]
  have hB : ∀ p ∈ P, 1 + 1 / (p : ℚ) ≤ β p ∧ β p ≤ ((p : ℚ) + 1) / ((p : ℚ) - 1) := by
    intro p hp
    by_cases e3 : p = 3
    · subst e3; rw [b3]; norm_num
    by_cases e5 : p = 5
    · subst e5; rw [b5]; norm_num
    by_cases e19 : p = 19
    · subst e19; rw [b19]; norm_num
    by_cases e7 : p = 7
    · subst e7; rw [b7]; norm_num
    by_cases e223 : p = 223
    · subst e223; rw [b223]; norm_num
    by_cases e1783 : p = 1783
    · subst e1783; rw [b1783]; norm_num
    by_cases e31 : p = 31
    · subst e31; rw [b31]; norm_num
    by_cases e991 : p = 991
    · subst e991; rw [b991]; norm_num
    by_cases e8191 : p = 8191
    · subst e8191; rw [b8191]; norm_num
    by_cases e16381 : p = 16381
    · subst e16381; rw [b16381]; norm_num
    by_cases e127 : p = 127
    · subst e127; exact absurd hp h127
    rw [bd p e3 e5 e19 e7 e223 e1783 e31 e991 e8191 e16381 e127]; exact ⟨one_add_le_B (hP p hp).1.two_le, le_refl _⟩
  -- every odd prime factor of p + 1 that is not in N is at least c, and the ones in N are ≥ 2100
  have hmin2100 : ∀ p ∈ P, ∀ c : ℕ, 2100 ≤ c →
      (∀ c' : ℕ, c'.Prime → c' ≠ 2 → c' ∉ N → c' ∣ p + 1 → c ≤ c') →
      ∀ r : ℕ, r.Prime → r ≠ 2 → r ∣ p + 1 → 2100 ≤ r := fun p _ c hc hmin r hr hr2 hrd =>
    if hrN : r ∈ N then hNb r hrN else le_trans hc (hmin r hr hr2 hrN hrd)
  refine ⟨β, hB, ?_, ?_, ?_, ?_⟩
  · intro p hp c hc hd hmin hne
    by_cases e3 : c = 3
    · subst e3
      obtain rfl : p = 5 := T3 p hp hd
      rw [b3, b5]; norm_num
    by_cases e5 : c = 5
    · subst e5
      obtain rfl : p = 19 := T5 p hp hd
      rw [b5, b19]; norm_num
    by_cases e19 : c = 19
    · subst e19
      have hge : 37657 ≤ p := parent_floor (hP p hp).1 (hP p hp).2
        (by decide : Nat.Coprime 2 19) hd
        (S4b 19 (by norm_num) (by norm_num) (big_notMem hNb (by norm_num)) p hp)
        (by decide : 37657 + 1 ≤ 2 * 19 * 991) (fun r hr hr2 hr19 hrd => by
          by_cases hrN : r ∈ N
          · exact (by decide : 991 ≤ 3151).trans (hNz r hrN)
          have hrP := S1 r hr hr2 hrN p hp hrd
          have hrmin := hmin r hr hr2 hrN hrd
          by_contra hlt
          rcases hcat r hrP (by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> try omega
          · have he := T31 p hp hrd
            norm_num [he] at hd
          · have he := T223 p hp hrd
            norm_num [he] at hd
        ) (fun e he => (by decide : 37657 ≤ 67753).trans
          (pure_parent_19 (hP p hp).1
            (fun heq => by have hc := hcat p hp (by omega); omega)
            (fun heq => by have hc := hcat p hp (by omega); omega)
            (fun heq => h607 (heq ▸ hp)) he))
      rw [b19]
      exact step_ge (t := 37657) (by norm_num) hge (hB p hp).2 (by norm_num)
    by_cases e7 : c = 7
    · subst e7
      obtain rfl : p = 223 := T7 p hp hd
      rw [b7, b223]; norm_num
    by_cases e223 : c = 223
    · subst e223
      obtain rfl : p = 1783 := T223 p hp hd
      rw [b223, b1783]; norm_num
    by_cases e1783 : c = 1783
    · subst e1783
      have hge : 228223 ≤ p := T1783w (hP p hp).1 hd
        (S4b 1783 (by norm_num) (by norm_num) (big_notMem hNb (by norm_num)) p hp)
        (fun r hr hr2 hrd => if hrN : r ∈ N then by have := hNb r hrN; omega
          else hmin r hr hr2 hrN hrd)
      rw [b1783]
      exact step_ge (t := 228223) (by norm_num) hge (hB p hp).2 (by norm_num)
    by_cases e31 : c = 31
    · subst e31
      obtain rfl : p = 991 := T31 p hp hd
      rw [b31, b991]; norm_num
    by_cases e991 : c = 991
    · subst e991
      have hge : 2029567 ≤ p := parent_floor (hP p hp).1 (hP p hp).2
        (by decide : Nat.Coprime 2 991) hd
        (S4b 991 (by norm_num) (by norm_num) (big_notMem hNb (by norm_num)) p hp)
        (by decide : 2029567 + 1 ≤ 2 * 991 * 1783) (fun r hr hr2 hr991 hrd => by
          by_cases hrN : r ∈ N
          · exact (by decide : 1783 ≤ 3151).trans (hNz r hrN)
          have hrP := S1 r hr hr2 hrN p hp hrd
          have hrmin := hmin r hr hr2 hrN hrd
          by_contra hlt
          have hc := hcat r hrP (by omega)
          omega) (fun e he => pure_parent_991 (hP p hp).1 (fun h => h7927 (h ▸ hp)) he)
      rw [b991]
      exact step_ge (t := 2029567) (by norm_num) hge (hB p hp).2 (by norm_num)
    by_cases e8191 : c = 8191
    · subst e8191
      rcases T8191z (hP p hp).1 hd (hmin2100 p hp 8191 (by norm_num) hmin) with rfl | rfl | hge
      · rw [b8191, b16381]; norm_num
      · rw [b8191, bd 262111 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
        norm_num
      · rw [b8191]
        exact step_ge (t := 524223) (by norm_num) hge (hB p hp).2 (by norm_num)
    by_cases e16381 : c = 16381
    · subst e16381
      have hge : 1048383 ≤ p := T16381z (hP p hp).1 hd (hmin2100 p hp 16381 (by norm_num) hmin)
      rw [b16381]
      exact step_ge (t := 1048383) (by norm_num) hge (hB p hp).2 (by norm_num)
    by_cases e127 : c = 127
    · subst e127
      exact absurd hc h127
    exact absurd (bd c e3 e5 e19 e7 e223 e1783 e31 e991 e8191 e16381 e127) hne
  · rw [b3, b7, b31, b127]; norm_num
  · rw [b8191]; norm_num
  · rw [b3, b7, b31, b127, b8191]; norm_num [sharperMersenneFactor]

end Erdos1052.WeightedFiber

open scoped BigOperators

namespace Erdos1052.HigherCertificate

open Erdos1052.WeightedFiber Erdos1052.FourthCertificate
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1.Erdos1052C11

theorem higher_leaves (N L : Finset ℕ)
    (hNge : ∀ p ∈ N, 4538 ≤ p)
    (hbudget : ∀ U : Finset ℕ,
      (∀ u ∈ U, u ≠ 0 ∧ u ≠ 1 ∧ ∀ p : ℕ, p.Prime → p ∣ u → p ∈ N) →
      ∑ u ∈ U, weight N u ≤ 257 / 1000000)
    (hLprime : ∀ p ∈ L, p.Prime)
    (hL : ∀ p ∈ L, 2 ∣ p + 1 ∧ (p + 1) % 3 = 2 ∧
      (p + 1) / 2 ^ (p + 1).factorization 2 ≠ 1 ∧
      ∀ r : ℕ, r.Prime → r ≠ 2 → r ∣ p + 1 → r ∈ N)
    (β : ℕ → ℚ)
    (hβ : ∀ p ∈ L, 0 ≤ β p ∧ β p ≤ WeightedFiber.generic p)
    (hβpath : ∀ p ∈ L, 3931 ≤ p → β p ≤ pathWeight 2 p) :
    ∏ p ∈ L, β p ≤ 1 / (1 - 257 / 1000000) := by
  classical
  let oddPart (p : ℕ) := (p + 1) / 2 ^ (p + 1).factorization 2
  have hfact (p : ℕ) (hp : p ∈ L) :
      1 ≤ (p + 1).factorization 2 ∧ p + 1 = 2 ^ (p + 1).factorization 2 * oddPart p :=
    ⟨Nat.prime_two.factorization_pos_of_dvd (by omega) (hL p hp).1,
      (Nat.ordProj_mul_ordCompl_eq_self (p + 1) 2).symm⟩
  let U := L.image oddPart
  have hU (u : ℕ) (hu : u ∈ U) :
      u ≠ 0 ∧ u ≠ 1 ∧ ∀ p : ℕ, p.Prime → p ∣ u → p ∈ N := by
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hu
    have h0 : p + 1 ≠ 0 := by omega
    refine ⟨(Nat.ordCompl_pos 2 h0).ne', (hL p hp).2.2.1, fun r hr hd => ?_⟩
    have hodd := Nat.not_dvd_ordCompl Nat.prime_two h0
    have hr2 : r ≠ 2 := by rintro rfl; exact hodd hd
    exact (hL p hp).2.2.2 r hr hr2 (hd.trans (Nat.ordCompl_dvd (p + 1) 2))
  have hUge (u : ℕ) (hu : u ∈ U) : 4538 ≤ u :=
    (hNge _ ((hU u hu).2.2 _ (Nat.minFac_prime (hU u hu).2.1) (Nat.minFac_dvd u))).trans
      (Nat.minFac_le (Nat.pos_of_ne_zero (hU u hu).1))
  have hU3 (u : ℕ) (hu : u ∈ U) : u % 3 ≠ 0 := by
    intro h
    have hmem := (hU u hu).2.2 3 (by norm_num) (Nat.dvd_of_mod_eq_zero h)
    have hs := hNge 3 hmem
    omega
  apply of_fibers L oddPart β (weight N) (257 / 1000000)
    (fun p hp => (hβ p hp).1) _ _ (hbudget U hU) (by norm_num)
  · intro u hu
    exact weight_nonneg N (hUge u hu) (hU3 u hu)
  · intro u hu
    have hF (p : ℕ) (hp : p ∈ L.filter (fun p => oddPart p = u)) :
        p.Prime ∧ (p + 1) % 3 = 2 ∧ ∃ k, 1 ≤ k ∧ p + 1 = 2 ^ k * u := by
      obtain ⟨hpL, he⟩ := Finset.mem_filter.mp hp
      obtain ⟨hk, hf⟩ := hfact p hpL
      exact ⟨hLprime p hpL, (hL p hpL).2.1, _, hk, he ▸ hf⟩
    unfold weight
    split
    · refine (Finset.prod_le_prod
        (fun p hp => (hβ p (Finset.mem_filter.mp hp).1).1) (fun p hp => ?_)).trans
        (bounded_fiber ((by decide : 3931 ≤ 4538).trans (hUge u hu)) (hU3 u hu) _ hF)
      obtain ⟨_, _, k, hk, he⟩ := hF p hp
      have hg := hUge u hu
      have hh := Nat.mul_le_mul_right u (Nat.pow_le_pow_right (by decide : 0 < 2) hk)
      exact hβpath p (Finset.mem_filter.mp hp).1 (by omega)
    · refine (Finset.prod_le_prod
        (fun p hp => (hβ p (Finset.mem_filter.mp hp).1).1)
        (fun p hp => (hβ p (Finset.mem_filter.mp hp).1).2)).trans ?_
      exact fiber3 ((by decide : 3 ≤ 4538).trans (hUge u hu)) (hU3 u hu) _
        (fun p hp => (hF p hp).2)


end Erdos1052.HigherCertificate

open scoped BigOperators

namespace Erdos1052.WeightedFiber

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1 hiding H1 H2
open Erdos1052.PathEnvelope
open Erdos1052.FourthCertificate hiding generic

theorem node_out_higher {m K K' : ℕ} {N P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (hN : ∀ z ∈ N, z.Prime ∧ 128 ≤ z ∧ N.card + 3 ≤ z)
    (hNge : ∀ p ∈ N, 4538 ≤ p)
    (hbudget : ∀ U : Finset ℕ,
      (∀ u ∈ U, u ≠ 0 ∧ u ≠ 1 ∧ ∀ p : ℕ, p.Prime → p ∣ u → p ∈ N) →
      ∑ u ∈ U, HigherCertificate.weight N u ≤ 257 / 1000000)
    (hK : ∀ c : ℕ, c.Prime → c ∣ K → c ∈ N)
    (hKr : (K' : ℚ) / K ≤ 1 + 1 / (2097 * 2100)) (hKK1 : K ≤ K')
    (E : (2 ^ m + 1) * K' * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * K * ∏ p ∈ P, p)
    (hm : 20 ≤ m)
    (T3 : ∀ p ∈ P, 3 ∣ p + 1 → p = 5) (T5 : ∀ p ∈ P, 5 ∣ p + 1 → p = 19)
    (hcat : ∀ q ∈ P, q < 1899 →
      q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31 ∨ q = 223 ∨ q = 991 ∨ q = 1783)
    (m3 : 3 ∈ P) (m5 : 5 ∈ P) (m7 : 7 ∈ P) (m19 : 19 ∈ P) (m31 : 31 ∈ P)
    (h223 : 223 ∈ P) (h991 : 991 ∈ P) (h1783 : 1783 ∈ P) (h607 : 607 ∉ P) (h7927 : 7927 ∉ P) :
    False := by
  obtain ⟨β, hb, hs, hm0, h8191, hfin⟩ := node_out_weights_sharper hP hN hK hKr hKK1
    (fun p hp => (by decide : 3151 ≤ 4538).trans (hNge p hp))
    E hm T3 T5 hcat m3 m5 m7 m19 m31 h223 h991 h1783 h607 h7927
  let γ := capped β
  have hg (p : ℕ) (hp : p ∈ P) : 1 + 1 / (p : ℚ) ≤ γ p ∧ γ p ≤ generic p :=
    capped_bounds β (hP p hp).1.two_le (hb p hp)
  have gsmall : γ 3 = β 3 ∧ γ 7 = β 7 ∧ γ 31 = β 31 ∧ γ 127 = β 127 := by
    norm_num [γ, capped]
  have g8191 : 1 ≤ γ 8191 := by
    have hl := (weight_bounds child_size cutoff_size 2 (by decide : 2 ≤ 8191)).1
    have h1 : (1 : ℚ) ≤ 1 + 1 / 8191 := by norm_num
    dsimp [γ]
    rw [capped, if_pos (by decide), le_min_iff, path_eq]
    exact ⟨h8191, h1.trans hl⟩
  refine masterWeightedSharper hP hN hK hKr
    (fun p hp => (by decide : 2100 ≤ 4538).trans (hNge p hp))
    (257 / 1000000) (by norm_num) E hm T3 γ ?_ hg ?_ ?_ g8191 ?_
  · intro L hLP hL
    refine HigherCertificate.higher_leaves N L hNge hbudget
      (fun p hp => (hP p (hLP hp)).1) hL γ ?_ ?_
    · intro p hp
      have hg' := hg p (hLP hp)
      exact ⟨(by positivity : 0 ≤ 1 + 1 / (p : ℚ)).trans hg'.1, hg'.2⟩
    · intro p _ hpg
      simp [γ, capped, hpg]
  · intro p hp c hc hd hmin _
    have hold : (1 + 1 / (c : ℚ)) * β p ≤ β c := by
      by_cases he : β c = generic c
      · rw [he]
        exact (mul_le_mul_of_nonneg_left (hb p hp).2 (by positivity)).trans
          (B_step (hP c hc).1.two_le (two_mul_le (hP c hc).1 (hP c hc).2 (hP p hp).1 (hP p hp).2 hd))
      · exact hs p hp c hc hd hmin he
    exact capped_step (hP p hp).1 (hP p hp).2 (hP c hc).1 (hP c hc).2 hd hold
      (T3 p hp) (T3 c hc) (fun hcge r hr hr2 hrd => by
        by_cases hrN : r ∈ N
        · exact (by decide : 3931 ≤ 4538).trans (hNge r hrN)
        · exact hcge.trans (hmin r hr hr2 hrN hrd))
  · rcases gsmall with ⟨a,b,c,d⟩
    simpa only [a,b,c,d] using hm0
  · rcases gsmall with ⟨a,b,c,d⟩
    rw [a,b,c,d]
    have hbase : (0 : ℚ) ≤ 1048577 / 1048576 * (β 3 * β 7 * β 31 * β 127) := by
      obtain ⟨h3,h7,h31,h127⟩ := hm0
      exact mul_nonneg (by norm_num) (mul_nonneg
        (mul_nonneg (mul_nonneg (by linarith) (by linarith)) (by linarith)) (by linarith))
    exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
        (capped_le β 8191) (by norm_num [sharperMersenneFactor])) hbase) (by norm_num)) hfin


end Erdos1052.WeightedFiber

open scoped BigOperators

namespace Erdos1052.HigherCertificate

theorem support_budget (S U : Finset ℕ) (hfixed : fixed ⊆ S)
    (hk : S.card = 5 ∨ S.card = 6)
    (hmin : ∀ p ∈ S, S.card + 3 ≤ p)
    (hlower : ∀ p ∈ S, (if S.card = 5 then 4538 else 5157) ≤ p)
    (hcost : (∑ p ∈ S \ fixed, reciprocal S.card p) <
      (if S.card = 5 then 220733 else 194241) / (1000000000 : ℚ))
    (hsum : (∑ p ∈ S, 1 / ((p : ℚ) - 1)) ≤ 1 / 4000)
    (hprime : ∀ p ∈ S, p.Prime)
    (hcover5 : ∀ u : ℕ, 4538 ≤ u → u < 30000 → u.Prime →
      ∃ pair ∈ pairs5, pair.1 * (u - 5 - 2) ≤ scale ∧
        FourthCertificate.leafIncrement u ≤ (pair.2 : ℚ) / scale)
    (hcover6 : ∀ u : ℕ, 5157 ≤ u → u < 30000 → u.Prime →
      ∃ pair ∈ pairs6, pair.1 * (u - 6 - 2) ≤ scale ∧
        FourthCertificate.leafIncrement u ≤ (pair.2 : ℚ) / scale)
    (hU : ∀ u ∈ U, u ≠ 0 ∧ u ≠ 1 ∧ ∀ p : ℕ, p.Prime → p ∣ u → p ∈ S) :
    ∑ u ∈ U, weight S u ≤ 257 / 1000000 := by
  rcases hk with h5 | h6
  · have hh := budget 5 220732 2 257000 4538 pairs5 S U hfixed h5
      (by simpa [h5] using hmin) (by simpa [h5] using hlower) (by decide)
      hprime (by norm_num [h5, scale] at hcost ⊢; exact hcost) hsum hcover5
      (by decide) (by rw [maxScore5]; decide) hU
    norm_num [scale] at hh ⊢
    exact hh
  · have hh := budget 6 194240 3 257000 5157 pairs6 S U hfixed h6
      (by simpa [h6] using hmin) (by simpa [h6] using hlower) (by decide)
      hprime (by norm_num [h6, scale] at hcost ⊢; exact hcost) hsum hcover6
      (by decide) (by rw [maxScore6]; decide) hU
    norm_num [scale] at hh ⊢
    exact hh


end Erdos1052.HigherCertificate

open scoped BigOperators

namespace Erdos1052.TerminalBounds
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1 hiding H1 H2
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1 hiding H1 H2 H3
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1.Erdos1052C7
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1.Erdos1052C9
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1.Erdos1052C11
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1.Erdos1052C16

open Erdos1052.WeightedFiber

open Erdos1052.HigherCertificate

private theorem support_card_cases {k : ℕ} (hlo : 4 ≤ k) (hhi : k ≤ 6) (hfour : k ≠ 4) :
    k = 5 ∨ k = 6 := by omega

theorem higher_impossible_of_not_simple
    {n : ℕ} {S : Finset ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n)
    (hadm1 : ∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z)
    (hadm2 : ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097)
    (hcard : 4 ≤ S.card ∧ S.card ≤ 6) (hF : 65537 ^ 2 ∣ n) (hM : 414721 ^ 2 ∣ n)
    (ha32 : padicValNat 2 n % 32 = 16) (ha5 : 5 ∣ padicValNat 2 n)
    (hthick : 2501 / 2500 < ∏ z ∈ S, (1 + 5 / (z : ℚ)))
    (hout : ¬ 7927 ∣ n ∨ 7927 ∈ S)
    (h3 : 3 ∣ n) (h5 : 5 ∣ n) (h7 : 7 ∣ n) (h19 : 19 ∣ n) (h31 : 31 ∣ n)
    (h223 : 223 ∣ n) (h991 : 991 ∣ n) (h1783 : 1783 ∣ n)
    (hm : 48 ≤ padicValNat 2 n)
    (hsmall : ∀ q, q.Prime → q ∣ n → q < 1899 →
      q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31 ∨ q = 223 ∨ q = 991 ∨ q = 1783)
    (hcover5 : ∀ u : ℕ, 4538 ≤ u → u < 30000 → u.Prime →
      ∃ pair ∈ HigherCertificate.pairs5, pair.1 * (u - 5 - 2) ≤ HigherCertificate.scale ∧
        FourthCertificate.leafIncrement u ≤ (pair.2 : ℚ) / HigherCertificate.scale)
    (hcover6 : ∀ u : ℕ, 5157 ≤ u → u < 30000 → u.Prime →
      ∃ pair ∈ HigherCertificate.pairs6, pair.1 * (u - 6 - 2) ≤ HigherCertificate.scale ∧
        FourthCertificate.leafIncrement u ≤ (pair.2 : ℚ) / HigherCertificate.scale) :
    False := by
  by_cases hfour : S.card = 4
  · exact four_impossible_of_not_simple h hS hadm1 hadm2 hfour hF hM ha32 ha5 hthick hout
      h3 h5 h7 h19 h31 h223 h991 h1783 hm hsmall
  have hk := support_card_cases hcard.1 hcard.2 hfour
  have h2 : 2 ∣ n := dvd_of_one_le_padicValNat (p := 2) (n := n)
    ((by decide : 1 ≤ 48).trans hm)
  have hNS : ∀ z ∈ S, z.Prime ∧ 128 ≤ z ∧ S.card + 3 ≤ z :=
    fun z hz => ⟨((hS z).mp hz).1, hadm1 z hz⟩
  have hNb := adm_ge_2100 hNS hadm2
  have hY := adm_hY hNS hadm2
  obtain ⟨K, K', P, hP, hK, hKK1, hKr0, E, hmem⟩ := setup7 h hS h2
  have hKr : (K' : ℚ) / K ≤ 1 + 1 / (2097 * 2100) :=
    hKr0.trans (kk_bound subset_rfl hNb hY)
  obtain ⟨_, _, S2, _, _, _, _, _⟩ := facts hP hK E
  have mem (q : ℕ) (hq : q.Prime) (hqn : q ∣ n) (hlt : q < 2100) (hq2 : q ≠ 2) : q ∈ P :=
    (hmem q).mpr ⟨hq, hq2, hqn, big_notMem hNb hlt⟩
  have m3 := mem 3 (by norm_num) h3 (by norm_num) (by norm_num)
  have m5 := mem 5 (by norm_num) h5 (by norm_num) (by norm_num)
  have m7 := mem 7 (by norm_num) h7 (by norm_num) (by norm_num)
  have m19 := mem 19 (by norm_num) h19 (by norm_num) (by norm_num)
  have m31 := mem 31 (by norm_num) h31 (by norm_num) (by norm_num)
  have m223 := mem 223 (by norm_num) h223 (by norm_num) (by norm_num)
  have m991 := mem 991 (by norm_num) h991 (by norm_num) (by norm_num)
  have m1783 := mem 1783 (by norm_num) h1783 (by norm_num) (by norm_num)
  have T3 : ∀ p ∈ P, 3 ∣ p + 1 → p = 5 := fun p hp hd =>
    S2 3 (by norm_num) (by norm_num) (big_notMem hNb (by norm_num)) p hp 5 m5 hd (by norm_num)
  have T5 : ∀ p ∈ P, 5 ∣ p + 1 → p = 19 := fun p hp hd =>
    S2 5 (by norm_num) (by norm_num) (big_notMem hNb (by norm_num)) p hp 19 m19 hd (by norm_num)
  have hcat : ∀ q ∈ P, q < 1899 →
      q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31 ∨ q = 223 ∨ q = 991 ∨ q = 1783 := by
    intro q hq hlt
    obtain ⟨hqp, hq2, hqn, _⟩ := (hmem q).mp hq
    exact (hsmall q hqp hqn hlt).resolve_left hq2
  have n607 : 607 ∉ P := by
    intro hx
    obtain ⟨hp, _, hd, _⟩ := (hmem 607).mp hx
    have hc := hsmall 607 hp hd (by norm_num)
    norm_num at hc
  have n7927 : 7927 ∉ P := by
    intro hp
    have hx := (hmem 7927).mp hp
    rcases hout with hn | hn
    · exact hn hx.2.2.1
    · exact hx.2.2.2 hn
  have h61 : ¬ 61 ∣ n := by
    intro h61
    have hh := hsmall 61 (by norm_num) h61 (by decide)
    norm_num at hh
  have hL := force_large_prime h hS hadm1 hadm2 ha32 ha5 h61
  have hFmem := (hS 65537).mpr
    ⟨OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R2.prime_65537, by decide, hF⟩
  have hMmem := (hS 414721).mpr
    ⟨OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R2.prime_414721, by decide, hM⟩
  have hfixed : fixed ⊆ S := by
    intro p hp
    simp only [fixed, Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl | rfl <;> assumption
  have hmin : ∀ p ∈ S, S.card + 3 ≤ p := fun p hp => (hadm1 p hp).2
  have hAtom (p : ℕ) : atom S.card p = ((p : ℚ) + 1) / ((p : ℚ) - 2 - (S.card : ℚ)) := by
    unfold atom
    congr 1
    ring
  have hadm' : ∏ p ∈ S, atom S.card p ≤ 2101 / 2097 := by
    simpa only [hAtom] using hadm2
  obtain ⟨hlower, hcost, hsum⟩ := cost_caps hk S hfixed hmin hadm'
  have h4538 (p : ℕ) (hp : p ∈ S) : 4538 ≤ p := by
    by_cases hfive : S.card = 5
    · simpa [hfive] using hlower p hp
    · exact (by decide : 4538 ≤ 5157).trans (by simpa [hfive] using hlower p hp)
  refine node_out_higher hP hNS h4538 ?_ hK hKr hKK1 E
    ((by decide : 20 ≤ 48).trans hm) T3 T5 hcat m3 m5 m7 m19 m31 m223 m991 m1783 n607 n7927
  intro U hU
  exact support_budget S U hfixed hk hmin hlower hcost hsum (fun p hp => (hNS p hp).1)
    hcover5 hcover6 hU


end Erdos1052.TerminalBounds

namespace Erdos1052.HigherCertificate

set_option maxRecDepth 100000 in
set_option maxHeartbeats 3000000 in
theorem block5_0 (j : ℕ) (hlo : 0 ≤ j) (hhi : j < 24) :
    roundedChunk pairs5 5 4539 j = true := by
  interval_cases j <;> decide +kernel

end Erdos1052.HigherCertificate

namespace Erdos1052.HigherCertificate

set_option maxRecDepth 100000 in
set_option maxHeartbeats 3000000 in
theorem block5_24 (j : ℕ) (hlo : 24 ≤ j) (hhi : j < 48) :
    roundedChunk pairs5 5 4539 j = true := by
  interval_cases j <;> decide +kernel

end Erdos1052.HigherCertificate

namespace Erdos1052.HigherCertificate

set_option maxRecDepth 100000 in
set_option maxHeartbeats 3000000 in
theorem block5_48 (j : ℕ) (hlo : 48 ≤ j) (hhi : j < 72) :
    roundedChunk pairs5 5 4539 j = true := by
  interval_cases j <;> decide +kernel

end Erdos1052.HigherCertificate

namespace Erdos1052.HigherCertificate

set_option maxRecDepth 100000 in
set_option maxHeartbeats 3000000 in
theorem block5_72 (j : ℕ) (hlo : 72 ≤ j) (hhi : j < 96) :
    roundedChunk pairs5 5 4539 j = true := by
  interval_cases j <;> decide +kernel

end Erdos1052.HigherCertificate

namespace Erdos1052.HigherCertificate

set_option maxRecDepth 100000 in
set_option maxHeartbeats 3000000 in
theorem block5_96 (j : ℕ) (hlo : 96 ≤ j) (hhi : j < 120) :
    roundedChunk pairs5 5 4539 j = true := by
  interval_cases j <;> decide +kernel

end Erdos1052.HigherCertificate

namespace Erdos1052.HigherCertificate

set_option maxRecDepth 100000 in
set_option maxHeartbeats 3000000 in
theorem block5_120 (j : ℕ) (hlo : 120 ≤ j) (hhi : j < 144) :
    roundedChunk pairs5 5 4539 j = true := by
  interval_cases j <;> decide +kernel

end Erdos1052.HigherCertificate

namespace Erdos1052.HigherCertificate

set_option maxRecDepth 100000 in
set_option maxHeartbeats 3000000 in
theorem block5_144 (j : ℕ) (hlo : 144 ≤ j) (hhi : j < 168) :
    roundedChunk pairs5 5 4539 j = true := by
  interval_cases j <;> decide +kernel

end Erdos1052.HigherCertificate

namespace Erdos1052.HigherCertificate

set_option maxRecDepth 100000 in
set_option maxHeartbeats 3000000 in
theorem block5_168 (j : ℕ) (hlo : 168 ≤ j) (hhi : j < 192) :
    roundedChunk pairs5 5 4539 j = true := by
  interval_cases j <;> decide +kernel

end Erdos1052.HigherCertificate

namespace Erdos1052.HigherCertificate

set_option maxRecDepth 100000 in
set_option maxHeartbeats 3000000 in
theorem block5_192 (j : ℕ) (hlo : 192 ≤ j) (hhi : j < 216) :
    roundedChunk pairs5 5 4539 j = true := by
  interval_cases j <;> decide +kernel

end Erdos1052.HigherCertificate

namespace Erdos1052.HigherCertificate

set_option maxRecDepth 100000 in
set_option maxHeartbeats 3000000 in
theorem block5_216 (j : ℕ) (hlo : 216 ≤ j) (hhi : j < 240) :
    roundedChunk pairs5 5 4539 j = true := by
  interval_cases j <;> decide +kernel

end Erdos1052.HigherCertificate

namespace Erdos1052.HigherCertificate

set_option maxRecDepth 100000 in
set_option maxHeartbeats 3000000 in
theorem block5_240 (j : ℕ) (hlo : 240 ≤ j) (hhi : j < 264) :
    roundedChunk pairs5 5 4539 j = true := by
  interval_cases j <;> decide +kernel

end Erdos1052.HigherCertificate

namespace Erdos1052.HigherCertificate

set_option maxRecDepth 100000 in
set_option maxHeartbeats 3000000 in
theorem block5_264 (j : ℕ) (hlo : 264 ≤ j) (hhi : j < 288) :
    roundedChunk pairs5 5 4539 j = true := by
  interval_cases j <;> decide +kernel

end Erdos1052.HigherCertificate

namespace Erdos1052.HigherCertificate

set_option maxRecDepth 100000 in
set_option maxHeartbeats 3000000 in
theorem block5_288 (j : ℕ) (hlo : 288 ≤ j) (hhi : j < 312) :
    roundedChunk pairs5 5 4539 j = true := by
  interval_cases j <;> decide +kernel

end Erdos1052.HigherCertificate

namespace Erdos1052.HigherCertificate

set_option maxRecDepth 100000 in
set_option maxHeartbeats 3000000 in
theorem block5_312 (j : ℕ) (hlo : 312 ≤ j) (hhi : j < 336) :
    roundedChunk pairs5 5 4539 j = true := by
  interval_cases j <;> decide +kernel

end Erdos1052.HigherCertificate

namespace Erdos1052.HigherCertificate

set_option maxRecDepth 100000 in
set_option maxHeartbeats 3000000 in
theorem block5_336 (j : ℕ) (hlo : 336 ≤ j) (hhi : j < 360) :
    roundedChunk pairs5 5 4539 j = true := by
  interval_cases j <;> decide +kernel

end Erdos1052.HigherCertificate

namespace Erdos1052.HigherCertificate

set_option maxRecDepth 100000 in
set_option maxHeartbeats 3000000 in
theorem block5_360 (j : ℕ) (hlo : 360 ≤ j) (hhi : j < 384) :
    roundedChunk pairs5 5 4539 j = true := by
  interval_cases j <;> decide +kernel

end Erdos1052.HigherCertificate

namespace Erdos1052.HigherCertificate

set_option maxRecDepth 100000 in
set_option maxHeartbeats 3000000 in
theorem block5_384 (j : ℕ) (hlo : 384 ≤ j) (hhi : j < 398) :
    roundedChunk pairs5 5 4539 j = true := by
  interval_cases j <;> decide +kernel

end Erdos1052.HigherCertificate

namespace Erdos1052.HigherCertificate

set_option maxRecDepth 100000 in
set_option maxHeartbeats 3000000 in
theorem block6_0 (j : ℕ) (hlo : 0 ≤ j) (hhi : j < 24) :
    roundedChunk pairs6 6 5157 j = true := by
  interval_cases j <;> decide +kernel

end Erdos1052.HigherCertificate

namespace Erdos1052.HigherCertificate

set_option maxRecDepth 100000 in
set_option maxHeartbeats 3000000 in
theorem block6_24 (j : ℕ) (hlo : 24 ≤ j) (hhi : j < 48) :
    roundedChunk pairs6 6 5157 j = true := by
  interval_cases j <;> decide +kernel

end Erdos1052.HigherCertificate

namespace Erdos1052.HigherCertificate

set_option maxRecDepth 100000 in
set_option maxHeartbeats 3000000 in
theorem block6_48 (j : ℕ) (hlo : 48 ≤ j) (hhi : j < 72) :
    roundedChunk pairs6 6 5157 j = true := by
  interval_cases j <;> decide +kernel

end Erdos1052.HigherCertificate

namespace Erdos1052.HigherCertificate

set_option maxRecDepth 100000 in
set_option maxHeartbeats 3000000 in
theorem block6_72 (j : ℕ) (hlo : 72 ≤ j) (hhi : j < 96) :
    roundedChunk pairs6 6 5157 j = true := by
  interval_cases j <;> decide +kernel

end Erdos1052.HigherCertificate

namespace Erdos1052.HigherCertificate

set_option maxRecDepth 100000 in
set_option maxHeartbeats 3000000 in
theorem block6_96 (j : ℕ) (hlo : 96 ≤ j) (hhi : j < 120) :
    roundedChunk pairs6 6 5157 j = true := by
  interval_cases j <;> decide +kernel

end Erdos1052.HigherCertificate

namespace Erdos1052.HigherCertificate

set_option maxRecDepth 100000 in
set_option maxHeartbeats 3000000 in
theorem block6_120 (j : ℕ) (hlo : 120 ≤ j) (hhi : j < 144) :
    roundedChunk pairs6 6 5157 j = true := by
  interval_cases j <;> decide +kernel

end Erdos1052.HigherCertificate

namespace Erdos1052.HigherCertificate

set_option maxRecDepth 100000 in
set_option maxHeartbeats 3000000 in
theorem block6_144 (j : ℕ) (hlo : 144 ≤ j) (hhi : j < 168) :
    roundedChunk pairs6 6 5157 j = true := by
  interval_cases j <;> decide +kernel

end Erdos1052.HigherCertificate

namespace Erdos1052.HigherCertificate

set_option maxRecDepth 100000 in
set_option maxHeartbeats 3000000 in
theorem block6_168 (j : ℕ) (hlo : 168 ≤ j) (hhi : j < 192) :
    roundedChunk pairs6 6 5157 j = true := by
  interval_cases j <;> decide +kernel

end Erdos1052.HigherCertificate

namespace Erdos1052.HigherCertificate

set_option maxRecDepth 100000 in
set_option maxHeartbeats 3000000 in
theorem block6_192 (j : ℕ) (hlo : 192 ≤ j) (hhi : j < 216) :
    roundedChunk pairs6 6 5157 j = true := by
  interval_cases j <;> decide +kernel

end Erdos1052.HigherCertificate

namespace Erdos1052.HigherCertificate

set_option maxRecDepth 100000 in
set_option maxHeartbeats 3000000 in
theorem block6_216 (j : ℕ) (hlo : 216 ≤ j) (hhi : j < 240) :
    roundedChunk pairs6 6 5157 j = true := by
  interval_cases j <;> decide +kernel

end Erdos1052.HigherCertificate

namespace Erdos1052.HigherCertificate

set_option maxRecDepth 100000 in
set_option maxHeartbeats 3000000 in
theorem block6_240 (j : ℕ) (hlo : 240 ≤ j) (hhi : j < 264) :
    roundedChunk pairs6 6 5157 j = true := by
  interval_cases j <;> decide +kernel

end Erdos1052.HigherCertificate

namespace Erdos1052.HigherCertificate

set_option maxRecDepth 100000 in
set_option maxHeartbeats 3000000 in
theorem block6_264 (j : ℕ) (hlo : 264 ≤ j) (hhi : j < 288) :
    roundedChunk pairs6 6 5157 j = true := by
  interval_cases j <;> decide +kernel

end Erdos1052.HigherCertificate

namespace Erdos1052.HigherCertificate

set_option maxRecDepth 100000 in
set_option maxHeartbeats 3000000 in
theorem block6_288 (j : ℕ) (hlo : 288 ≤ j) (hhi : j < 312) :
    roundedChunk pairs6 6 5157 j = true := by
  interval_cases j <;> decide +kernel

end Erdos1052.HigherCertificate

namespace Erdos1052.HigherCertificate

set_option maxRecDepth 100000 in
set_option maxHeartbeats 3000000 in
theorem block6_312 (j : ℕ) (hlo : 312 ≤ j) (hhi : j < 336) :
    roundedChunk pairs6 6 5157 j = true := by
  interval_cases j <;> decide +kernel

end Erdos1052.HigherCertificate

namespace Erdos1052.HigherCertificate

set_option maxRecDepth 100000 in
set_option maxHeartbeats 3000000 in
theorem block6_336 (j : ℕ) (hlo : 336 ≤ j) (hhi : j < 360) :
    roundedChunk pairs6 6 5157 j = true := by
  interval_cases j <;> decide +kernel

end Erdos1052.HigherCertificate

namespace Erdos1052.HigherCertificate

set_option maxRecDepth 100000 in
set_option maxHeartbeats 3000000 in
theorem block6_360 (j : ℕ) (hlo : 360 ≤ j) (hhi : j < 384) :
    roundedChunk pairs6 6 5157 j = true := by
  interval_cases j <;> decide +kernel

end Erdos1052.HigherCertificate

namespace Erdos1052.HigherCertificate

set_option maxRecDepth 100000 in
set_option maxHeartbeats 3000000 in
theorem block6_384 (j : ℕ) (hlo : 384 ≤ j) (hhi : j < 389) :
    roundedChunk pairs6 6 5157 j = true := by
  interval_cases j <;> decide +kernel

end Erdos1052.HigherCertificate

namespace Erdos1052.HigherCertificate

open FourthCertificate

theorem screen5 (j : ℕ) (hj : j < 398) :
    roundedChunk pairs5 5 4539 j = true := by
  by_cases h24 : j < 24
  · exact block5_0 j (by omega) h24
  by_cases h48 : j < 48
  · exact block5_24 j (by omega) h48
  by_cases h72 : j < 72
  · exact block5_48 j (by omega) h72
  by_cases h96 : j < 96
  · exact block5_72 j (by omega) h96
  by_cases h120 : j < 120
  · exact block5_96 j (by omega) h120
  by_cases h144 : j < 144
  · exact block5_120 j (by omega) h144
  by_cases h168 : j < 168
  · exact block5_144 j (by omega) h168
  by_cases h192 : j < 192
  · exact block5_168 j (by omega) h192
  by_cases h216 : j < 216
  · exact block5_192 j (by omega) h216
  by_cases h240 : j < 240
  · exact block5_216 j (by omega) h240
  by_cases h264 : j < 264
  · exact block5_240 j (by omega) h264
  by_cases h288 : j < 288
  · exact block5_264 j (by omega) h288
  by_cases h312 : j < 312
  · exact block5_288 j (by omega) h312
  by_cases h336 : j < 336
  · exact block5_312 j (by omega) h336
  by_cases h360 : j < 360
  · exact block5_336 j (by omega) h360
  by_cases h384 : j < 384
  · exact block5_360 j (by omega) h384
  exact block5_384 j (by omega) hj

theorem covered_prime5 (p : ℕ) (hlo : 4538 ≤ p) (hhi : p < 30000)
    (hp : p.Prime) : ∃ pair ∈ pairs5, pair.1 * (p - 5 - 2) ≤ scale ∧
      leafIncrement p ≤ (pair.2 : ℚ) / scale := by
  have hodd : p % 2 = 1 := by
    rcases hp.eq_two_or_odd with h | h
    · omega
    · exact h
  exact of_rounded_chunk screen5 hp.two_le (by omega) (by omega) hodd (by decide) hhi
    (trial_of_prime hp (by omega))

theorem screen6 (j : ℕ) (hj : j < 389) :
    roundedChunk pairs6 6 5157 j = true := by
  by_cases h24 : j < 24
  · exact block6_0 j (by omega) h24
  by_cases h48 : j < 48
  · exact block6_24 j (by omega) h48
  by_cases h72 : j < 72
  · exact block6_48 j (by omega) h72
  by_cases h96 : j < 96
  · exact block6_72 j (by omega) h96
  by_cases h120 : j < 120
  · exact block6_96 j (by omega) h120
  by_cases h144 : j < 144
  · exact block6_120 j (by omega) h144
  by_cases h168 : j < 168
  · exact block6_144 j (by omega) h168
  by_cases h192 : j < 192
  · exact block6_168 j (by omega) h192
  by_cases h216 : j < 216
  · exact block6_192 j (by omega) h216
  by_cases h240 : j < 240
  · exact block6_216 j (by omega) h240
  by_cases h264 : j < 264
  · exact block6_240 j (by omega) h264
  by_cases h288 : j < 288
  · exact block6_264 j (by omega) h288
  by_cases h312 : j < 312
  · exact block6_288 j (by omega) h312
  by_cases h336 : j < 336
  · exact block6_312 j (by omega) h336
  by_cases h360 : j < 360
  · exact block6_336 j (by omega) h360
  by_cases h384 : j < 384
  · exact block6_360 j (by omega) h384
  exact block6_384 j (by omega) hj

theorem covered_prime6 (p : ℕ) (hlo : 5157 ≤ p) (hhi : p < 30000)
    (hp : p.Prime) : ∃ pair ∈ pairs6, pair.1 * (p - 6 - 2) ≤ scale ∧
      leafIncrement p ≤ (pair.2 : ℚ) / scale := by
  have hodd : p % 2 = 1 := by
    rcases hp.eq_two_or_odd with h | h
    · omega
    · exact h
  exact of_rounded_chunk screen6 hp.two_le (by omega) (by omega) hodd (by decide) hhi
    (trial_of_prime hp (by omega))

end Erdos1052.HigherCertificate

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R2_H1_R1.H1 := by
  refine ⟨0, ?_⟩
  intro n h _ S hS hadm1 hadm2 _ h3 h5 h7 h19 _ _ _ h31 hsmall h223 h991 h1783 hm
    hthick _ ha32 hF _ _ _ _ ha5 hM hcardlo hout hcardhi
  exact (Erdos1052.TerminalBounds.higher_impossible_of_not_simple h hS hadm1 hadm2
    ⟨hcardlo, hcardhi⟩ hF hM ha32 ha5 hthick hout h3 h5 h7 h19 h31 h223 h991 h1783 hm hsmall
    Erdos1052.HigherCertificate.covered_prime5 Erdos1052.HigherCertificate.covered_prime6).elim
