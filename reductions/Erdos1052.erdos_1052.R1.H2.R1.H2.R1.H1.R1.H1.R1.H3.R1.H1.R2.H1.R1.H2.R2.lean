import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R2_H1_R1

-- Reduction Erdos1052.erdos_1052.R1.H2.R1.H2.R1.H1.R1.H1.R1.H3.R1.H1.R2.H1.R1.H2.R2 of step Erdos1052.erdos_1052.R1.H2.R1.H2.R1.H1.R1.H1.R1.H3.R1.H1.R2.H1.R1.H2
-- Credit: @perturbedmuffin
-- The namespaces Erdos1052.PathEnvelope through Erdos1052.TerminalBounds.high_impossible_of_simple below are
-- copied unchanged from the merged reduction Erdos1052.erdos_1052.R1.H2.R1.H2.R1.H1.R1.H1.R1.H3.R1.H1.R2.H1.R1.H2.R1 by @bioshazard (pull request 65285).
-- SimpleParent19Screen.parent_candidates_with_extra is copied from the merged size-four proof of
-- Erdos1052.erdos_1052.R1.H2.R1.H2.R1.H1.R1.H1.R1.H3.R1.H1.R2.H1.R1.H2.R1.H1 by @bioshazard (pull request 75264).
-- New here: MidBudget, simple_mid_leaves, balance_bound_mid, node_simple_mid and mid_impossible_of_simple, which
-- rule out every case with at least five powerful odd primes in which 8191 is not a simple prime of n.

namespace Erdos1052.PathEnvelope

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1

private def generic (p : ℕ) : ℚ := ((p : ℚ) + 1) / ((p : ℚ) - 1)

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

private def weight (children : ℕ → List ℕ) (tail : ℕ → ℕ) : ℕ → ℕ → ℚ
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

private def trialDivisors : List ℕ :=
  [3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 53, 59, 61, 67, 73, 79,
   83, 113, 127, 131, 137, 149, 173, 193, 199, 211, 257, 281, 383, 499, 547, 673,
   827, 829, 1087, 1151, 1951, 2017]

private def passesTrial (p : ℕ) : Bool := trialDivisors.all fun d => p % d != 0

private def generic (p : ℕ) : ℚ := ((p : ℚ) + 1) / ((p : ℚ) - 1)

private def pathWeight : ℕ → ℕ → ℚ
  | 0, p => generic p
  | depth + 1, p =>
    let candidates := [1, 3, 5, 7].map fun j => 2 ^ j * p - 1
    let bounds := (candidates.filter passesTrial).map (pathWeight depth)
    (1 + 1 / (p : ℚ)) * bounds.foldl max (generic (512 * p - 1))

private def leafIncrement (u : ℕ) : ℚ :=
  let evenStart := u % 3 != 1
  let powers := if evenStart then [2, 4, 6, 8, 10] else [1, 3, 5, 7, 9]
  let cutoff : ℕ := (if evenStart then 4096 else 2048) * u
  let candidates := (powers.map fun j => 2 ^ j * u - 1).filter passesTrial
  ((candidates.map (pathWeight 2)).prod *
    (3 * (cutoff : ℚ) / (3 * (cutoff : ℚ) - 8))) - 1

end Erdos1052.FourthCertificate

open scoped BigOperators

namespace Erdos1052.WeightedFiber

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1.Erdos1052C11
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1.Erdos1052C7

private def generic (p : ℕ) : ℚ := ((p : ℚ) + 1) / ((p : ℚ) - 1)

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

private def children (p : ℕ) : List ℕ :=
  ([1, 3, 5, 7].map fun j => 2 ^ j * p - 1).filter passesTrial

private def cutoff (p : ℕ) : ℕ := 512 * p - 1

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

private def capped (β : ℕ → ℚ) (p : ℕ) : ℚ :=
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

namespace Erdos1052.HigherCertificate

private def fixed : Finset ℕ := {65537, 414721, 44479210368001}
private def reciprocal (k p : ℕ) : ℚ := 1 / ((p : ℚ) - k - 2)
private def atom (k p : ℕ) : ℚ := ((p : ℚ) + 1) / ((p : ℚ) - k - 2)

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

private def scale : ℕ := 1000000000

open FourthCertificate WeightedFiber
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1.Erdos1052C11

private def sharpen (S : Finset ℕ) (u : ℕ) : Prop :=
  u ∈ S ∧ (u < 30000 ∨ u = 65537 ∨ u = 414721)

private instance (S : Finset ℕ) (u : ℕ) : Decidable (sharpen S u) :=
  inferInstanceAs (Decidable (_ ∧ (_ ∨ _ ∨ _)))

private def weight (S : Finset ℕ) (u : ℕ) : ℚ :=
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

end Erdos1052.WeightedFiber

open scoped BigOperators

namespace Erdos1052.SimpleAbundanceFloor

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1

/-- A finite set of forced simple primes excludes every further simple prime below
the explicit floor given by its two products. -/
theorem free_prime_floor {m K K' : ℕ} {P A : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (hK : 0 < K) (hKK : K ≤ K')
    (hE : (2 ^ m + 1) * K' * ∏ p ∈ P, (p + 1) =
      2 ^ (m + 1) * K * ∏ p ∈ P, p)
    (hA : A ⊆ P) {p k : ℕ} (hp : p ∈ P) (hfree : p ∉ A)
    (hbound : 2 * (k - 1) * (∏ r ∈ A, r) ≤ k * (∏ r ∈ A, (r + 1))) :
    k ≤ p := by
  classical
  have hab := S_abund hP hK hKK hE (Finset.insert_subset hp hA)
  rw [Finset.prod_insert hfree, Finset.prod_insert hfree] at hab
  let a := ∏ r ∈ A, (r + 1)
  let b := ∏ r ∈ A, r
  change (p + 1) * a < 2 * (p * b) at hab
  change 2 * (k - 1) * b ≤ k * a at hbound
  have hb : 0 < b := Finset.prod_pos fun r hr => (hP r (hA hr)).1.pos
  have hδ : a < 2 * b := by
    by_contra! h
    have h' := Nat.mul_le_mul_right p h
    nlinarith only [h', hab, Nat.zero_le a]
  by_contra! hlt
  have hle : p ≤ k - 1 := Nat.le_sub_one_of_lt hlt
  have hk : k - 1 + 1 = k := Nat.sub_add_cancel (by omega)
  have hmono := Nat.mul_le_mul_right (k - 1 - p) (Nat.le_of_lt hδ)
  have he := Nat.sub_add_cancel hle
  nlinarith only [hab, hbound, hk, hmono, he]

private def smallSimple : Finset ℕ := {3, 5, 7, 19, 31, 223, 991, 1783, 7927}

theorem smallSimple_witness :
    2 * (2497 - 1) * (∏ r ∈ smallSimple, r) ≤ 2497 * (∏ r ∈ smallSimple, (r + 1)) := by
  decide

end Erdos1052.SimpleAbundanceFloor

namespace Erdos1052.SimpleParent19Screen

private def divisors : List ℕ :=
  [3, 5, 7, 11, 13, 17, 19, 23, 29, 37, 41, 47, 53, 59, 61, 67, 71, 73, 79, 89,
   157, 163, 173, 211, 227, 263, 277, 397]

private def forbidden : List ℕ :=
  [11, 17, 23, 29, 41, 43, 47, 53, 59, 151, 181, 257, 359, 409, 439, 619, 911, 983,
   1061, 1297, 1553, 1867]

private def passes (p : ℕ) : Bool :=
  divisors.all (fun d => p % d != 0) &&
  forbidden.all (fun d => (p + 1) % d != 0) &&
  (p == 19 || (p + 1) % 5 != 0) &&
  (p == 223 || (p + 1) % 7 != 0) &&
  (p == 991 || (p + 1) % 31 != 0)

theorem allowed {p : ℕ} (hp : p.Prime) (hlarge : 1783 ≤ p)
    (hnot : ∀ d ∈ forbidden, ¬ d ∣ p + 1)
    (h5 : 5 ∣ p + 1 → p = 19) (h7 : 7 ∣ p + 1 → p = 223) (h31 : 31 ∣ p + 1 → p = 991) :
    passes p = true := by
  have hbounds : divisors.all (fun d => decide (1 < d ∧ d ≤ 397)) = true := by decide
  have hprime : divisors.all (fun d => p % d != 0) = true := by
    apply List.all_eq_true.mpr
    intro d hd
    have hc := List.all_eq_true.mp hbounds d hd
    simp only [decide_eq_true_eq] at hc
    apply bne_iff_ne.mpr
    intro he
    have hcases := (Nat.dvd_prime hp).mp (Nat.dvd_of_mod_eq_zero he)
    omega
  have hsv : forbidden.all (fun d => (p + 1) % d != 0) = true := by
    exact List.all_eq_true.mpr fun d hd =>
      bne_iff_ne.mpr fun he => hnot d hd (Nat.dvd_of_mod_eq_zero he)
  simp only [passes, hprime, hsv, Bool.true_and, Bool.and_eq_true, Bool.or_eq_true,
    beq_iff_eq, bne_iff_ne]
  exact ⟨⟨or_iff_not_imp_right.mpr (fun hd => h5 (Nat.dvd_of_mod_eq_zero (not_not.mp hd))),
    or_iff_not_imp_right.mpr (fun hd => h7 (Nat.dvd_of_mod_eq_zero (not_not.mp hd)))⟩,
    or_iff_not_imp_right.mpr (fun hd => h31 (Nat.dvd_of_mod_eq_zero (not_not.mp hd)))⟩

private def test (r : ℕ) : Bool :=
  decide (6316 ≤ r) || !(passes r && passes (38 * r - 1)) || (r == 6073 || r == 6121)

private def chunk (j : ℕ) : Bool :=
  (List.range 32).all fun i => test (2497 + 2 * (32 * j + i))

set_option maxRecDepth 50000 in
set_option maxHeartbeats 1200000 in
theorem all_chunks (j : ℕ) (hj : j < 60) : chunk j = true := by
  interval_cases j <;> decide +kernel

theorem two_candidates {r : ℕ} (hlo : 2497 ≤ r) (hhi : r < 6316) (hodd : r % 2 = 1)
    (hr : passes r = true) (hp : passes (38 * r - 1) = true) :
    r = 6073 ∨ r = 6121 := by
  let i := (r - 2497) / 2
  let j := i / 32
  let s := i % 32
  have hh : r = 2497 + 2 * (32 * j + s) := by
    dsimp [i, j, s]
    omega
  have hj : j < 60 := by dsimp [i, j]; omega
  have hs : s < 32 := Nat.mod_lt _ (by decide)
  have ht := List.all_eq_true.mp (all_chunks j hj) s (List.mem_range.mpr hs)
  change test (2497 + 2 * (32 * j + s)) = true at ht
  rw [← hh] at ht
  simpa [test, hr, hp, Bool.or_eq_true, show ¬6316 ≤ r by omega] using ht

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1.Erdos1052C9

set_option maxHeartbeats 1000000 in
theorem parent_candidates {p : ℕ} (hp : p.Prime) (hlo : 67753 ≤ p) (hhi : p < 240000)
    (hd : 19 ∣ p + 1) (hsq : ¬ 19 * 19 ∣ p + 1) (hp3 : p % 3 = 1)
    (hpass : passes p = true)
    (hmin : ∀ r : ℕ, r.Prime → r ≠ 2 → r ≠ 19 → r ∣ p + 1 → r = 1783 ∨ 2497 ≤ r)
    (hsmall : ∀ r : ℕ, r.Prime → r ≠ 2 → r ≠ 19 → r ∣ p + 1 →
      r < 6316 → passes r = true ∧ r % 3 = 1) :
    p = 230773 ∨ p = 232597 := by
  obtain ⟨e, m, hodd, he⟩ := split_odd hp (by omega : p ≠ 2)
    (by decide : Nat.Coprime 2 19) hd
  norm_num at he
  have hm19 : ¬ 19 ∣ m := by
    rintro ⟨d, hm⟩
    apply hsq
    exact ⟨2 * 2 ^ e * d, by rw [he, hm]; ring⟩
  have hdiv : m ∣ p + 1 := ⟨38 * 2 ^ e, by rw [he]; ring⟩
  have hmSmall : m < 6316 := by
    have hx := Nat.le_mul_of_pos_left m (Nat.one_le_two_pow (n := e))
    omega
  by_cases hm1 : m = 1
  · simp only [hm1, mul_one] at he
    have hel : 11 ≤ e := by
      by_contra! h
      have hx := Nat.pow_le_pow_right (by decide : 0 < 2) (show e ≤ 10 by omega)
      norm_num at hx
      omega
    have heh : e < 13 := by
      by_contra! h
      have hx := Nat.pow_le_pow_right (by decide : 0 < 2) h
      norm_num at hx
      omega
    interval_cases e <;> norm_num at he
    · omega
    · have hp' : p = 155647 := by omega
      subst p
      norm_num at hp
  obtain ⟨r, t, hr, hr2, hmt, ht⟩ := odd_prime_factor hodd hm1
  have hrdm : r ∣ m := ⟨t, hmt⟩
  have hr19 : r ≠ 19 := fun h => hm19 (h ▸ hrdm)
  have hrd := hrdm.trans hdiv
  have hrlo : 1783 ≤ r := by rcases hmin r hr hr2 hr19 hrd with h | h <;> omega
  have ht1 : t = 1 := by
    by_contra ht1
    have hto : Odd t := by
      apply Nat.not_even_iff_odd.mp
      intro heven
      exact (Nat.not_even_iff_odd.mpr hodd) (even_iff_two_dvd.mpr
        (dvd_trans (even_iff_two_dvd.mp heven) ⟨r, by rw [hmt, mul_comm]⟩))
    obtain ⟨s, l, hs, hs2, htl, hl⟩ := odd_prime_factor hto ht1
    have hstd : s ∣ t := ⟨l, htl⟩
    have hsdm := hstd.trans (show t ∣ m from ⟨r, by rw [hmt, mul_comm]⟩)
    have hs19 : s ≠ 19 := fun h => hm19 (h ▸ hsdm)
    have hslo : 1783 ≤ s := by rcases hmin s hs hs2 hs19 (hsdm.trans hdiv) with h | h <;> omega
    have hsl := Nat.le_of_dvd (show 0 < t by omega) hstd
    have hprod := Nat.mul_le_mul hrlo (hslo.trans hsl)
    norm_num at hprod
    rw [← hmt] at hprod
    omega
  have hm : m = r := by simpa [ht1] using hmt
  have hrhi : r < 6316 := by rwa [hm] at hmSmall
  have hgood := hsmall r hr hr2 hr19 hrd hrhi
  have hes : e < 2 := by
    by_contra! h
    have hx := Nat.pow_le_pow_right (by decide : 0 < 2) h
    norm_num at hx
    have hmul := Nat.mul_le_mul hx hrlo
    norm_num at hmul
    rw [hm] at he
    omega
  rw [hm] at he
  interval_cases e <;> norm_num at he
  · rcases hmin r hr hr2 hr19 hrd with rfl | hrlo'
    · have hp' : p = 67753 := by omega
      subst p
      norm_num at hp
    · have hp' : p = 38 * r - 1 := by omega
      have hodd' : r % 2 = 1 := by rw [hm] at hodd; exact Nat.odd_iff.mp hodd
      rcases two_candidates hrlo' hrhi hodd' hgood.1 (hp' ▸ hpass) with rfl | rfl <;>
        norm_num at he <;> omega
  · omega

theorem small_path_caps :
    FourthCertificate.pathWeight 2 230773 ≤ FourthCertificate.generic 240000 ∧
      FourthCertificate.pathWeight 2 232597 ≤ FourthCertificate.generic 240000 := by
  decide +kernel



end Erdos1052.SimpleParent19Screen

namespace Erdos1052.SimpleParent1783

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1.Erdos1052C9
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1.Erdos1052C16

theorem candidates {p : ℕ} (hp : p.Prime) (hmod : p % 3 = 1)
    (hd : 1783 ∣ p + 1) (hsq : ¬ 1783 * 1783 ∣ p + 1)
    (hmin : ∀ r : ℕ, r.Prime → r ≠ 2 → r ∣ p + 1 → 1783 ≤ r) :
    p = 228223 ∨ 912895 ≤ p := by
  have hlo := T1783w hp hd hsq hmin
  by_cases hbig : 912895 ≤ p
  · exact Or.inr hbig
  left
  obtain ⟨e, m, ho, he⟩ := split_odd hp (by omega : p ≠ 2)
    (by decide : Nat.Coprime 2 1783) hd
  norm_num at he
  have hm : m = 1 := by
    by_contra h
    obtain ⟨r, t, hr, hr2, rfl, ht⟩ := odd_prime_factor ho h
    have hrd : r ∣ p + 1 := ⟨3566 * (2 ^ e * t), by rw [he]; ring⟩
    have hge := hmin r hr hr2 hrd
    have hle : 1783 ≤ 2 ^ e * (r * t) :=
      hge.trans ((Nat.le_mul_of_pos_right r ht).trans
        (Nat.le_mul_of_pos_left _ (Nat.one_le_two_pow (n := e))))
    omega
  rw [hm, mul_one] at he
  have hel : 6 ≤ e := by
    by_contra! h
    have hle := Nat.pow_le_pow_right (by decide : 0 < 2) (show e ≤ 5 by omega)
    norm_num at hle
    omega
  have heh : e < 8 := by
    by_contra! h
    have hle := Nat.pow_le_pow_right (by decide : 0 < 2) h
    norm_num at hle
    omega
  interval_cases e <;> norm_num at he <;> omega


end Erdos1052.SimpleParent1783

namespace Erdos1052.SimplePath

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1.Erdos1052C9
open Erdos1052.PathEnvelope

private def trialDivisors : List ℕ := 181 :: 233 :: FourthCertificate.trialDivisors

private def passesTrial (p : ℕ) : Bool := trialDivisors.all fun d => p % d != 0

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

private def children (p : ℕ) : List ℕ :=
  ([1, 3, 5, 7].map fun j => 2 ^ j * p - 1).filter passesTrial

private def cutoff (p : ℕ) : ℕ := 512 * p - 1

private def pathWeight (d p : ℕ) : ℚ := weight children cutoff d p

theorem path_eq (d p : ℕ) : pathWeight d p = weight children cutoff d p := rfl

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

private def capped (β : ℕ → ℚ) (p : ℕ) : ℚ :=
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

theorem capped_step_of {β : ℕ → ℚ} {p c : ℕ}
    (hp : p.Prime) (hp2 : p ≠ 2) (hc : c.Prime) (hc2 : c ≠ 2)
    (hd : c ∣ p + 1)
    (hold : (1 + 1 / (c : ℚ)) * capped β p ≤ β c)
    (hp5 : 3 ∣ p + 1 → p = 5) (hc5 : 3 ∣ c + 1 → c = 5)
    (hother : 3931 ≤ c → ∀ r : ℕ, r.Prime → r ≠ 2 → r ∣ p + 1 → 3931 ≤ r) :
    (1 + 1 / (c : ℚ)) * capped β p ≤ capped β c := by
  have hpos : 0 ≤ 1 + 1 / (c : ℚ) := by positivity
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

theorem children_subset (p : ℕ) : ∀ c ∈ children p, c ∈ FourthCertificate.children p := by
  intro c hc
  obtain ⟨hm, hp⟩ := List.mem_filter.mp hc
  exact List.mem_filter.mpr ⟨hm, by
    change passesTrial c = true at hp
    simp only [passesTrial, trialDivisors, List.all_cons, Bool.and_eq_true] at hp
    exact hp.2.2⟩

theorem path_le_old (d p : ℕ) : pathWeight d p ≤ FourthCertificate.pathWeight d p := by
  rw [path_eq, FourthCertificate.path_eq]
  induction d generalizing p with
  | zero => rfl
  | succ d ih =>
    simp only [weight]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    refine fold_max_le (init_le_fold_max _ _) ?_
    intro x hx
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hx
    exact (ih i).trans (mem_le_fold_max (List.mem_map.mpr
      ⟨i, children_subset p i hi, rfl⟩) _)


end Erdos1052.SimplePath

namespace Erdos1052.SimpleHighNumerics

open SimplePath PathEnvelope

private def continuation19 : ℚ := generic 240000
private def continuation1783 : ℚ := 1 + 4420 / 1000000000
private def mersenne8191 : ℚ := 1 + 183378 / 1000000000
private def mersenne131071 : ℚ := 1 + 7928 / 1000000000
private def mersenne524287 : ℚ := 1 + 2865 / 1000000000
private def remainingMersenne : ℚ := 8388608 / 8388604
private def smoothLimit : ℚ := 1926 / 10000000

theorem continuation1783_caps :
    pathWeight 2 228223 ≤ continuation1783 ∧ generic 912895 ≤ continuation1783 := by
  decide +kernel

theorem mersenne_caps : pathWeight 2 8191 ≤ mersenne8191 ∧
    pathWeight 2 131071 ≤ mersenne131071 ∧ pathWeight 2 524287 ≤ mersenne524287 := by
  decide +kernel

theorem balance_bound :
    ((2 ^ 48 + 1 : ℚ) / 2 ^ 48) *
      (4 / 3 * (6 / 5 * (20 / 19 * continuation19))) *
      (8 / 7 * (224 / 223 * (1784 / 1783 * continuation1783))) *
      (32 / 31 * (992 / 991 * (7928 / 7927 * generic 49955953))) *
      (mersenne8191 * mersenne131071 * mersenne524287 * remainingMersenne) *
      ((1 + 1 / (2097 * 2100)) * (1 / (1 - smoothLimit))) < 2 := by
  decide +kernel


end Erdos1052.SimpleHighNumerics

open scoped BigOperators

namespace Erdos1052.SimpleMersenneBound

open WeightedFiber
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1.Erdos1052C7
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1.Erdos1052C11

private def small : Finset ℕ := {3, 7, 31, 127, 8191, 131071, 524287}

theorem small_mem {p k : ℕ} (hp : p.Prime) (hk : p + 1 = 2 ^ k)
    (hlt : p < 8388607) : p ∈ small := by
  by_cases h₁ : p < 8191
  · have h := mersenne_small hp hk h₁
    rcases h with rfl | rfl | rfl | rfl <;> decide
  by_cases h₂ : p < 131071
  · have h := mersenne_small7 hp hk h₂
    have he : p = 8191 := by omega
    subst p
    decide
  have h := small_mersenne_tail hp hk (by omega) hlt
  rcases h with rfl | rfl <;> decide

theorem tail_factor (L : Finset ℕ) (hM : ∀ p ∈ L, ∃ k : ℕ, p + 1 = 2 ^ k)
    (hmin : ∀ p ∈ L, 8388607 ≤ p) :
    ∏ p ∈ L, (((p : ℚ) + 1) / ((p : ℚ) - 1)) ≤ (8388608 / 8388604 : ℚ) := by
  have h := tail_bound L.card L 8388607 rfl (by decide) hmin (fun p hp q hq hpq => by
    obtain ⟨j, hj⟩ := hM p hp
    obtain ⟨k, hk⟩ := hM q hq
    have hjk : j < k := by
      by_contra! h
      have hle := Nat.pow_le_pow_right (by decide : 0 < 2) h
      omega
    have hpow := Nat.pow_le_pow_right (by decide : 0 < 2) (show j + 1 ≤ k by omega)
    rw [pow_succ] at hpow
    omega)
  refine h.trans_eq ?_
  norm_num

theorem product_bound (L : Finset ℕ) (β c : ℕ → ℚ)
    (hP : ∀ p ∈ L, p.Prime) (hM : ∀ p ∈ L, ∃ k : ℕ, p + 1 = 2 ^ k)
    (hB : ∀ p ∈ L, 0 ≤ β p ∧ β p ≤ ((p : ℚ) + 1) / ((p : ℚ) - 1))
    (hcap : ∀ p ∈ L, p ∈ small → β p ≤ c p)
    (hc : ∀ p ∈ small, 1 ≤ c p) :
    (∏ p ∈ L, β p) ≤ (∏ p ∈ small, c p) * (8388608 / 8388604 : ℚ) := by
  classical
  let S := L.filter (fun p => p < 8388607)
  let T := L.filter (fun p => ¬ p < 8388607)
  have hsub : S ⊆ small := fun p hp => by
    obtain ⟨hL, hlt⟩ := Finset.mem_filter.mp hp
    obtain ⟨k, hk⟩ := hM p hL
    exact small_mem (hP p hL) hk hlt
  have hhead : (∏ p ∈ S, β p) ≤ ∏ p ∈ small, c p := by
    refine (Finset.prod_le_prod
      (fun p hp => (hB p (Finset.mem_filter.mp hp).1).1)
      (fun p hp => hcap p (Finset.mem_filter.mp hp).1 (hsub hp))).trans ?_
    exact Finset.prod_le_prod_of_subset_of_one_le hsub
      (fun p hp => zero_le_one.trans (hc p (hsub hp))) (fun p hp _ => hc p hp)
  have htail : (∏ p ∈ T, β p) ≤ (8388608 / 8388604 : ℚ) := by
    refine (Finset.prod_le_prod
      (fun p hp => (hB p (Finset.mem_filter.mp hp).1).1)
      (fun p hp => (hB p (Finset.mem_filter.mp hp).1).2)).trans ?_
    exact tail_factor T (fun p hp => hM p (Finset.mem_filter.mp hp).1)
      (fun p hp => Nat.le_of_not_gt (Finset.mem_filter.mp hp).2)
  have hsplit : (∏ p ∈ S, β p) * ∏ p ∈ T, β p = ∏ p ∈ L, β p :=
    Finset.prod_filter_mul_prod_filter_not L (fun p => p < 8388607) β
  rw [← hsplit]
  exact mul_le_mul hhead htail (Finset.prod_nonneg fun p hp => (hB p (Finset.mem_filter.mp hp).1).1)
    (Finset.prod_nonneg fun p hp => zero_le_one.trans (hc p hp))


end Erdos1052.SimpleMersenneBound

open scoped BigOperators

namespace Erdos1052.SimpleHighBudget

open HigherCertificate FourthCertificate WeightedFiber
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1.Erdos1052C11

theorem cost_cap {k : ℕ} (hk : 9 ≤ k) (S : Finset ℕ) (hfixed : fixed ⊆ S)
    (hmin : ∀ p ∈ S, k + 3 ≤ p) (hadm : ∏ p ∈ S, atom k p ≤ 2101 / 2097) :
    (∀ p ∈ S, 7000 ≤ p) ∧
      (∑ p ∈ S \ fixed, reciprocal 9 p) ≤ 141255 / (1000000000 : ℚ) ∧
      (∑ p ∈ S, 1 / ((p : ℚ) - 1)) ≤ 1 / 4000 := by
  classical
  have hm (p : ℕ) (hp : p ∈ S) : 12 ≤ p := by have := hmin p hp; omega
  have hpos (p : ℕ) (hp : p ∈ S) : (12 : ℚ) ≤ p := by exact_mod_cast hm p hp
  have hmono (p : ℕ) (hp : p ∈ S) : atom 9 p ≤ atom k p := by
    have hk' : (9 : ℚ) ≤ k := by exact_mod_cast hk
    have hp' : (k : ℚ) + 3 ≤ p := by exact_mod_cast hmin p hp
    unfold atom
    norm_num only [Nat.cast_ofNat]
    exact div_le_div_of_nonneg_left (by linarith [hpos p hp]) (by linarith) (by linarith)
  have hb := (Finset.prod_le_prod
    (fun p hp => show 0 ≤ atom 9 p from div_nonneg (by linarith [hpos p hp]) (by norm_num; linarith [hpos p hp]))
    hmono).trans hadm
  have hR := admit_sum 9 (S \ fixed) (fun p hp => hm p (Finset.mem_sdiff.mp hp).1)
  have hF : ∏ p ∈ fixed, atom 9 p =
      (65538 / 65526) * (414722 / 414710) * (44479210368002 / 44479210367990 : ℚ) := by
    unfold fixed
    rw [Finset.prod_insert (by decide), Finset.prod_insert (by decide), Finset.prod_singleton]
    norm_num [atom]
  have hcost : (∑ p ∈ S \ fixed, reciprocal 9 p) ≤ 141255 / (1000000000 : ℚ) := by
    rw [← Finset.prod_sdiff hfixed (f := atom 9), hF] at hb
    norm_num at hb hR ⊢
    linarith
  refine ⟨?_, hcost, ?_⟩
  · intro p hp
    by_cases hh : p ∈ fixed
    · have he : p = 65537 ∨ p = 414721 ∨ p = 44479210368001 := by simpa [fixed] using hh
      omega
    · have hrec := (Finset.single_le_sum (f := reciprocal 9)
        (fun q hq => div_nonneg (by norm_num) (by norm_num; linarith [hpos q (Finset.mem_sdiff.mp hq).1]))
        (Finset.mem_sdiff.mpr ⟨hp, hh⟩)).trans hcost
      unfold reciprocal at hrec
      have hrec' := (div_le_iff₀ (show 0 < (p : ℚ) - 9 - 2 by linarith [hpos p hp])).mp hrec
      by_contra! hbad
      have hbad' : (p : ℚ) < 7000 := by exact_mod_cast hbad
      norm_num at hrec'
      linarith
  · have hsum := (admit_sum 9 S hm).trans hb
    have hle := Finset.sum_le_sum (s := S) (f := fun (p : ℕ) => 1 / ((p : ℚ) - 1))
      (g := reciprocal 9) (fun p hp => by
        unfold reciprocal
        norm_num only [Nat.cast_ofNat]
        exact one_div_le_one_div_of_le (by linarith [hpos p hp]) (by linarith))
    norm_num at hsum
    linarith

theorem smooth_weight_bound {k : ℕ} (hk : 9 ≤ k) (S U : Finset ℕ)
    (hfixed : fixed ⊆ S) (hmin : ∀ p ∈ S, k + 3 ≤ p)
    (hadm : ∏ p ∈ S, atom k p ≤ 2101 / 2097)
    (hprime : ∀ p ∈ S, p.Prime)
    (hU : ∀ u ∈ U, u ≠ 0 ∧ u ≠ 1 ∧ ∀ p : ℕ, p.Prime → p ∣ u → p ∈ S) :
    ∑ u ∈ U, HigherCertificate.weight fixed u ≤ 1926 / (10000000 : ℚ) := by
  classical
  obtain ⟨hfloor, hcost, hmass⟩ := cost_cap hk S hfixed hmin hadm
  have hlo (p : ℕ) (hp : p ∈ S) : 4538 ≤ p := (by decide : 4538 ≤ 7000).trans (hfloor p hp)
  let C : ℚ := 4 * 4538 / (3 * 4538 - 4)
  have hC : 0 ≤ C := by norm_num [C]
  have hUlower (u : ℕ) (hu : u ∈ U) : 4538 ≤ u :=
    (hlo _ ((hU u hu).2.2 _ (Nat.minFac_prime (hU u hu).2.1) (Nat.minFac_dvd u))).trans
      (Nat.minFac_le (Nat.pos_of_ne_zero (hU u hu).1))
  have h3 (p : ℕ) (hp : p ∈ S) : p % 3 ≠ 0 := by
    intro h
    have he := (Nat.prime_dvd_prime_iff_eq (by norm_num : Nat.Prime 3) (hprime p hp)).mp
      (Nat.dvd_of_mod_eq_zero h)
    have h' := hlo p hp
    omega
  have hcoef : 4 / 3 * (3 * ((4538 : ℕ) : ℚ) / (3 * ((4538 : ℕ) : ℚ) - 4)) = C := by
    norm_num [C]
  have hle (u : ℕ) (hu : 4538 ≤ u) (hn : u ∉ fixed) :
      HigherCertificate.weight fixed u ≤ C * (1 / (u : ℚ)) := by
    have ht := xw_le (show 2 ≤ 4538 by decide) hu
    rw [hcoef] at ht
    simpa [HigherCertificate.weight, sharpen, hn] using ht
  have hweights := weight_sum_le S U (HigherCertificate.weight fixed) C hC hprime hU
    (fun p hp => weight_nonneg fixed (hlo p hp) (h3 p hp))
    (fun u hu hnot => hle u (hUlower u hu) (fun hm => hnot (hfixed hm)))
  have hcomp := composites_small S hlo hmass
  have hfixedBudget := fixed_cost fixed (show fixed ⊆ fixed from Finset.Subset.rfl)
  have hRest : (∑ p ∈ S \ fixed, HigherCertificate.weight fixed p) ≤
      C * (141255 / (1000000000 : ℚ)) := by
    have hs : (∑ p ∈ S \ fixed, HigherCertificate.weight fixed p) ≤
        ∑ p ∈ S \ fixed, C * reciprocal 9 p := by
      apply Finset.sum_le_sum
      intro p hp
      obtain ⟨hpS, hpF⟩ := Finset.mem_sdiff.mp hp
      have hpp : (4538 : ℚ) ≤ p := by exact_mod_cast hlo p hpS
      have hrec : 1 / (p : ℚ) ≤ reciprocal 9 p := by
        unfold reciprocal
        norm_num only [Nat.cast_ofNat]
        exact one_div_le_one_div_of_le (by linarith) (by linarith)
      exact (hle p (hlo p hpS) hpF).trans (mul_le_mul_of_nonneg_left hrec hC)
    rw [← Finset.mul_sum] at hs
    exact hs.trans (mul_le_mul_of_nonneg_left hcost hC)
  rw [← Finset.sum_sdiff hfixed (f := HigherCertificate.weight fixed)] at hweights
  norm_num [C, scale] at hweights hcomp hfixedBudget hRest ⊢
  linarith


end Erdos1052.SimpleHighBudget

open scoped BigOperators

namespace Erdos1052.HigherCertificate

open Erdos1052.WeightedFiber Erdos1052.FourthCertificate
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1.Erdos1052C11

theorem simple_high_leaves (N L : Finset ℕ)
    (hNge : ∀ p ∈ N, 4538 ≤ p)
    (hbudget : ∀ U : Finset ℕ,
      (∀ u ∈ U, u ≠ 0 ∧ u ≠ 1 ∧ ∀ p : ℕ, p.Prime → p ∣ u → p ∈ N) →
      ∑ u ∈ U, weight fixed u ≤ 1926 / 10000000)
    (hLprime : ∀ p ∈ L, p.Prime)
    (hL : ∀ p ∈ L, 2 ∣ p + 1 ∧ (p + 1) % 3 = 2 ∧
      (p + 1) / 2 ^ (p + 1).factorization 2 ≠ 1 ∧
      ∀ r : ℕ, r.Prime → r ≠ 2 → r ∣ p + 1 → r ∈ N)
    (β : ℕ → ℚ)
    (hβ : ∀ p ∈ L, 0 ≤ β p ∧ β p ≤ WeightedFiber.generic p)
    (hβpath : ∀ p ∈ L, 3931 ≤ p → β p ≤ pathWeight 2 p) :
    ∏ p ∈ L, β p ≤ 1 / (1 - 1926 / 10000000) := by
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
  apply of_fibers L oddPart β (weight fixed) (1926 / 10000000)
    (fun p hp => (hβ p hp).1) _ _ (hbudget U hU) (by norm_num)
  · intro u hu
    exact weight_nonneg fixed (hUge u hu) (hU3 u hu)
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
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1 hiding H1 H2 H3
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1.Erdos1052C7
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1.Erdos1052C11

theorem balance_from_leaves {m K K' : ℕ} {N P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (hN : ∀ z ∈ N, z.Prime ∧ 128 ≤ z ∧ N.card + 3 ≤ z)
    (hK : ∀ c : ℕ, c.Prime → c ∣ K → c ∈ N)
    (hKr : (K' : ℚ) / K ≤ 1 + 1 / (2097 * 2100))
    (hNb : ∀ z ∈ N, 2100 ≤ z) (D : ℚ) (hD1 : D < 1)
    (E : (2 ^ m + 1) * K' * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * K * ∏ p ∈ P, p) (hm : 48 ≤ m)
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
    (M : ℚ)
    (hM : ∀ L : Finset ℕ, L ⊆ P → (∀ q ∈ L, ∃ k : ℕ, q + 1 = 2 ^ k) →
      ∏ q ∈ L, β q ≤ M)
    (hfin : ((2 ^ 48 + 1 : ℚ) / 2 ^ 48) * M *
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
        (fun q => ¬ (q + 1) / 2 ^ (q + 1).factorization 2 ≠ 1), β q ≤ M := by
    refine hM _ (fun q hq => hLP q (Finset.mem_filter.mp hq).1) (fun q hq => ?_)
    obtain ⟨hqL, hzd⟩ := Finset.mem_filter.mp hq
    have h1' : (q + 1) / 2 ^ (q + 1).factorization 2 = 1 := not_not.mp hzd
    have hmul := Nat.ordProj_mul_ordCompl_eq_self (q + 1) 2
    rw [h1', mul_one] at hmul
    exact ⟨(q + 1).factorization 2, hmul.symm⟩
  have hNL0 : (0 : ℚ) ≤ 1 / (1 - D) := div_nonneg zero_le_one (by linarith)
  have hprodL : ∏ q ∈ P.filter (fun q => g q ∉ P), β q ≤
      (1 / (1 - D)) *
        M := by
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
  have hT : 1 + 1 / (2 : ℚ) ^ m ≤ ((2 ^ 48 + 1 : ℚ) / 2 ^ 48) := by
    have h2 : (2 : ℚ) ^ 48 ≤ (2 : ℚ) ^ m := pow_le_pow_right₀ (by norm_num) hm
    have : 1 / (2 : ℚ) ^ m ≤ 1 / (2 : ℚ) ^ 48 := one_div_le_one_div_of_le (by positivity) h2
    norm_num at this ⊢
    linarith
  have hKr0 : (0 : ℚ) ≤ (K' : ℚ) / K := div_nonneg (Nat.cast_nonneg _) hKq.le
  have hA : (1 + 1 / (2 : ℚ) ^ m) * ((K' : ℚ) / K) ≤ ((2 ^ 48 + 1 : ℚ) / 2 ^ 48) * (1 + 1 / (2097 * 2100)) :=
    mul_le_mul hT hKr hKr0 (by norm_num)
  have hC := mul_le_mul hA (hpath.trans hprodL)
    (Finset.prod_nonneg fun p _ => by positivity) (by norm_num)
  have e2 : ((2 ^ 48 + 1 : ℚ) / 2 ^ 48) * (1 + 1 / (2097 * 2100)) *
      ((1 / (1 - D)) *
        M) =
      ((2 ^ 48 + 1 : ℚ) / 2 ^ 48) * M *
      ((1 + 1 / (2097 * 2100)) * (1 / (1 - D))) := by ring
  rw [hEq, e2] at hC
  linarith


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

open SimpleHighNumerics PathEnvelope

theorem node_simple_high {m K K' : ℕ} {N P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (hN : ∀ z ∈ N, z.Prime ∧ 128 ≤ z ∧ N.card + 3 ≤ z)
    (hK : ∀ c : ℕ, c.Prime → c ∣ K → c ∈ N)
    (hKr : (K' : ℚ) / K ≤ 1 + 1 / (2097 * 2100)) (hKK1 : K ≤ K')
    (hNz : ∀ z ∈ N, 7000 ≤ z)
    (hD : ∀ U : Finset ℕ, (∀ u ∈ U, u ≠ 0 ∧ u ≠ 1 ∧ ∀ r : ℕ, r.Prime → r ∣ u → r ∈ N) →
      ∑ u ∈ U, HigherCertificate.weight HigherCertificate.fixed u ≤ 1926 / 10000000)
    (E : (2 ^ m + 1) * K' * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * K * ∏ p ∈ P, p) (hm : 48 ≤ m)
    (T3 : ∀ p ∈ P, 3 ∣ p + 1 → p = 5) (T5 : ∀ p ∈ P, 5 ∣ p + 1 → p = 19)
    (hcat : ∀ q ∈ P, q < 1899 →
      q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31 ∨ q = 223 ∨ q = 991 ∨ q = 1783)
    (m3 : 3 ∈ P) (m5 : 5 ∈ P) (m7 : 7 ∈ P) (m19 : 19 ∈ P) (m31 : 31 ∈ P)
    (h223 : 223 ∈ P) (h991 : 991 ∈ P) (h1783 : 1783 ∈ P) (h7927 : 7927 ∈ P) (h7927N : 7927 ∉ N)
    (h607 : 607 ∉ P) :
    False := by
  have hNb : ∀ z ∈ N, 2100 ≤ z := fun z hz => (by decide : 2100 ≤ 7000).trans (hNz z hz)
  have hs : ∀ q ∈ P, q < 152 → q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31 := by
    intro q hq hlt
    have hcl := hcat q hq (by omega)
    omega
  obtain ⟨S1, -, S2, -, -, S4b, -, -⟩ := facts hP hK E
  have h127 : 127 ∉ P := fun h => by
    have := hs 127 h (by norm_num)
    omega
  have T7 : ∀ p ∈ P, 7 ∣ p + 1 → p = 223 := fun p hp hd =>
    S2 7 (by norm_num) (by norm_num) (big_notMem hNb (by norm_num)) p hp 223 h223 hd (by norm_num)
  have T31 : ∀ p ∈ P, 31 ∣ p + 1 → p = 991 := fun p hp hd =>
    S2 31 (by norm_num) (by norm_num) (big_notMem hNb (by norm_num)) p hp 991 h991 hd (by norm_num)
  have T223 : ∀ p ∈ P, 223 ∣ p + 1 → p = 1783 := fun p hp hd =>
    S2 223 (by norm_num) (by norm_num) (big_notMem hNb (by norm_num)) p hp 1783 h1783 hd (by norm_num)
  have T991p : ∀ p ∈ P, 991 ∣ p + 1 → p = 7927 := fun p hp hd =>
    S2 991 (by norm_num) (by norm_num) (big_notMem hNb (by norm_num)) p hp 7927 h7927 hd (by norm_num)
  have hA : SimpleAbundanceFloor.smallSimple ⊆ P := by
    intro x hx
    simp only [SimpleAbundanceFloor.smallSimple, Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> assumption
  have mod3 (p : ℕ) (hp : p ∈ P) (hlarge : 1783 ≤ p) : p % 3 = 1 := by
    have hdiv : ¬ 3 ∣ p := fun h => by
      have he := (Nat.prime_dvd_prime_iff_eq (by norm_num : Nat.Prime 3) (hP p hp).1).mp h
      omega
    have hnext : ¬ 3 ∣ p + 1 := fun h => by have := T3 p hp h; omega
    omega
  have hpass (p : ℕ) (hp : p ∈ P) (hlarge : 1783 ≤ p) : SimpleParent19Screen.passes p = true := by
    apply SimpleParent19Screen.allowed (hP p hp).1 hlarge _ (T5 p hp) (T7 p hp) (T31 p hp)
    intro d hd hdp
    have hrList : d.Prime ∧ d ≠ 2 ∧ d < 1899 ∧ d ∉ SimpleAbundanceFloor.smallSimple := by
      simp only [SimpleParent19Screen.forbidden, List.mem_cons, List.not_mem_nil, or_false] at hd
      rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
        rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        norm_num [SimpleAbundanceFloor.smallSimple]
    obtain ⟨hdp', hd2, hdlt, hdnA⟩ := hrList
    have hdP := S1 d hdp' hd2 (big_notMem hNb (by omega)) p hp hdp
    apply hdnA
    have hh := hcat d hdP hdlt
    simp only [SimpleAbundanceFloor.smallSimple, Finset.mem_insert, Finset.mem_singleton]
    tauto
  obtain ⟨β, hβ⟩ : ∃ β : ℕ → ℚ, ∀ p : ℕ, β p =
      if p = 3 then 4 / 3 * (6 / 5 * (20 / 19 * continuation19)) else
      if p = 5 then 6 / 5 * (20 / 19 * continuation19) else
      if p = 19 then 20 / 19 * continuation19 else
      if p = 7 then 8 / 7 * (224 / 223 * (1784 / 1783 * continuation1783)) else
      if p = 223 then 224 / 223 * (1784 / 1783 * continuation1783) else
      if p = 1783 then 1784 / 1783 * continuation1783 else
      if p = 31 then 32 / 31 * (992 / 991 * (7928 / 7927 * (generic 49955953))) else
      if p = 991 then 992 / 991 * (7928 / 7927 * (generic 49955953)) else
      if p = 7927 then 7928 / 7927 * (generic 49955953) else
      if p = 127 then 1 else
      ((p : ℚ) + 1) / ((p : ℚ) - 1) := ⟨_, fun _ => rfl⟩
  have b3 : β 3 = 4 / 3 * (6 / 5 * (20 / 19 * continuation19)) := by rw [hβ]; norm_num [continuation19, continuation1783, PathEnvelope.generic]
  have b5 : β 5 = 6 / 5 * (20 / 19 * continuation19) := by rw [hβ]; norm_num [continuation19, continuation1783, PathEnvelope.generic]
  have b19 : β 19 = 20 / 19 * continuation19 := by rw [hβ]; norm_num [continuation19, continuation1783, PathEnvelope.generic]
  have b7 : β 7 = 8 / 7 * (224 / 223 * (1784 / 1783 * continuation1783)) := by rw [hβ]; norm_num [continuation19, continuation1783, PathEnvelope.generic]
  have b223 : β 223 = 224 / 223 * (1784 / 1783 * continuation1783) := by rw [hβ]; norm_num [continuation19, continuation1783, PathEnvelope.generic]
  have b1783 : β 1783 = 1784 / 1783 * continuation1783 := by rw [hβ]; norm_num [continuation19, continuation1783, PathEnvelope.generic]
  have b31 : β 31 = 32 / 31 * (992 / 991 * (7928 / 7927 * (generic 49955953))) := by rw [hβ]; norm_num [continuation19, continuation1783, PathEnvelope.generic]
  have b991 : β 991 = 992 / 991 * (7928 / 7927 * (generic 49955953)) := by rw [hβ]; norm_num [continuation19, continuation1783, PathEnvelope.generic]
  have b7927 : β 7927 = 7928 / 7927 * (generic 49955953) := by rw [hβ]; norm_num [continuation19, continuation1783, PathEnvelope.generic]
  have b127 : β 127 = 1 := by rw [hβ]; norm_num [continuation19, continuation1783, PathEnvelope.generic]
  have bd : ∀ c : ℕ, c ≠ 3 → c ≠ 5 → c ≠ 19 → c ≠ 7 → c ≠ 223 → c ≠ 1783 → c ≠ 31 → c ≠ 991 → c ≠ 7927 → c ≠ 127 →
      β c = ((c : ℚ) + 1) / ((c : ℚ) - 1) :=
    fun c e3 e5 e19 e7 e223 e1783 e31 e991 e7927 e127 => by
      rw [hβ, if_neg e3, if_neg e5, if_neg e19, if_neg e7, if_neg e223, if_neg e1783, if_neg e31, if_neg e991, if_neg e7927, if_neg e127]
  have hB : ∀ p ∈ P, 1 + 1 / (p : ℚ) ≤ β p ∧ β p ≤ ((p : ℚ) + 1) / ((p : ℚ) - 1) := by
    intro p hp
    by_cases e3 : p = 3
    · subst e3; rw [b3]; norm_num [continuation19, continuation1783, PathEnvelope.generic]
    by_cases e5 : p = 5
    · subst e5; rw [b5]; norm_num [continuation19, continuation1783, PathEnvelope.generic]
    by_cases e19 : p = 19
    · subst e19; rw [b19]; norm_num [continuation19, continuation1783, PathEnvelope.generic]
    by_cases e7 : p = 7
    · subst e7; rw [b7]; norm_num [continuation19, continuation1783, PathEnvelope.generic]
    by_cases e223 : p = 223
    · subst e223; rw [b223]; norm_num [continuation19, continuation1783, PathEnvelope.generic]
    by_cases e1783 : p = 1783
    · subst e1783; rw [b1783]; norm_num [continuation19, continuation1783, PathEnvelope.generic]
    by_cases e31 : p = 31
    · subst e31; rw [b31]; norm_num [continuation19, continuation1783, PathEnvelope.generic]
    by_cases e991 : p = 991
    · subst e991; rw [b991]; norm_num [continuation19, continuation1783, PathEnvelope.generic]
    by_cases e7927 : p = 7927
    · subst e7927; rw [b7927]; norm_num [continuation19, continuation1783, PathEnvelope.generic]
    by_cases e127 : p = 127
    · subst e127; exact absurd hp h127
    rw [bd p e3 e5 e19 e7 e223 e1783 e31 e991 e7927 e127]; exact ⟨one_add_le_B (hP p hp).1.two_le, le_refl _⟩
  let γ := SimplePath.capped β
  have hg (p : ℕ) (hp : p ∈ P) : 1 + 1 / (p : ℚ) ≤ γ p ∧ γ p ≤ generic p :=
    SimplePath.capped_bounds β (hP p hp).1.two_le (hB p hp)
  have hpathcap (p : ℕ) (hp : 3931 ≤ p) : γ p ≤ SimplePath.pathWeight 2 p := by
    simp [γ, SimplePath.capped, hp]
  have hstep (p : ℕ) (hp : p ∈ P) (c : ℕ) (hc : c ∈ P) (hd : c ∣ p + 1)
      (hmin : ∀ r : ℕ, r.Prime → r ≠ 2 → r ∉ N → r ∣ p + 1 → c ≤ r) :
      (1 + 1 / (c : ℚ)) * γ p ≤ β c := by
    by_cases e3 : c = 3
    · subst e3
      obtain rfl : p = 5 := T3 p hp hd
      rw [show γ 5 = β 5 by norm_num [γ, SimplePath.capped], b3, b5]
      norm_num
    by_cases e5 : c = 5
    · subst e5
      obtain rfl : p = 19 := T5 p hp hd
      rw [show γ 19 = β 19 by norm_num [γ, SimplePath.capped], b5, b19]
      norm_num
    by_cases e19 : c = 19
    · subst e19
      have hmins (r : ℕ) (hr : r.Prime) (hr2 : r ≠ 2) (hr19 : r ≠ 19)
          (hrd : r ∣ p + 1) : r = 1783 ∨ 2497 ≤ r := by
        by_cases hrN : r ∈ N
        · exact Or.inr ((by decide : 2497 ≤ 7000).trans (hNz r hrN))
        have hrP := S1 r hr hr2 hrN p hp hrd
        have hrl := hmin r hr hr2 hrN hrd
        by_cases hmA : r ∈ SimpleAbundanceFloor.smallSimple
        swap
        · exact Or.inr (SimpleAbundanceFloor.free_prime_floor hP (K_pos hN hK) hKK1 E
            hA hrP hmA SimpleAbundanceFloor.smallSimple_witness)
        simp only [SimpleAbundanceFloor.smallSimple, Finset.mem_insert, Finset.mem_singleton] at hmA
        rcases hmA with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · omega
        · omega
        · omega
        · omega
        · have he := T31 p hp hrd
          norm_num [he] at hd
        · have he := T223 p hp hrd
          norm_num [he] at hd
        · have he := T991p p hp hrd
          norm_num [he] at hd
        · exact Or.inl rfl
        · exact Or.inr (by decide)
      have hsq := S4b 19 (by norm_num) (by decide) (big_notMem hNb (by decide)) p hp
      have hge : 67753 ≤ p := parent_floor (hP p hp).1 (hP p hp).2
        (by decide : Nat.Coprime 2 19) hd hsq
        (by decide : 67753 + 1 ≤ 2 * 19 * 1783)
        (fun r hr hr2 hr19 hrd => by rcases hmins r hr hr2 hr19 hrd with h | h <;> omega)
        (fun e he => pure_parent_19 (hP p hp).1
          (fun heq => by have hc := hcat p hp (by omega); omega)
          (fun heq => by have hc := hcat p hp (by omega); omega)
          (fun heq => h607 (heq ▸ hp)) he)
      have hγ : γ p ≤ continuation19 := by
        by_cases hlarge : 240000 ≤ p
        · exact (hg p hp).2.trans (generic_antitone (by decide) hlarge)
        have hdc := SimpleParent19Screen.parent_candidates (hP p hp).1 hge (by omega) hd hsq
          (mod3 p hp (by omega)) (hpass p hp (by omega)) hmins
          (fun r hr hr2 hr19 hrd hrlt => by
            have hrN : r ∉ N := fun h => by have := hNz r h; omega
            have hrP := S1 r hr hr2 hrN p hp hrd
            have hlow : 1783 ≤ r := by rcases hmins r hr hr2 hr19 hrd with h | h <;> omega
            exact ⟨hpass r hrP hlow, mod3 r hrP hlow⟩)
        rcases hdc with rfl | rfl
        · exact ((hpathcap 230773 (by decide)).trans SimpleParent19Screen.small_path_caps.1)
        · exact ((hpathcap 232597 (by decide)).trans SimpleParent19Screen.small_path_caps.2)
      rw [b19]
      rw [show (1 + 1 / ((19 : ℕ) : ℚ)) = 20 / 19 by norm_num]
      exact mul_le_mul_of_nonneg_left hγ (by norm_num)
    by_cases e7 : c = 7
    · subst e7
      obtain rfl : p = 223 := T7 p hp hd
      rw [show γ 223 = β 223 by norm_num [γ, SimplePath.capped], b7, b223]
      norm_num
    by_cases e223 : c = 223
    · subst e223
      obtain rfl : p = 1783 := T223 p hp hd
      rw [show γ 1783 = β 1783 by norm_num [γ, SimplePath.capped], b223, b1783]
      norm_num
    by_cases e1783 : c = 1783
    · subst e1783
      have hge := SimpleParent1783.candidates (hP p hp).1
        (mod3 p hp (by have := two_mul_le (hP 1783 hc).1 (hP 1783 hc).2 (hP p hp).1 (hP p hp).2 hd; omega))
        hd (S4b 1783 (by norm_num) (by decide) (big_notMem hNb (by decide)) p hp)
        (fun r hr hr2 hrd => if hrN : r ∈ N then by have := hNz r hrN; omega
          else hmin r hr hr2 hrN hrd)
      have hγ : γ p ≤ continuation1783 := by
        rcases hge with rfl | hge
        · exact (hpathcap 228223 (by decide)).trans continuation1783_caps.1
        · exact ((hg p hp).2.trans (generic_antitone (by decide) hge)).trans continuation1783_caps.2
      rw [b1783]
      rw [show (1 + 1 / ((1783 : ℕ) : ℚ)) = 1784 / 1783 by norm_num]
      exact mul_le_mul_of_nonneg_left hγ (by norm_num)
    by_cases e31 : c = 31
    · subst e31
      obtain rfl : p = 991 := T31 p hp hd
      rw [show γ 991 = β 991 by norm_num [γ, SimplePath.capped], b31, b991]
      norm_num
    by_cases e991 : c = 991
    · subst e991
      obtain rfl : p = 7927 := T991p p hp hd
      rw [b991]
      rw [show (1 + 1 / ((991 : ℕ) : ℚ)) = 992 / 991 by norm_num]
      exact mul_le_mul_of_nonneg_left ((SimplePath.capped_le β 7927).trans_eq b7927) (by norm_num)
    by_cases e7927 : c = 7927
    · subst e7927
      have hge : 49955953 ≤ p := parent_floor (hP p hp).1 (hP p hp).2
        (by decide : Nat.Coprime 2 7927) hd
        (S4b 7927 (by norm_num) (by norm_num) h7927N p hp)
        (by decide : 49955953 + 1 ≤ 2 * 7927 * 3151) (fun r hr hr2 _ hrd => by
          by_cases hrN : r ∈ N
          · exact (by decide : 3151 ≤ 7000).trans (hNz r hrN)
          · exact (by decide : 3151 ≤ 7927).trans (hmin r hr hr2 hrN hrd))
        (fun e he => pure_parent_7927 (hP p hp).1 he)
      rw [b7927]
      exact step_ge (t := 49955953) (by norm_num) hge (hg p hp).2 (by norm_num [generic])
    by_cases e127 : c = 127
    · subst e127
      exact absurd hc h127
    rw [bd c e3 e5 e19 e7 e223 e1783 e31 e991 e7927 e127]
    exact (mul_le_mul_of_nonneg_left (hg p hp).2 (by positivity)).trans
      (B_step (hP c hc).1.two_le (two_mul_le (hP c hc).1 (hP c hc).2 (hP p hp).1 (hP p hp).2 hd))
  let cM (p : ℕ) : ℚ := if p = 8191 then mersenne8191 else if p = 131071 then mersenne131071
    else if p = 524287 then mersenne524287 else β p
  let M := (∏ p ∈ SimpleMersenneBound.small, cM p) * remainingMersenne
  have hcM (p : ℕ) (hp : p ∈ SimpleMersenneBound.small) : 1 ≤ cM p := by
    simp only [SimpleMersenneBound.small, Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      norm_num [cM, b3, b7, b31, b127, mersenne8191, mersenne131071, mersenne524287,
        continuation19, continuation1783, generic]
  have hcap (p : ℕ) : γ p ≤ cM p := by
    dsimp [cM]
    split_ifs with h₁ h₂ h₃
    · subst p
      exact (hpathcap _ (by decide)).trans mersenne_caps.1
    · subst p
      exact (hpathcap _ (by decide)).trans mersenne_caps.2.1
    · subst p
      exact (hpathcap _ (by decide)).trans mersenne_caps.2.2
    · exact SimplePath.capped_le β p
  refine WeightedFiber.balance_from_leaves hP hN hK hKr hNb (1926 / 10000000)
    (by norm_num) E hm T3 γ ?_ hg ?_ M ?_ ?_
  · intro L hLP hL
    apply HigherCertificate.simple_high_leaves N L
      (fun p hp => (by decide : 4538 ≤ 7000).trans (hNz p hp)) hD
      (fun p hp => (hP p (hLP hp)).1) hL γ
    · intro p hp
      have hx := hg p (hLP hp)
      exact ⟨(by positivity : 0 ≤ 1 + 1 / (p : ℚ)).trans hx.1, hx.2⟩
    · intro p _ hpg
      exact (hpathcap p hpg).trans (SimplePath.path_le_old 2 p)
  · intro p hp c hc hd hmin _
    apply SimplePath.capped_step_of (hP p hp).1 (hP p hp).2 (hP c hc).1 (hP c hc).2
      hd (hstep p hp c hc hd hmin) (T3 p hp) (T3 c hc)
    intro hcg r hr hr2 hrd
    by_cases hrN : r ∈ N
    · exact (by decide : 3931 ≤ 7000).trans (hNz r hrN)
    · exact hcg.trans (hmin r hr hr2 hrN hrd)
  · intro L hLP hLm
    exact SimpleMersenneBound.product_bound L γ cM (fun p hp => (hP p (hLP hp)).1) hLm
      (fun p hp => ⟨(by positivity : 0 ≤ 1 + 1 / (p : ℚ)).trans (hg p (hLP hp)).1, (hg p (hLP hp)).2⟩)
      (fun p _ _ => hcap p) hcM
  · have hEq : M = β 3 * β 7 * β 31 * β 127 *
        (mersenne8191 * mersenne131071 * mersenne524287 * remainingMersenne) := by
      unfold M SimpleMersenneBound.small
      rw [Finset.prod_insert (by decide), Finset.prod_insert (by decide), Finset.prod_insert (by decide),
        Finset.prod_insert (by decide), Finset.prod_insert (by decide), Finset.prod_insert (by decide),
        Finset.prod_singleton]
      norm_num [cM] <;> ring
    rw [hEq, b3, b7, b31, b127]
    simpa only [mul_one, mul_assoc, smoothLimit] using balance_bound


end Erdos1052.TerminalBounds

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

theorem high_impossible_of_simple
    {n : ℕ} {S : Finset ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n)
    (hadm1 : ∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z)
    (hadm2 : ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097)
    (hcard : 9 ≤ S.card) (hF : 65537 ^ 2 ∣ n) (hM : 414721 ^ 2 ∣ n)
    (ha32 : padicValNat 2 n % 32 = 16) (ha5 : 5 ∣ padicValNat 2 n)
    (hsimple : 7927 ∣ n ∧ 7927 ∉ S)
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
  have m7927 : 7927 ∈ P :=
    (hmem 7927).mpr ⟨by norm_num, by decide, hsimple.1, hsimple.2⟩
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
  have hlow := (SimpleHighBudget.cost_cap hcard S hfixed hmin hadm').1
  exact node_simple_high hP hNS hK hKr hKK1 hlow
    (fun U hU => SimpleHighBudget.smooth_weight_bound hcard S U hfixed hmin hadm'
      (fun p hp => (hNS p hp).1) hU)
    E hm T3 T5 hcat m3 m5 m7 m19 m31 m223 m991 m1783 m7927 hsimple.2 n607


end Erdos1052.TerminalBounds

open scoped BigOperators

namespace Erdos1052.MidBudget

open HigherCertificate FourthCertificate WeightedFiber
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1.Erdos1052C11

-- With at least five powerful odd primes, atom 5 ≤ atom k bounds the cost of the free primes of S.
theorem cost_cap {k : ℕ} (hk : 5 ≤ k) (S : Finset ℕ) (hfixed : fixed ⊆ S)
    (hmin : ∀ p ∈ S, k + 3 ≤ p) (hadm : ∏ p ∈ S, atom k p ≤ 2101 / 2097) :
    (∀ p ∈ S, 4538 ≤ p) ∧
      (∑ p ∈ S \ fixed, reciprocal 5 p) ≤ 220733 / (1000000000 : ℚ) ∧
      (∑ p ∈ S, 1 / ((p : ℚ) - 1)) ≤ 1 / 4000 := by
  classical
  have hm (p : ℕ) (hp : p ∈ S) : 8 ≤ p := by have := hmin p hp; omega
  have hpos (p : ℕ) (hp : p ∈ S) : (8 : ℚ) ≤ p := by exact_mod_cast hm p hp
  have hmono (p : ℕ) (hp : p ∈ S) : atom 5 p ≤ atom k p := by
    have hk' : (5 : ℚ) ≤ k := by exact_mod_cast hk
    have hp' : (k : ℚ) + 3 ≤ p := by exact_mod_cast hmin p hp
    unfold atom
    norm_num only [Nat.cast_ofNat]
    exact div_le_div_of_nonneg_left (by linarith [hpos p hp]) (by linarith) (by linarith)
  have hb := (Finset.prod_le_prod
    (fun p hp => show 0 ≤ atom 5 p from div_nonneg (by linarith [hpos p hp]) (by norm_num; linarith [hpos p hp]))
    hmono).trans hadm
  have hR := admit_sum 5 (S \ fixed) (fun p hp => hm p (Finset.mem_sdiff.mp hp).1)
  have hF : ∏ p ∈ fixed, atom 5 p =
      (65538 / 65530) * (414722 / 414714) * (44479210368002 / 44479210367994 : ℚ) := by
    unfold fixed
    rw [Finset.prod_insert (by decide), Finset.prod_insert (by decide), Finset.prod_singleton]
    norm_num [atom]
  have hcost : (∑ p ∈ S \ fixed, reciprocal 5 p) ≤ 220733 / (1000000000 : ℚ) := by
    rw [← Finset.prod_sdiff hfixed (f := atom 5), hF] at hb
    norm_num at hb hR ⊢
    linarith
  refine ⟨?_, hcost, ?_⟩
  · intro p hp
    by_cases hh : p ∈ fixed
    · have he : p = 65537 ∨ p = 414721 ∨ p = 44479210368001 := by simpa [fixed] using hh
      omega
    · have hrec := (Finset.single_le_sum (f := reciprocal 5)
        (fun q hq => div_nonneg (by norm_num) (by norm_num; linarith [hpos q (Finset.mem_sdiff.mp hq).1]))
        (Finset.mem_sdiff.mpr ⟨hp, hh⟩)).trans hcost
      unfold reciprocal at hrec
      have hrec' := (div_le_iff₀ (show 0 < (p : ℚ) - 5 - 2 by linarith [hpos p hp])).mp hrec
      by_contra! hbad
      have hbad' : (p : ℚ) ≤ 4537 := by exact_mod_cast (show p ≤ 4537 by omega)
      norm_num at hrec'
      linarith
  · have hsum := (admit_sum 5 S hm).trans hb
    have hle := Finset.sum_le_sum (s := S) (f := fun (p : ℕ) => 1 / ((p : ℚ) - 1))
      (g := reciprocal 5) (fun p hp => by
        unfold reciprocal
        norm_num only [Nat.cast_ofNat]
        exact one_div_le_one_div_of_le (by linarith [hpos p hp]) (by linarith))
    norm_num at hsum
    linarith

theorem smooth_weight_bound {k : ℕ} (hk : 5 ≤ k) (S U : Finset ℕ)
    (hfixed : fixed ⊆ S) (hmin : ∀ p ∈ S, k + 3 ≤ p)
    (hadm : ∏ p ∈ S, atom k p ≤ 2101 / 2097)
    (hprime : ∀ p ∈ S, p.Prime)
    (hU : ∀ u ∈ U, u ≠ 0 ∧ u ≠ 1 ∧ ∀ p : ℕ, p.Prime → p ∣ u → p ∈ S) :
    ∑ u ∈ U, HigherCertificate.weight fixed u ≤ 2986 / (10000000 : ℚ) := by
  classical
  obtain ⟨hlo, hcost, hmass⟩ := cost_cap hk S hfixed hmin hadm
  let C : ℚ := 4 * 4538 / (3 * 4538 - 4)
  have hC : 0 ≤ C := by norm_num [C]
  have hUlower (u : ℕ) (hu : u ∈ U) : 4538 ≤ u :=
    (hlo _ ((hU u hu).2.2 _ (Nat.minFac_prime (hU u hu).2.1) (Nat.minFac_dvd u))).trans
      (Nat.minFac_le (Nat.pos_of_ne_zero (hU u hu).1))
  have h3 (p : ℕ) (hp : p ∈ S) : p % 3 ≠ 0 := by
    intro h
    have he := (Nat.prime_dvd_prime_iff_eq (by norm_num : Nat.Prime 3) (hprime p hp)).mp
      (Nat.dvd_of_mod_eq_zero h)
    have h' := hlo p hp
    omega
  have hcoef : 4 / 3 * (3 * ((4538 : ℕ) : ℚ) / (3 * ((4538 : ℕ) : ℚ) - 4)) = C := by
    norm_num [C]
  have hle (u : ℕ) (hu : 4538 ≤ u) (hn : u ∉ fixed) :
      HigherCertificate.weight fixed u ≤ C * (1 / (u : ℚ)) := by
    have ht := xw_le (show 2 ≤ 4538 by decide) hu
    rw [hcoef] at ht
    simpa [HigherCertificate.weight, sharpen, hn] using ht
  have hweights := weight_sum_le S U (HigherCertificate.weight fixed) C hC hprime hU
    (fun p hp => weight_nonneg fixed (hlo p hp) (h3 p hp))
    (fun u hu hnot => hle u (hUlower u hu) (fun hm => hnot (hfixed hm)))
  have hcomp := composites_small S hlo hmass
  have hfixedBudget := fixed_cost fixed (show fixed ⊆ fixed from Finset.Subset.rfl)
  have hRest : (∑ p ∈ S \ fixed, HigherCertificate.weight fixed p) ≤
      C * (220733 / (1000000000 : ℚ)) := by
    have hs : (∑ p ∈ S \ fixed, HigherCertificate.weight fixed p) ≤
        ∑ p ∈ S \ fixed, C * reciprocal 5 p := by
      apply Finset.sum_le_sum
      intro p hp
      obtain ⟨hpS, hpF⟩ := Finset.mem_sdiff.mp hp
      have hpp : (4538 : ℚ) ≤ p := by exact_mod_cast hlo p hpS
      have hrec : 1 / (p : ℚ) ≤ reciprocal 5 p := by
        unfold reciprocal
        norm_num only [Nat.cast_ofNat]
        exact one_div_le_one_div_of_le (by linarith) (by linarith)
      exact (hle p (hlo p hpS) hpF).trans (mul_le_mul_of_nonneg_left hrec hC)
    rw [← Finset.mul_sum] at hs
    exact hs.trans (mul_le_mul_of_nonneg_left hcost hC)
  rw [← Finset.sum_sdiff hfixed (f := HigherCertificate.weight fixed)] at hweights
  norm_num [C, scale] at hweights hcomp hfixedBudget hRest ⊢
  linarith

-- Two primes of S below 6316 would cost more than 2/6309 > 220733/10^9: at most one such prime.
theorem small_unique {k : ℕ} (hk : 5 ≤ k) (S : Finset ℕ) (hfixed : fixed ⊆ S)
    (hmin : ∀ p ∈ S, k + 3 ≤ p) (hadm : ∏ p ∈ S, atom k p ≤ 2101 / 2097) :
    ∃ q : ℕ, 4538 ≤ q ∧ ∀ z ∈ S, z < 6316 → z = q := by
  classical
  obtain ⟨hlo, hcost, -⟩ := cost_cap hk S hfixed hmin hadm
  have hnotfixed (z : ℕ) (hzl : z < 6316) : z ∉ fixed := by
    intro h
    have hz : z = 65537 ∨ z = 414721 ∨ z = 44479210368001 := by simpa [fixed] using h
    omega
  have hbig (z : ℕ) (hz : z ∈ S) (hzl : z < 6316) : (1 : ℚ) / 6309 < reciprocal 5 z := by
    have hz1 : (z : ℚ) ≤ 6315 := by exact_mod_cast (show z ≤ 6315 by omega)
    have hz2 : (4538 : ℚ) ≤ z := by exact_mod_cast hlo z hz
    unfold reciprocal
    norm_num only [Nat.cast_ofNat]
    exact one_div_lt_one_div_of_lt (by linarith) (by linarith)
  by_cases hex : ∃ z ∈ S, z < 6316
  · obtain ⟨z, hz, hzl⟩ := hex
    refine ⟨z, hlo z hz, fun w hw hwl => ?_⟩
    by_contra hne
    have hpair : ({w, z} : Finset ℕ) ⊆ S \ fixed := by
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with h | h
      · rw [h]; exact Finset.mem_sdiff.mpr ⟨hw, hnotfixed w hwl⟩
      · rw [h]; exact Finset.mem_sdiff.mpr ⟨hz, hnotfixed z hzl⟩
    have hnn (x : ℕ) (hx : x ∈ S \ fixed) : 0 ≤ reciprocal 5 x := by
      have hx' : (4538 : ℚ) ≤ x := by exact_mod_cast hlo x (Finset.mem_sdiff.mp hx).1
      unfold reciprocal
      norm_num only [Nat.cast_ofNat]
      exact div_nonneg (by norm_num) (by linarith)
    have hsum := Finset.sum_le_sum_of_subset_of_nonneg hpair (fun x hx _ => hnn x hx)
    rw [Finset.sum_pair hne] at hsum
    have h1 := hbig w hw hwl
    have h2 := hbig z hz hzl
    linarith
  · push_neg at hex
    exact ⟨4538, le_refl _, fun z hz hzl => absurd hzl (not_lt.mpr (hex z hz))⟩

end Erdos1052.MidBudget

open scoped BigOperators

namespace Erdos1052.SimpleHighNumerics

open SimplePath PathEnvelope

-- The balance of node_simple_high without the Mersenne 8191 factor, with the larger smooth budget and
-- the weaker cap generic 172443 on the child of 19.
theorem balance_bound_mid :
    ((2 ^ 48 + 1 : ℚ) / 2 ^ 48) *
      (4 / 3 * (6 / 5 * (20 / 19 * generic 172443))) *
      (8 / 7 * (224 / 223 * (1784 / 1783 * continuation1783))) *
      (32 / 31 * (992 / 991 * (7928 / 7927 * generic 49955953))) *
      (mersenne131071 * mersenne524287 * remainingMersenne) *
      ((1 + 1 / (2097 * 2100)) * (1 / (1 - 2986 / 10000000))) < 2 := by
  decide +kernel

end Erdos1052.SimpleHighNumerics

namespace Erdos1052.SimpleParent19Screen

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1.Erdos1052C9

set_option maxHeartbeats 1000000 in
theorem parent_candidates_with_extra {p q : ℕ} (hp : p.Prime) (hlo : 67753 ≤ p) (hhi : p < 240000)
    (hd : 19 ∣ p + 1) (hsq : ¬ 19 * 19 ∣ p + 1) (hp3 : p % 3 = 1)
    (hpass : passes p = true)
    (hmin : ∀ r : ℕ, r.Prime → r ≠ 2 → r ≠ 19 → r ∣ p + 1 → r = 1783 ∨ 2497 ≤ r)
    (hq : 3931 ≤ q)
    (hsmall : ∀ r : ℕ, r.Prime → r ≠ 2 → r ≠ 19 → r ∣ p + 1 →
      r < 6316 → (passes r = true ∧ r % 3 = 1) ∨ r = q) :
    p = 230773 ∨ p = 232597 ∨ (3931 ≤ q ∧ (p = 38 * q - 1 ∨ p = 76 * q - 1)) := by
  obtain ⟨e, m, hodd, he⟩ := split_odd hp (by omega : p ≠ 2)
    (by decide : Nat.Coprime 2 19) hd
  norm_num at he
  have hm19 : ¬ 19 ∣ m := by
    rintro ⟨d, hm⟩
    apply hsq
    exact ⟨2 * 2 ^ e * d, by rw [he, hm]; ring⟩
  have hdiv : m ∣ p + 1 := ⟨38 * 2 ^ e, by rw [he]; ring⟩
  have hmSmall : m < 6316 := by
    have hx := Nat.le_mul_of_pos_left m (Nat.one_le_two_pow (n := e))
    omega
  by_cases hm1 : m = 1
  · simp only [hm1, mul_one] at he
    have hel : 11 ≤ e := by
      by_contra! h
      have hx := Nat.pow_le_pow_right (by decide : 0 < 2) (show e ≤ 10 by omega)
      norm_num at hx
      omega
    have heh : e < 13 := by
      by_contra! h
      have hx := Nat.pow_le_pow_right (by decide : 0 < 2) h
      norm_num at hx
      omega
    interval_cases e <;> norm_num at he
    · omega
    · have hp' : p = 155647 := by omega
      subst p
      norm_num at hp
  obtain ⟨r, t, hr, hr2, hmt, ht⟩ := odd_prime_factor hodd hm1
  have hrdm : r ∣ m := ⟨t, hmt⟩
  have hr19 : r ≠ 19 := fun h => hm19 (h ▸ hrdm)
  have hrd := hrdm.trans hdiv
  have hrlo : 1783 ≤ r := by rcases hmin r hr hr2 hr19 hrd with h | h <;> omega
  have ht1 : t = 1 := by
    by_contra ht1
    have hto : Odd t := by
      apply Nat.not_even_iff_odd.mp
      intro heven
      exact (Nat.not_even_iff_odd.mpr hodd) (even_iff_two_dvd.mpr
        (dvd_trans (even_iff_two_dvd.mp heven) ⟨r, by rw [hmt, mul_comm]⟩))
    obtain ⟨s, l, hs, hs2, htl, hl⟩ := odd_prime_factor hto ht1
    have hstd : s ∣ t := ⟨l, htl⟩
    have hsdm := hstd.trans (show t ∣ m from ⟨r, by rw [hmt, mul_comm]⟩)
    have hs19 : s ≠ 19 := fun h => hm19 (h ▸ hsdm)
    have hslo : 1783 ≤ s := by rcases hmin s hs hs2 hs19 (hsdm.trans hdiv) with h | h <;> omega
    have hsl := Nat.le_of_dvd (show 0 < t by omega) hstd
    have hprod := Nat.mul_le_mul hrlo (hslo.trans hsl)
    norm_num at hprod
    rw [← hmt] at hprod
    omega
  have hm : m = r := by simpa [ht1] using hmt
  have hrhi : r < 6316 := by rwa [hm] at hmSmall
  have hgood := hsmall r hr hr2 hr19 hrd hrhi
  have hes : e < 2 := by
    by_contra! h
    have hx := Nat.pow_le_pow_right (by decide : 0 < 2) h
    norm_num at hx
    have hmul := Nat.mul_le_mul hx hrlo
    norm_num at hmul
    rw [hm] at he
    omega
  rw [hm] at he
  interval_cases e <;> norm_num at he
  · rcases hmin r hr hr2 hr19 hrd with rfl | hrlo'
    · have hp' : p = 67753 := by omega
      subst p
      norm_num at hp
    · have hp' : p = 38 * r - 1 := by omega
      have hodd' : r % 2 = 1 := by rw [hm] at hodd; exact Nat.odd_iff.mp hodd
      rcases hgood with hgood | rfl
      · rcases two_candidates hrlo' hrhi hodd' hgood.1 (hp' ▸ hpass) with rfl | rfl
        · exact Or.inl (by omega)
        · exact Or.inr (Or.inl (by omega))
      · exact Or.inr (Or.inr ⟨hq, Or.inl hp'⟩)
  · rcases hgood with ⟨_, hmod⟩ | rfl
    · omega
    · exact Or.inr (Or.inr ⟨hq, Or.inr (by omega)⟩)


end Erdos1052.SimpleParent19Screen

open scoped BigOperators

namespace Erdos1052.HigherCertificate

open Erdos1052.WeightedFiber Erdos1052.FourthCertificate
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1.Erdos1052C11

theorem simple_mid_leaves (N L : Finset ℕ)
    (hNge : ∀ p ∈ N, 4538 ≤ p)
    (hbudget : ∀ U : Finset ℕ,
      (∀ u ∈ U, u ≠ 0 ∧ u ≠ 1 ∧ ∀ p : ℕ, p.Prime → p ∣ u → p ∈ N) →
      ∑ u ∈ U, weight fixed u ≤ 2986 / 10000000)
    (hLprime : ∀ p ∈ L, p.Prime)
    (hL : ∀ p ∈ L, 2 ∣ p + 1 ∧ (p + 1) % 3 = 2 ∧
      (p + 1) / 2 ^ (p + 1).factorization 2 ≠ 1 ∧
      ∀ r : ℕ, r.Prime → r ≠ 2 → r ∣ p + 1 → r ∈ N)
    (β : ℕ → ℚ)
    (hβ : ∀ p ∈ L, 0 ≤ β p ∧ β p ≤ WeightedFiber.generic p)
    (hβpath : ∀ p ∈ L, 3931 ≤ p → β p ≤ pathWeight 2 p) :
    ∏ p ∈ L, β p ≤ 1 / (1 - 2986 / 10000000) := by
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
  apply of_fibers L oddPart β (weight fixed) (2986 / 10000000)
    (fun p hp => (hβ p hp).1) _ _ (hbudget U hU) (by norm_num)
  · intro u hu
    exact weight_nonneg fixed (hUge u hu) (hU3 u hu)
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

namespace Erdos1052.TerminalBounds

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1 hiding H1 H2
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1 hiding H1 H2 H3
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1.Erdos1052C7
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1.Erdos1052C9
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1.Erdos1052C11
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1.Erdos1052C16

open SimpleHighNumerics PathEnvelope

theorem node_simple_mid {m K K' : ℕ} {N P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (hN : ∀ z ∈ N, z.Prime ∧ 128 ≤ z ∧ N.card + 3 ≤ z)
    (hK : ∀ c : ℕ, c.Prime → c ∣ K → c ∈ N)
    (hKr : (K' : ℚ) / K ≤ 1 + 1 / (2097 * 2100)) (hKK1 : K ≤ K')
    (hNz : ∀ z ∈ N, 4538 ≤ z) {q : ℕ} (hq : 4538 ≤ q) (hNq : ∀ z ∈ N, z < 6316 → z = q)
    (hD : ∀ U : Finset ℕ, (∀ u ∈ U, u ≠ 0 ∧ u ≠ 1 ∧ ∀ r : ℕ, r.Prime → r ∣ u → r ∈ N) →
      ∑ u ∈ U, HigherCertificate.weight HigherCertificate.fixed u ≤ 2986 / 10000000)
    (E : (2 ^ m + 1) * K' * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * K * ∏ p ∈ P, p) (hm : 48 ≤ m)
    (T3 : ∀ p ∈ P, 3 ∣ p + 1 → p = 5) (T5 : ∀ p ∈ P, 5 ∣ p + 1 → p = 19)
    (hcat : ∀ q ∈ P, q < 1899 →
      q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31 ∨ q = 223 ∨ q = 991 ∨ q = 1783)
    (m3 : 3 ∈ P) (m5 : 5 ∈ P) (m7 : 7 ∈ P) (m19 : 19 ∈ P) (m31 : 31 ∈ P)
    (h223 : 223 ∈ P) (h991 : 991 ∈ P) (h1783 : 1783 ∈ P) (h7927 : 7927 ∈ P) (h7927N : 7927 ∉ N)
    (h607 : 607 ∉ P) (h8191 : 8191 ∉ P) :
    False := by
  have hNb : ∀ z ∈ N, 2100 ≤ z := fun z hz => (by decide : 2100 ≤ 4538).trans (hNz z hz)
  have hs : ∀ q ∈ P, q < 152 → q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31 := by
    intro q hq hlt
    have hcl := hcat q hq (by omega)
    omega
  obtain ⟨S1, -, S2, -, -, S4b, -, -⟩ := facts hP hK E
  have h127 : 127 ∉ P := fun h => by
    have := hs 127 h (by norm_num)
    omega
  have T7 : ∀ p ∈ P, 7 ∣ p + 1 → p = 223 := fun p hp hd =>
    S2 7 (by norm_num) (by norm_num) (big_notMem hNb (by norm_num)) p hp 223 h223 hd (by norm_num)
  have T31 : ∀ p ∈ P, 31 ∣ p + 1 → p = 991 := fun p hp hd =>
    S2 31 (by norm_num) (by norm_num) (big_notMem hNb (by norm_num)) p hp 991 h991 hd (by norm_num)
  have T223 : ∀ p ∈ P, 223 ∣ p + 1 → p = 1783 := fun p hp hd =>
    S2 223 (by norm_num) (by norm_num) (big_notMem hNb (by norm_num)) p hp 1783 h1783 hd (by norm_num)
  have T991p : ∀ p ∈ P, 991 ∣ p + 1 → p = 7927 := fun p hp hd =>
    S2 991 (by norm_num) (by norm_num) (big_notMem hNb (by norm_num)) p hp 7927 h7927 hd (by norm_num)
  have hA : SimpleAbundanceFloor.smallSimple ⊆ P := by
    intro x hx
    simp only [SimpleAbundanceFloor.smallSimple, Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> assumption
  have mod3 (p : ℕ) (hp : p ∈ P) (hlarge : 1783 ≤ p) : p % 3 = 1 := by
    have hdiv : ¬ 3 ∣ p := fun h => by
      have he := (Nat.prime_dvd_prime_iff_eq (by norm_num : Nat.Prime 3) (hP p hp).1).mp h
      omega
    have hnext : ¬ 3 ∣ p + 1 := fun h => by have := T3 p hp h; omega
    omega
  have hpass (p : ℕ) (hp : p ∈ P) (hlarge : 1783 ≤ p) : SimpleParent19Screen.passes p = true := by
    apply SimpleParent19Screen.allowed (hP p hp).1 hlarge _ (T5 p hp) (T7 p hp) (T31 p hp)
    intro d hd hdp
    have hrList : d.Prime ∧ d ≠ 2 ∧ d < 1899 ∧ d ∉ SimpleAbundanceFloor.smallSimple := by
      simp only [SimpleParent19Screen.forbidden, List.mem_cons, List.not_mem_nil, or_false] at hd
      rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
        rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        norm_num [SimpleAbundanceFloor.smallSimple]
    obtain ⟨hdp', hd2, hdlt, hdnA⟩ := hrList
    have hdP := S1 d hdp' hd2 (big_notMem hNb (by omega)) p hp hdp
    apply hdnA
    have hh := hcat d hdP hdlt
    simp only [SimpleAbundanceFloor.smallSimple, Finset.mem_insert, Finset.mem_singleton]
    tauto
  obtain ⟨β, hβ⟩ : ∃ β : ℕ → ℚ, ∀ p : ℕ, β p =
      if p = 3 then 4 / 3 * (6 / 5 * (20 / 19 * (generic 172443))) else
      if p = 5 then 6 / 5 * (20 / 19 * (generic 172443)) else
      if p = 19 then 20 / 19 * (generic 172443) else
      if p = 7 then 8 / 7 * (224 / 223 * (1784 / 1783 * continuation1783)) else
      if p = 223 then 224 / 223 * (1784 / 1783 * continuation1783) else
      if p = 1783 then 1784 / 1783 * continuation1783 else
      if p = 31 then 32 / 31 * (992 / 991 * (7928 / 7927 * (generic 49955953))) else
      if p = 991 then 992 / 991 * (7928 / 7927 * (generic 49955953)) else
      if p = 7927 then 7928 / 7927 * (generic 49955953) else
      if p = 127 then 1 else
      ((p : ℚ) + 1) / ((p : ℚ) - 1) := ⟨_, fun _ => rfl⟩
  have b3 : β 3 = 4 / 3 * (6 / 5 * (20 / 19 * (generic 172443))) := by rw [hβ]; norm_num [continuation19, continuation1783, PathEnvelope.generic]
  have b5 : β 5 = 6 / 5 * (20 / 19 * (generic 172443)) := by rw [hβ]; norm_num [continuation19, continuation1783, PathEnvelope.generic]
  have b19 : β 19 = 20 / 19 * (generic 172443) := by rw [hβ]; norm_num [continuation19, continuation1783, PathEnvelope.generic]
  have b7 : β 7 = 8 / 7 * (224 / 223 * (1784 / 1783 * continuation1783)) := by rw [hβ]; norm_num [continuation19, continuation1783, PathEnvelope.generic]
  have b223 : β 223 = 224 / 223 * (1784 / 1783 * continuation1783) := by rw [hβ]; norm_num [continuation19, continuation1783, PathEnvelope.generic]
  have b1783 : β 1783 = 1784 / 1783 * continuation1783 := by rw [hβ]; norm_num [continuation19, continuation1783, PathEnvelope.generic]
  have b31 : β 31 = 32 / 31 * (992 / 991 * (7928 / 7927 * (generic 49955953))) := by rw [hβ]; norm_num [continuation19, continuation1783, PathEnvelope.generic]
  have b991 : β 991 = 992 / 991 * (7928 / 7927 * (generic 49955953)) := by rw [hβ]; norm_num [continuation19, continuation1783, PathEnvelope.generic]
  have b7927 : β 7927 = 7928 / 7927 * (generic 49955953) := by rw [hβ]; norm_num [continuation19, continuation1783, PathEnvelope.generic]
  have b127 : β 127 = 1 := by rw [hβ]; norm_num [continuation19, continuation1783, PathEnvelope.generic]
  have bd : ∀ c : ℕ, c ≠ 3 → c ≠ 5 → c ≠ 19 → c ≠ 7 → c ≠ 223 → c ≠ 1783 → c ≠ 31 → c ≠ 991 → c ≠ 7927 → c ≠ 127 →
      β c = ((c : ℚ) + 1) / ((c : ℚ) - 1) :=
    fun c e3 e5 e19 e7 e223 e1783 e31 e991 e7927 e127 => by
      rw [hβ, if_neg e3, if_neg e5, if_neg e19, if_neg e7, if_neg e223, if_neg e1783, if_neg e31, if_neg e991, if_neg e7927, if_neg e127]
  have hB : ∀ p ∈ P, 1 + 1 / (p : ℚ) ≤ β p ∧ β p ≤ ((p : ℚ) + 1) / ((p : ℚ) - 1) := by
    intro p hp
    by_cases e3 : p = 3
    · subst e3; rw [b3]; norm_num [continuation19, continuation1783, PathEnvelope.generic]
    by_cases e5 : p = 5
    · subst e5; rw [b5]; norm_num [continuation19, continuation1783, PathEnvelope.generic]
    by_cases e19 : p = 19
    · subst e19; rw [b19]; norm_num [continuation19, continuation1783, PathEnvelope.generic]
    by_cases e7 : p = 7
    · subst e7; rw [b7]; norm_num [continuation19, continuation1783, PathEnvelope.generic]
    by_cases e223 : p = 223
    · subst e223; rw [b223]; norm_num [continuation19, continuation1783, PathEnvelope.generic]
    by_cases e1783 : p = 1783
    · subst e1783; rw [b1783]; norm_num [continuation19, continuation1783, PathEnvelope.generic]
    by_cases e31 : p = 31
    · subst e31; rw [b31]; norm_num [continuation19, continuation1783, PathEnvelope.generic]
    by_cases e991 : p = 991
    · subst e991; rw [b991]; norm_num [continuation19, continuation1783, PathEnvelope.generic]
    by_cases e7927 : p = 7927
    · subst e7927; rw [b7927]; norm_num [continuation19, continuation1783, PathEnvelope.generic]
    by_cases e127 : p = 127
    · subst e127; exact absurd hp h127
    rw [bd p e3 e5 e19 e7 e223 e1783 e31 e991 e7927 e127]; exact ⟨one_add_le_B (hP p hp).1.two_le, le_refl _⟩
  let γ := SimplePath.capped β
  have hg (p : ℕ) (hp : p ∈ P) : 1 + 1 / (p : ℚ) ≤ γ p ∧ γ p ≤ generic p :=
    SimplePath.capped_bounds β (hP p hp).1.two_le (hB p hp)
  have hpathcap (p : ℕ) (hp : 3931 ≤ p) : γ p ≤ SimplePath.pathWeight 2 p := by
    simp [γ, SimplePath.capped, hp]
  have hstep (p : ℕ) (hp : p ∈ P) (c : ℕ) (hc : c ∈ P) (hd : c ∣ p + 1)
      (hmin : ∀ r : ℕ, r.Prime → r ≠ 2 → r ∉ N → r ∣ p + 1 → c ≤ r) :
      (1 + 1 / (c : ℚ)) * γ p ≤ β c := by
    by_cases e3 : c = 3
    · subst e3
      obtain rfl : p = 5 := T3 p hp hd
      rw [show γ 5 = β 5 by norm_num [γ, SimplePath.capped], b3, b5]
      norm_num
    by_cases e5 : c = 5
    · subst e5
      obtain rfl : p = 19 := T5 p hp hd
      rw [show γ 19 = β 19 by norm_num [γ, SimplePath.capped], b5, b19]
      norm_num
    by_cases e19 : c = 19
    · subst e19
      have hmins (r : ℕ) (hr : r.Prime) (hr2 : r ≠ 2) (hr19 : r ≠ 19)
          (hrd : r ∣ p + 1) : r = 1783 ∨ 2497 ≤ r := by
        by_cases hrN : r ∈ N
        · exact Or.inr ((by decide : 2497 ≤ 4538).trans (hNz r hrN))
        have hrP := S1 r hr hr2 hrN p hp hrd
        have hrl := hmin r hr hr2 hrN hrd
        by_cases hmA : r ∈ SimpleAbundanceFloor.smallSimple
        swap
        · exact Or.inr (SimpleAbundanceFloor.free_prime_floor hP (K_pos hN hK) hKK1 E
            hA hrP hmA SimpleAbundanceFloor.smallSimple_witness)
        simp only [SimpleAbundanceFloor.smallSimple, Finset.mem_insert, Finset.mem_singleton] at hmA
        rcases hmA with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · omega
        · omega
        · omega
        · omega
        · have he := T31 p hp hrd
          norm_num [he] at hd
        · have he := T223 p hp hrd
          norm_num [he] at hd
        · have he := T991p p hp hrd
          norm_num [he] at hd
        · exact Or.inl rfl
        · exact Or.inr (by decide)
      have hsq := S4b 19 (by norm_num) (by decide) (big_notMem hNb (by decide)) p hp
      have hge : 67753 ≤ p := parent_floor (hP p hp).1 (hP p hp).2
        (by decide : Nat.Coprime 2 19) hd hsq
        (by decide : 67753 + 1 ≤ 2 * 19 * 1783)
        (fun r hr hr2 hr19 hrd => by rcases hmins r hr hr2 hr19 hrd with h | h <;> omega)
        (fun e he => pure_parent_19 (hP p hp).1
          (fun heq => by have hc := hcat p hp (by omega); omega)
          (fun heq => by have hc := hcat p hp (by omega); omega)
          (fun heq => h607 (heq ▸ hp)) he)
      have hγ : γ p ≤ (generic 172443) := by
        by_cases hlarge : 172443 ≤ p
        · exact (hg p hp).2.trans (generic_antitone (by decide) hlarge)
        exfalso
        have hdc := SimpleParent19Screen.parent_candidates_with_extra (hP p hp).1 hge (by omega) hd hsq
          (mod3 p hp (by omega)) (hpass p hp (by omega)) hmins (show 3931 ≤ q by omega)
          (fun r hr hr2 hr19 hrd hrlt => by
            by_cases hrN : r ∈ N
            · exact Or.inr (hNq r hrN hrlt)
            have hrP := S1 r hr hr2 hrN p hp hrd
            have hlow : 1783 ≤ r := by rcases hmins r hr hr2 hr19 hrd with h | h <;> omega
            exact Or.inl ⟨hpass r hrP hlow, mod3 r hrP hlow⟩)
        rcases hdc with h | h | ⟨_, h | h⟩ <;> omega
      rw [b19]
      rw [show (1 + 1 / ((19 : ℕ) : ℚ)) = 20 / 19 by norm_num]
      exact mul_le_mul_of_nonneg_left hγ (by norm_num)
    by_cases e7 : c = 7
    · subst e7
      obtain rfl : p = 223 := T7 p hp hd
      rw [show γ 223 = β 223 by norm_num [γ, SimplePath.capped], b7, b223]
      norm_num
    by_cases e223 : c = 223
    · subst e223
      obtain rfl : p = 1783 := T223 p hp hd
      rw [show γ 1783 = β 1783 by norm_num [γ, SimplePath.capped], b223, b1783]
      norm_num
    by_cases e1783 : c = 1783
    · subst e1783
      have hge := SimpleParent1783.candidates (hP p hp).1
        (mod3 p hp (by have := two_mul_le (hP 1783 hc).1 (hP 1783 hc).2 (hP p hp).1 (hP p hp).2 hd; omega))
        hd (S4b 1783 (by norm_num) (by decide) (big_notMem hNb (by decide)) p hp)
        (fun r hr hr2 hrd => if hrN : r ∈ N then by have := hNz r hrN; omega
          else hmin r hr hr2 hrN hrd)
      have hγ : γ p ≤ continuation1783 := by
        rcases hge with rfl | hge
        · exact (hpathcap 228223 (by decide)).trans continuation1783_caps.1
        · exact ((hg p hp).2.trans (generic_antitone (by decide) hge)).trans continuation1783_caps.2
      rw [b1783]
      rw [show (1 + 1 / ((1783 : ℕ) : ℚ)) = 1784 / 1783 by norm_num]
      exact mul_le_mul_of_nonneg_left hγ (by norm_num)
    by_cases e31 : c = 31
    · subst e31
      obtain rfl : p = 991 := T31 p hp hd
      rw [show γ 991 = β 991 by norm_num [γ, SimplePath.capped], b31, b991]
      norm_num
    by_cases e991 : c = 991
    · subst e991
      obtain rfl : p = 7927 := T991p p hp hd
      rw [b991]
      rw [show (1 + 1 / ((991 : ℕ) : ℚ)) = 992 / 991 by norm_num]
      exact mul_le_mul_of_nonneg_left ((SimplePath.capped_le β 7927).trans_eq b7927) (by norm_num)
    by_cases e7927 : c = 7927
    · subst e7927
      have hge : 49955953 ≤ p := parent_floor (hP p hp).1 (hP p hp).2
        (by decide : Nat.Coprime 2 7927) hd
        (S4b 7927 (by norm_num) (by norm_num) h7927N p hp)
        (by decide : 49955953 + 1 ≤ 2 * 7927 * 3151) (fun r hr hr2 _ hrd => by
          by_cases hrN : r ∈ N
          · exact (by decide : 3151 ≤ 4538).trans (hNz r hrN)
          · exact (by decide : 3151 ≤ 7927).trans (hmin r hr hr2 hrN hrd))
        (fun e he => pure_parent_7927 (hP p hp).1 he)
      rw [b7927]
      exact step_ge (t := 49955953) (by norm_num) hge (hg p hp).2 (by norm_num [generic])
    by_cases e127 : c = 127
    · subst e127
      exact absurd hc h127
    rw [bd c e3 e5 e19 e7 e223 e1783 e31 e991 e7927 e127]
    exact (mul_le_mul_of_nonneg_left (hg p hp).2 (by positivity)).trans
      (B_step (hP c hc).1.two_le (two_mul_le (hP c hc).1 (hP c hc).2 (hP p hp).1 (hP p hp).2 hd))
  let cM (p : ℕ) : ℚ := if p = 8191 then 1 else if p = 131071 then mersenne131071
    else if p = 524287 then mersenne524287 else β p
  let M := (∏ p ∈ SimpleMersenneBound.small, cM p) * remainingMersenne
  have hcM (p : ℕ) (hp : p ∈ SimpleMersenneBound.small) : 1 ≤ cM p := by
    simp only [SimpleMersenneBound.small, Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      norm_num [cM, b3, b7, b31, b127, mersenne8191, mersenne131071, mersenne524287,
        continuation19, continuation1783, generic]
  have hcap (p : ℕ) (hp : p ∈ P) : γ p ≤ cM p := by
    dsimp [cM]
    split_ifs with h₁ h₂ h₃
    · subst p
      exact absurd hp h8191
    · subst p
      exact (hpathcap _ (by decide)).trans mersenne_caps.2.1
    · subst p
      exact (hpathcap _ (by decide)).trans mersenne_caps.2.2
    · exact SimplePath.capped_le β p
  refine WeightedFiber.balance_from_leaves hP hN hK hKr hNb (2986 / 10000000)
    (by norm_num) E hm T3 γ ?_ hg ?_ M ?_ ?_
  · intro L hLP hL
    apply HigherCertificate.simple_mid_leaves N L
      (fun p hp => (by decide : 4538 ≤ 4538).trans (hNz p hp)) hD
      (fun p hp => (hP p (hLP hp)).1) hL γ
    · intro p hp
      have hx := hg p (hLP hp)
      exact ⟨(by positivity : 0 ≤ 1 + 1 / (p : ℚ)).trans hx.1, hx.2⟩
    · intro p _ hpg
      exact (hpathcap p hpg).trans (SimplePath.path_le_old 2 p)
  · intro p hp c hc hd hmin _
    apply SimplePath.capped_step_of (hP p hp).1 (hP p hp).2 (hP c hc).1 (hP c hc).2
      hd (hstep p hp c hc hd hmin) (T3 p hp) (T3 c hc)
    intro hcg r hr hr2 hrd
    by_cases hrN : r ∈ N
    · exact (by decide : 3931 ≤ 4538).trans (hNz r hrN)
    · exact hcg.trans (hmin r hr hr2 hrN hrd)
  · intro L hLP hLm
    exact SimpleMersenneBound.product_bound L γ cM (fun p hp => (hP p (hLP hp)).1) hLm
      (fun p hp => ⟨(by positivity : 0 ≤ 1 + 1 / (p : ℚ)).trans (hg p (hLP hp)).1, (hg p (hLP hp)).2⟩)
      (fun p hp _ => hcap p (hLP hp)) hcM
  · have hEq : M = β 3 * β 7 * β 31 * β 127 *
        (mersenne131071 * mersenne524287 * remainingMersenne) := by
      unfold M SimpleMersenneBound.small
      rw [Finset.prod_insert (by decide), Finset.prod_insert (by decide), Finset.prod_insert (by decide),
        Finset.prod_insert (by decide), Finset.prod_insert (by decide), Finset.prod_insert (by decide),
        Finset.prod_singleton]
      norm_num [cM] <;> ring
    rw [hEq, b3, b7, b31, b127]
    simpa only [mul_one, mul_assoc] using balance_bound_mid


end Erdos1052.TerminalBounds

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

theorem mid_impossible_of_simple
    {n : ℕ} {S : Finset ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n)
    (hadm1 : ∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z)
    (hadm2 : ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097)
    (hcard : 5 ≤ S.card) (h8191 : ¬ (8191 ∣ n ∧ 8191 ∉ S)) (hF : 65537 ^ 2 ∣ n) (hM : 414721 ^ 2 ∣ n)
    (ha32 : padicValNat 2 n % 32 = 16) (ha5 : 5 ∣ padicValNat 2 n)
    (hsimple : 7927 ∣ n ∧ 7927 ∉ S)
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
  have m7927 : 7927 ∈ P :=
    (hmem 7927).mpr ⟨by norm_num, by decide, hsimple.1, hsimple.2⟩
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
  have n8191 : 8191 ∉ P := by
    intro hx
    obtain ⟨_, _, hd, hns⟩ := (hmem 8191).mp hx
    exact h8191 ⟨hd, hns⟩
  have hlow := (MidBudget.cost_cap hcard S hfixed hmin hadm').1
  obtain ⟨q, hq, hNq⟩ := MidBudget.small_unique hcard S hfixed hmin hadm'
  exact node_simple_mid hP hNS hK hKr hKK1 hlow hq hNq
    (fun U hU => MidBudget.smooth_weight_bound hcard S U hfixed hmin hadm'
      (fun p hp => (hNS p hp).1) hU)
    E hm T3 T5 hcat m3 m5 m7 m19 m31 m223 m991 m1783 m7927 hsimple.2 n607 n8191


end Erdos1052.TerminalBounds

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R2_H1_R1_H2_R2

def H1 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ¬ Squarefree (n / 2 ^ padicValNat 2 n) →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) →
    (∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z) →
    ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097 →
    4 ∣ padicValNat 2 n → 3 ∣ n → 5 ∣ n → 7 ∣ n → 19 ∣ n →
    (∀ N : Finset ℕ, S ⊆ N → (∀ z ∈ N, z.Prime ∧ 128 ≤ z ∧ N.card + 3 ≤ z) →
      ∏ z ∈ N, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (N.card : ℚ))) ≤ 2101 / 2097 →
      (∃ z ∈ N, z ∣ 2 ^ padicValNat 2 n + 1 ∧ z % 3 = 2) ∧
      ∀ z ∈ N, z % 3 = 2 → Even (n.factorization z)) →
    16 ∣ padicValNat 2 n → padicValNat 2 n % 64 ≠ 32 →
    31 ∣ n →
    (∀ q : ℕ, q.Prime → q ∣ n → q < 1899 →
      q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31 ∨ q = 223 ∨ q = 991 ∨ q = 1783) →
    223 ∣ n → 991 ∣ n → 1783 ∣ n → 48 ≤ padicValNat 2 n →
    2501 / 2500 < ∏ z ∈ S, (1 + 5 / (z : ℚ)) →
    2 ≤ S.card → padicValNat 2 n % 32 = 16 → 65537 ^ 2 ∣ n →
    ¬ 3 ∣ padicValNat 2 n → ¬ 7 ∣ padicValNat 2 n →
    16 ∣ n.factorization 65537 →
    (n.factorization 65537 % 32 = 16 ∨ 128 ∣ n.factorization 65537) →
    5 ∣ padicValNat 2 n → 414721 ^ 2 ∣ n → 4 ≤ S.card →
    (7927 ∣ n ∧ 7927 ∉ S) → S.card = 4 → padicValNat 2 n ≤ A

def H2 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ¬ Squarefree (n / 2 ^ padicValNat 2 n) →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) →
    (∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z) →
    ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097 →
    4 ∣ padicValNat 2 n → 3 ∣ n → 5 ∣ n → 7 ∣ n → 19 ∣ n →
    (∀ N : Finset ℕ, S ⊆ N → (∀ z ∈ N, z.Prime ∧ 128 ≤ z ∧ N.card + 3 ≤ z) →
      ∏ z ∈ N, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (N.card : ℚ))) ≤ 2101 / 2097 →
      (∃ z ∈ N, z ∣ 2 ^ padicValNat 2 n + 1 ∧ z % 3 = 2) ∧
      ∀ z ∈ N, z % 3 = 2 → Even (n.factorization z)) →
    16 ∣ padicValNat 2 n → padicValNat 2 n % 64 ≠ 32 →
    31 ∣ n →
    (∀ q : ℕ, q.Prime → q ∣ n → q < 1899 →
      q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31 ∨ q = 223 ∨ q = 991 ∨ q = 1783) →
    223 ∣ n → 991 ∣ n → 1783 ∣ n → 48 ≤ padicValNat 2 n →
    2501 / 2500 < ∏ z ∈ S, (1 + 5 / (z : ℚ)) →
    2 ≤ S.card → padicValNat 2 n % 32 = 16 → 65537 ^ 2 ∣ n →
    ¬ 3 ∣ padicValNat 2 n → ¬ 7 ∣ padicValNat 2 n →
    16 ∣ n.factorization 65537 →
    (n.factorization 65537 % 32 = 16 ∨ 128 ∣ n.factorization 65537) →
    5 ∣ padicValNat 2 n → 414721 ^ 2 ∣ n → 4 ≤ S.card →
    (7927 ∣ n ∧ 7927 ∉ S) → 5 ≤ S.card → S.card ≤ 8 → 8191 ∣ n → 8191 ∉ S →
    padicValNat 2 n ≤ A

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R2_H1_R1.H2 := by
  rintro ⟨A, hA⟩ ⟨B, hB⟩
  refine ⟨max A B, ?_⟩
  intro n h hsquare S hS hadm1 hadm2 h4 h3 h5 h7 h19 hres h16 h64 h31 hsmall h223 h991 h1783 hm
    hY hcard2 ha32 hF hn3 hn7 he16 hepar ha5 hM hcardlo hsimple hcardhi
  by_cases h9 : 9 ≤ S.card
  · exact (Erdos1052.TerminalBounds.high_impossible_of_simple h hS hadm1 hadm2 h9 hF hM ha32 ha5
      hsimple h3 h5 h7 h19 h31 h223 h991 h1783 hm hsmall).elim
  by_cases hfour : S.card = 4
  · exact (hA n h hsquare S hS hadm1 hadm2 h4 h3 h5 h7 h19 hres h16 h64 h31 hsmall h223 h991 h1783 hm
      hY hcard2 ha32 hF hn3 hn7 he16 hepar ha5 hM hcardlo hsimple hfour).trans (le_max_left _ _)
  have h5' : 5 ≤ S.card := Nat.succ_le_of_lt (lt_of_le_of_ne hcardlo (Ne.symm hfour))
  by_cases h8191 : 8191 ∣ n ∧ 8191 ∉ S
  · have h8 : S.card ≤ 8 := Nat.le_of_lt_succ (Nat.lt_of_not_ge h9)
    exact (hB n h hsquare S hS hadm1 hadm2 h4 h3 h5 h7 h19 hres h16 h64 h31 hsmall h223 h991 h1783 hm
      hY hcard2 ha32 hF hn3 hn7 he16 hepar ha5 hM hcardlo hsimple h5' h8 h8191.1 h8191.2).trans
      (le_max_right _ _)
  · exact (Erdos1052.TerminalBounds.mid_impossible_of_simple h hS hadm1 hadm2 h5' h8191 hF hM ha32 ha5
      hsimple h3 h5 h7 h19 h31 h223 h991 h1783 hm hsmall).elim

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R2_H1_R1_H2_R2
