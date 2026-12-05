import OMAReductions.R_Arxiv_2607_08366_min_modulus_R2_H2_R1

-- Reduction Arxiv.2607.08366.min_modulus.R2.H2.R1.H3.R1 of step Arxiv.2607.08366.min_modulus.R2.H2.R1.H3
-- Credit: @jeongminl. Copied with credit: bound_n7, bound_n8 and their development from reduction
-- Arxiv.2607.08366.min_modulus.R1.H1.R2 (@alireza-karimi, pull request #51229); merge_pair from
-- Arxiv.2607.08366.min_modulus.R1.H2.R1 (@connoranderson, pull request #18714); halve from
-- Arxiv.2607.08366.min_modulus.R1 (@rorcores).

/-!
# Sizes five to eight: what is left after counting and the 2-adic descent

The target is Conjecture 1 for `5 ≤ n ≤ 8`. This file proves it outright for `n = 5` and `n = 6`,
and for all odd moduli. For `n = 7, 8` it leaves three cores.

Counting (Theorem 7 of the notes). Let `e` be the number of pairs `{a, a + N/2}` in `A`. A valid
`n`-set needs `N ≥ 27, 58, 88, 180` for `n = 5, 6, 7, 8`, and `N ≥ 30, 62, 91, 184` when `e = 0`.
The ingredients, all proved here, are these:
* the squarefree sums of each size are distinct and avoid every sum with a repeated element;
* a Bonferroni count gives `|2.A| ≥ n - e` and `|A + 2.A| ≥ C(n+1,2) - 2e`, using that `ZMod N`
  has at most one element of order two;
* the duality `|iA| + |(n-i)A| ≤ N + C(n,i)`, by reflecting through the total sum.

Descent for an even modulus `N = 2M`. An antipodal pair merges to a valid `(n-1)`-set modulo `M`
(lemma `merge_pair` of the sibling reduction `R1.H2.R1`). A parity class of `n - 1` elements halves
to one (lemma `halve` of `R1`), and halving keeps the absence of antipodal pairs. So for `n = 7`
an unbalanced set without antipodal pairs halves to a 6-set modulo `M < 62` without antipodal
pairs, which counting excludes. A set with an antipodal pair merges to a valid 6-set modulo
`M < 62`, which forces `N = 120`. For `n = 8` both descents reach a valid 7-set modulo `N/2 < 124`.

Odd moduli for `n = 7, 8` are the lemmas `bound_n7` and `bound_n8` of the merged reduction
`R1.H1.R2`, copied here with their whole development (credit: the authors of `R1.H1.R2`).

What remains:
* `H1`, `H2`: balanced sets (two residues of each parity) without antipodal pairs for `n = 7, 8`,
  in the range the counting leaves. Exhaustive search finds none. The smallest balanced valid
  sets have `N = 156` and `N = 312`.
* `H3`: the cap modulus `120 = 2^7 - 2^3` for sets that contain an antipodal pair.
-/

namespace OMA.R_Arxiv_2607_08366_min_modulus_R2_H2_R1_H3_R1

open Finset Arxiv.«2607.08366»
open scoped Pointwise

/-- Balanced, antipodal-free valid sets of seven residues modulo an even `N < 124`. -/
def H1 : Prop :=
  ∀ N : ℕ, 92 ≤ N → N < 124 → N % 2 = 0 →
    ∀ A : Finset (ZMod N), #A = 7 → Set.InjOn (fun x => 2 * x) (A : Set (ZMod N)) →
      2 ≤ #(A.filter fun a => a.val % 2 = 0) → 2 ≤ #(A.filter fun a => a.val % 2 = 1) →
        ¬ IsValidMod A

/-- Balanced, antipodal-free valid sets of eight residues modulo an even `N < 248`. -/
def H2 : Prop :=
  ∀ N : ℕ, 184 ≤ N → N < 248 → N % 2 = 0 →
    ∀ A : Finset (ZMod N), #A = 8 → Set.InjOn (fun x => 2 * x) (A : Set (ZMod N)) →
      2 ≤ #(A.filter fun a => a.val % 2 = 0) → 2 ≤ #(A.filter fun a => a.val % 2 = 1) →
        ¬ IsValidMod A

/-- No valid set of seven residues modulo `120` contains both `0` and `60`. -/
def H3 : Prop :=
  ∀ A : Finset (ZMod 120), #A = 7 → (0 : ZMod 120) ∈ A → (60 : ZMod 120) ∈ A → ¬ IsValidMod A

section

/-! ### Section 1: Core odd-modulus and `IsValidMod` lemmas -/

private lemma mul_two_inj {N : ℕ} (hodd : N % 2 = 1) :
    Function.Injective (fun x : ZMod N => (2 : ZMod N) * x) := by
  have hcop : Nat.Coprime 2 N := by
    rw [Nat.coprime_comm]
    exact Nat.Coprime.symm (by rw [Nat.coprime_two_left]; exact Nat.odd_iff.2 hodd)
  have hu : IsUnit (2 : ZMod N) := (ZMod.isUnit_iff_coprime 2 N).2 hcop
  intro x y hxy
  exact hu.mul_left_cancel hxy

private lemma mul_two_cancel {N : ℕ} (hodd : N % 2 = 1) {x y : ZMod N}
    (h : 2 * x = 2 * y) : x = y :=
  mul_two_inj hodd h

private lemma add_self_cancel {N : ℕ} (hodd : N % 2 = 1) {x y : ZMod N}
    (h : x + x = y + y) : x = y :=
  mul_two_cancel hodd (by linear_combination h)

private lemma finset_val_sum {α : Type*} [AddCommMonoid α] (s : Finset α) :
    s.val.sum = ∑ x ∈ s, x :=
  Finset.sum_val s

/-- Master forbidden-relation lemma: if a multiset `P` supported on `A` and a finset `Q ⊆ A`
have the same cardinality and the same sum in `ZMod N`, then `P = Q.val`. -/
private lemma multiset_eq_of_valid {N : ℕ} {A : Finset (ZMod N)} (hv : IsValidMod A)
    (P : Multiset (ZMod N)) (hP : ∀ x ∈ P, x ∈ A)
    (Q : Finset (ZMod N)) (hQ : Q ⊆ A)
    (hcard : P.card = #Q) (hsum : P.sum = ∑ x ∈ Q, x) :
    P = Q.val := by
  classical
  let m : ZMod N → ℕ := fun x => 1 + P.count x - (if x ∈ Q then 1 else 0)
  have hle : ∀ x, (if x ∈ Q then 1 else 0) ≤ 1 + P.count x := fun x => by split_ifs <;> omega
  have hsum_count : ∑ x ∈ A, P.count x = P.card := by
    rw [← Multiset.toFinset_sum_count_eq P]
    symm
    apply Finset.sum_subset
    · intro x hx
      exact hP x (Multiset.mem_toFinset.1 hx)
    · intro x _ hx
      exact Multiset.count_eq_zero.2 (fun h => hx (Multiset.mem_toFinset.2 h))
  have hsum_ind : ∑ x ∈ A, (if x ∈ Q then (1 : ℕ) else 0) = #Q := by
    rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.inter_eq_right.2 hQ]
    simp
  have hm_card : ∑ x ∈ A, m x = #A := by
    have h1 : ∑ x ∈ A, (m x + (if x ∈ Q then 1 else 0)) = ∑ x ∈ A, (1 + P.count x) := by
      refine Finset.sum_congr rfl fun x _ => ?_
      dsimp only [m]
      have := hle x
      omega
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, hsum_ind, hsum_count,
      Finset.sum_const, smul_eq_mul, mul_one] at h1
    omega
  have hsum_P_mul : ∑ x ∈ A, (P.count x : ZMod N) * x = P.sum := by
    have h1 : ∑ x ∈ P.toFinset, (P.count x : ZMod N) * x = P.sum := by
      simpa [nsmul_eq_mul] using (Finset.sum_multiset_count P).symm
    rw [← h1]
    symm
    apply Finset.sum_subset
    · intro x hx; exact hP x (Multiset.mem_toFinset.1 hx)
    · intro x _ hx
      rw [Multiset.count_eq_zero.2 (fun h => hx (Multiset.mem_toFinset.2 h))]
      simp
  have hsum_Q_mul : ∑ x ∈ A, ((if x ∈ Q then (1 : ℕ) else 0 : ℕ) : ZMod N) * x = ∑ x ∈ Q, x := by
    have : ∀ x ∈ A, ((if x ∈ Q then (1 : ℕ) else 0 : ℕ) : ZMod N) * x =
        if x ∈ Q then x else 0 := fun x _ => by split_ifs <;> simp
    rw [Finset.sum_congr rfl this, ← Finset.sum_filter, Finset.filter_mem_eq_inter,
      Finset.inter_eq_right.2 hQ]
  have hm_sum : ∑ x ∈ A, (m x : ZMod N) * x = ∑ x ∈ A, x := by
    have h1 : ∀ x ∈ A, (m x : ZMod N) * x + ((if x ∈ Q then (1 : ℕ) else 0 : ℕ) : ZMod N) * x =
        x + (P.count x : ZMod N) * x := by
      intro x _
      have hx : m x + (if x ∈ Q then 1 else 0) = 1 + P.count x := by
        dsimp only [m]; have := hle x; omega
      have hx' : ((m x : ZMod N) + ((if x ∈ Q then (1 : ℕ) else 0 : ℕ) : ZMod N)) =
          1 + (P.count x : ZMod N) := by
        have hcast := congrArg (Nat.cast (R := ZMod N)) hx
        simpa using hcast
      linear_combination x * hx'
    have h2 : ∑ x ∈ A, (m x : ZMod N) * x +
        ∑ x ∈ A, ((if x ∈ Q then (1 : ℕ) else 0 : ℕ) : ZMod N) * x =
        ∑ x ∈ A, x + ∑ x ∈ A, (P.count x : ZMod N) * x := by
      rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl h1
    rw [hsum_Q_mul, hsum_P_mul, hsum] at h2
    linear_combination h2
  have hm1 := hv m hm_card hm_sum
  ext x
  by_cases hxA : x ∈ A
  · have hmx := hm1 x hxA
    dsimp only [m] at hmx
    by_cases hxQ : x ∈ Q
    · rw [if_pos hxQ] at hmx
      rw [Multiset.count_eq_one_of_mem Q.nodup hxQ]
      omega
    · rw [if_neg hxQ] at hmx
      rw [Multiset.count_eq_zero.2 hxQ]
      omega
  · have h1 : P.count x = 0 := Multiset.count_eq_zero.2 (fun h => hxA (hP x h))
    have h2 : Q.val.count x = 0 := Multiset.count_eq_zero.2 (fun h => hxA (hQ h))
    rw [h1, h2]

/-- Sidon + No-3-AP combined: if `a + b = c + d` in `A` with `c ≠ d`, then `{a, b} = {c, d}`. -/
private lemma sidon_of_valid {N : ℕ} {A : Finset (ZMod N)} (hv : IsValidMod A)
    {a b c d : ZMod N} (ha : a ∈ A) (hb : b ∈ A) (hc : c ∈ A) (hd : d ∈ A)
    (hcd : c ≠ d) (heq : a + b = c + d) :
    (a = c ∧ b = d) ∨ (a = d ∧ b = c) := by
  classical
  have hP : ∀ x ∈ ({a, b} : Multiset (ZMod N)), x ∈ A := by
    intro x hx; simp at hx; rcases hx with rfl | rfl <;> assumption
  have hQ : ({c, d} : Finset (ZMod N)) ⊆ A := by
    intro x hx; simp at hx; rcases hx with rfl | rfl <;> assumption
  have hcard : ({a, b} : Multiset (ZMod N)).card = #({c, d} : Finset (ZMod N)) := by
    rw [Finset.card_pair hcd]; simp
  have hsum : ({a, b} : Multiset (ZMod N)).sum = ∑ x ∈ ({c, d} : Finset (ZMod N)), x := by
    rw [Finset.sum_pair hcd]; simp [heq]
  have hmeq := multiset_eq_of_valid hv {a, b} hP {c, d} hQ hcard hsum
  have hmem_a : a ∈ ({c, d} : Finset (ZMod N)).val := by
    rw [← hmeq]; simp
  have hmem_b : b ∈ ({c, d} : Finset (ZMod N)).val := by
    rw [← hmeq]; simp
  have hca : a = c ∨ a = d := by simpa using hmem_a
  have hcb : b = c ∨ b = d := by simpa using hmem_b
  rcases hca with rfl | rfl
  · left; exact ⟨rfl, by linear_combination heq⟩
  · right; exact ⟨rfl, by linear_combination heq⟩

/-- No 3-AP: `a + b = 2 * c` with `a, b, c ∈ A` forces `a = c ∧ b = c`. -/
private lemma no_3ap_of_valid_odd {N : ℕ} (hodd : N % 2 = 1) {A : Finset (ZMod N)}
    (hv : IsValidMod A) {a b c : ZMod N} (ha : a ∈ A) (hb : b ∈ A) (hc : c ∈ A)
    (heq : a + b = 2 * c) : a = c ∧ b = c := by
  by_cases hab : a = b
  · subst hab
    have h : a = c := mul_two_cancel hodd (by linear_combination heq)
    exact ⟨h, h⟩
  · exfalso
    have h := sidon_of_valid hv hc hc ha hb hab (by linear_combination -heq)
    rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> exact hab (by rw [← h1, ← h2])

/-- Distinctness of pair differences in a valid odd set. -/
private lemma diff_inj_of_valid {N : ℕ} (hodd : N % 2 = 1) {A : Finset (ZMod N)}
    (hv : IsValidMod A) {a b c d : ZMod N} (ha : a ∈ A) (hb : b ∈ A) (hc : c ∈ A) (hd : d ∈ A)
    (hab : a ≠ b) (heq : a - b = c - d) : a = c ∧ b = d := by
  have hsum : a + d = c + b := by linear_combination heq
  by_cases hcb : c = b
  · subst hcb
    have h3 := no_3ap_of_valid_odd hodd hv ha hd hc (by linear_combination hsum)
    exact absurd h3.1 hab
  · rcases sidon_of_valid hv ha hd hc hb hcb hsum with ⟨h1, h2⟩ | ⟨h1, _⟩
    · exact ⟨h1, h2.symm⟩
    · exact absurd h1 hab

/-- No `2 * x + y = u + v + w` when `u, v, w` are distinct elements of `A`. -/
private lemma no_two_plus_one_eq_three {N : ℕ} {A : Finset (ZMod N)} (hv : IsValidMod A)
    {x y u v w : ZMod N} (hx : x ∈ A) (hy : y ∈ A) (hu : u ∈ A) (hv' : v ∈ A) (hw : w ∈ A)
    (huv : u ≠ v) (huw : u ≠ w) (hvw : v ≠ w)
    (heq : 2 * x + y = u + v + w) : False := by
  classical
  let P : Multiset (ZMod N) := {x, x, y}
  let Q : Finset (ZMod N) := {u, v, w}
  have hP : ∀ z ∈ P, z ∈ A := by
    intro z hz; simp [P] at hz; rcases hz with rfl | rfl | rfl <;> assumption
  have hQ : Q ⊆ A := by
    intro z hz; simp [Q] at hz; rcases hz with rfl | rfl | rfl <;> assumption
  have hQcard : #Q = 3 := by
    simp [Q, Finset.card_insert_of_notMem, huv, huw, hvw]
  have hQsum : ∑ z ∈ Q, z = u + v + w := by
    simp [Q, Finset.sum_insert, huv, huw, hvw]; ring
  have hPcard : P.card = #Q := by rw [hQcard]; simp [P]
  have hPsum : P.sum = ∑ z ∈ Q, z := by rw [hQsum]; simp [P]; linear_combination heq
  have hmeq := multiset_eq_of_valid hv P hP Q hQ hPcard hPsum
  have hcnt : P.count x = Q.val.count x := by rw [hmeq]
  have h1 : 2 ≤ P.count x := by
    simp [P]
  have h2 : Q.val.count x ≤ 1 := Multiset.nodup_iff_count_le_one.1 Q.nodup x
  omega

/-- No `4 * x = a + b + c + d` when `a, b, c, d` are 4 distinct elements of `A`. -/
private lemma no_four_eq_four_distinct {N : ℕ} {A : Finset (ZMod N)} (hv : IsValidMod A)
    {x a b c d : ZMod N} (hx : x ∈ A) (ha : a ∈ A) (hb : b ∈ A) (hc : c ∈ A) (hd : d ∈ A)
    (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d)
    (heq : 4 * x = a + b + c + d) : False := by
  classical
  let P : Multiset (ZMod N) := {x, x, x, x}
  let Q : Finset (ZMod N) := {a, b, c, d}
  have hP : ∀ z ∈ P, z ∈ A := by
    intro z hz; simp [P] at hz; rcases hz with rfl; exact hx
  have hQ : Q ⊆ A := by
    intro z hz; simp [Q] at hz; rcases hz with rfl | rfl | rfl | rfl <;> assumption
  have hQcard : #Q = 4 := by
    simp [Q, Finset.card_insert_of_notMem, hab, hac, had, hbc, hbd, hcd]
  have hQsum : ∑ z ∈ Q, z = a + b + c + d := by
    simp [Q, Finset.sum_insert, hab, hac, had, hbc, hbd, hcd]; ring
  have hPcard : P.card = #Q := by rw [hQcard]; simp [P]
  have hPsum : P.sum = ∑ z ∈ Q, z := by rw [hQsum]; simp [P]; linear_combination heq
  have hmeq := multiset_eq_of_valid hv P hP Q hQ hPcard hPsum
  have hcnt : P.count x = Q.val.count x := by rw [hmeq]
  have h1 : 4 ≤ P.count x := by simp [P]
  have h2 : Q.val.count x ≤ 1 := Multiset.nodup_iff_count_le_one.1 Q.nodup x
  omega

/-- Distinct `k`-subset sums of a valid set `A`: `#((A.powersetCard k).image sum) = (#A).choose k`. -/
private lemma subset_sum_inj {N : ℕ} {A : Finset (ZMod N)} (hv : IsValidMod A) (k : ℕ) :
    Set.InjOn (fun S : Finset (ZMod N) => ∑ x ∈ S, x) (A.powersetCard k : Set (Finset (ZMod N))) := by
  intro S hS T hT hsum
  rw [Finset.mem_coe, Finset.mem_powersetCard] at hS hT
  have hmeq := multiset_eq_of_valid hv S.val (fun x hx => hS.1 hx) T hT.1
    (by rw [Finset.card_val, hS.2, hT.2]) (by simpa using hsum)
  exact Finset.val_injective hmeq

private lemma card_powersetCard_sum {N : ℕ} {A : Finset (ZMod N)} (hv : IsValidMod A) (k : ℕ) :
    #((A.powersetCard k).image (fun S => ∑ x ∈ S, x)) = (#A).choose k := by
  rw [Finset.card_image_of_injOn (subset_sum_inj hv k), Finset.card_powersetCard]

/-! ### Section 2: Unconditional `U`-pair bound `≤ 3` -/

private lemma pair_cross_inter {N : ℕ} (hodd : N % 2 = 1) {A : Finset (ZMod N)}
    (hv : IsValidMod A) {d : ZMod N} (hd0 : d ≠ 0)
    {P1 Q1 P2 Q2 : Finset (ZMod N)}
    (hP1 : P1 ∈ A.powersetCard 2) (hQ1 : Q1 ∈ A.powersetCard 2)
    (hP2 : P2 ∈ A.powersetCard 2) (hQ2 : Q2 ∈ A.powersetCard 2)
    (hd1 : Disjoint P1 Q1) (hd2 : Disjoint P2 Q2)
    (hs1 : (∑ x ∈ Q1, x) - (∑ x ∈ P1, x) = d)
    (hs2 : (∑ x ∈ Q2, x) - (∑ x ∈ P2, x) = d)
    (hne : (P1, Q1) ≠ (P2, Q2)) :
    P1 ≠ P2 ∧ Q1 ≠ Q2 ∧ ¬ (P1 = Q2 ∧ Q1 = P2) ∧
    ¬ Disjoint P1 Q2 ∧ ¬ Disjoint P2 Q1 ∧
    (Disjoint P1 P2 ∨ Disjoint Q1 Q2) := by
  classical
  rw [Finset.mem_powersetCard] at hP1 hQ1 hP2 hQ2
  have hP12 : P1 ≠ P2 := by
    intro h; subst h
    have hq : ∑ x ∈ Q1, x = ∑ x ∈ Q2, x := by linear_combination hs1 - hs2
    have := subset_sum_inj hv 2 (Finset.mem_powersetCard.2 hQ1) (Finset.mem_powersetCard.2 hQ2) hq
    exact hne (Prod.ext rfl this)
  have hQ12 : Q1 ≠ Q2 := by
    intro h; subst h
    have hp : ∑ x ∈ P1, x = ∑ x ∈ P2, x := by linear_combination hs2 - hs1
    have := subset_sum_inj hv 2 (Finset.mem_powersetCard.2 hP1) (Finset.mem_powersetCard.2 hP2) hp
    exact hne (Prod.ext this rfl)
  have hnorev : ¬ (P1 = Q2 ∧ Q1 = P2) := by
    rintro ⟨rfl, rfl⟩
    have : 2 * d = 0 := by linear_combination -(hs1 + hs2)
    exact hd0 (mul_two_cancel hodd (by simpa using this))
  have hcross1 : ¬ Disjoint P1 Q2 := by
    intro hdj
    have hUsub : P1 ∪ Q2 ⊆ A := Finset.union_subset hP1.1 hQ2.1
    have hUcard : (P2.val + Q1.val).card = #(P1 ∪ Q2) := by
      rw [Finset.card_union_of_disjoint hdj, Multiset.card_add, Finset.card_val, Finset.card_val,
        hP1.2, hQ1.2, hP2.2, hQ2.2]
    have hUsum : (P2.val + Q1.val).sum = ∑ x ∈ P1 ∪ Q2, x := by
      rw [Finset.sum_union hdj, Multiset.sum_add, finset_val_sum, finset_val_sum]
      linear_combination hs1 - hs2
    have hmeq := multiset_eq_of_valid hv (P2.val + Q1.val)
      (fun x hx => by
        rw [Multiset.mem_add] at hx
        rcases hx with hx | hx
        · exact hP2.1 hx
        · exact hQ1.1 hx)
      (P1 ∪ Q2) hUsub hUcard hUsum
    have hsub : P1 ⊆ P2 := by
      intro x hx
      have hx' : x ∈ P2.val + Q1.val := by
        rw [hmeq]; exact Finset.mem_union_left Q2 hx
      rw [Multiset.mem_add] at hx'
      rcases hx' with hx' | hx'
      · exact hx'
      · exact absurd hx' (Finset.disjoint_left.1 hd1 hx)
    exact hP12 (Finset.eq_of_subset_of_card_le hsub (by rw [hP1.2, hP2.2]))
  have hcross2 : ¬ Disjoint P2 Q1 := by
    intro hdj
    have hUsub : P2 ∪ Q1 ⊆ A := Finset.union_subset hP2.1 hQ1.1
    have hUcard : (P1.val + Q2.val).card = #(P2 ∪ Q1) := by
      rw [Finset.card_union_of_disjoint hdj, Multiset.card_add, Finset.card_val, Finset.card_val,
        hP1.2, hQ1.2, hP2.2, hQ2.2]
    have hUsum : (P1.val + Q2.val).sum = ∑ x ∈ P2 ∪ Q1, x := by
      rw [Finset.sum_union hdj, Multiset.sum_add, finset_val_sum, finset_val_sum]
      linear_combination hs2 - hs1
    have hmeq := multiset_eq_of_valid hv (P1.val + Q2.val)
      (fun x hx => by
        rw [Multiset.mem_add] at hx
        rcases hx with hx | hx
        · exact hP1.1 hx
        · exact hQ2.1 hx)
      (P2 ∪ Q1) hUsub hUcard hUsum
    have hsub : P2 ⊆ P1 := by
      intro x hx
      have hx' : x ∈ P1.val + Q2.val := by
        rw [hmeq]; exact Finset.mem_union_left Q1 hx
      rw [Multiset.mem_add] at hx'
      rcases hx' with hx' | hx'
      · exact hx'
      · exact absurd hx' (Finset.disjoint_left.1 hd2 hx)
    exact hP12 (Finset.eq_of_subset_of_card_le hsub (by rw [hP2.2, hP1.2])).symm
  have hnoswap : Disjoint P1 P2 ∨ Disjoint Q1 Q2 := by
    by_contra h
    push Not at h
    rcases Finset.not_disjoint_iff.1 h.1 with ⟨a, ha1, ha2⟩
    rcases Finset.not_disjoint_iff.1 h.2 with ⟨u, hu1, hu2⟩
    obtain ⟨b, hb1, hab⟩ : ∃ b ∈ P1, b ≠ a := by
      have : 1 < #P1 := by omega
      rcases Finset.exists_mem_ne this a with ⟨b, hb1, hab⟩
      exact ⟨b, hb1, hab⟩
    obtain ⟨c, hc2, hac⟩ : ∃ c ∈ P2, c ≠ a := by
      have : 1 < #P2 := by omega
      rcases Finset.exists_mem_ne this a with ⟨c, hc2, hac⟩
      exact ⟨c, hc2, hac⟩
    obtain ⟨v, hv1, huv⟩ : ∃ v ∈ Q1, v ≠ u := by
      have : 1 < #Q1 := by omega
      rcases Finset.exists_mem_ne this u with ⟨v, hv1, huv⟩
      exact ⟨v, hv1, huv⟩
    obtain ⟨w, hw2, huw⟩ : ∃ w ∈ Q2, w ≠ u := by
      have : 1 < #Q2 := by omega
      rcases Finset.exists_mem_ne this u with ⟨w, hw2, huw⟩
      exact ⟨w, hw2, huw⟩
    have hP1eq : P1 = {a, b} := by
      symm; apply Finset.eq_of_subset_of_card_le
      · intro x hx; simp at hx; rcases hx with rfl | rfl <;> assumption
      · rw [Finset.card_pair hab.symm, hP1.2]
    have hP2eq : P2 = {a, c} := by
      symm; apply Finset.eq_of_subset_of_card_le
      · intro x hx; simp at hx; rcases hx with rfl | rfl <;> assumption
      · rw [Finset.card_pair hac.symm, hP2.2]
    have hQ1eq : Q1 = {u, v} := by
      symm; apply Finset.eq_of_subset_of_card_le
      · intro x hx; simp at hx; rcases hx with rfl | rfl <;> assumption
      · rw [Finset.card_pair huv.symm, hQ1.2]
    have hQ2eq : Q2 = {u, w} := by
      symm; apply Finset.eq_of_subset_of_card_le
      · intro x hx; simp at hx; rcases hx with rfl | rfl <;> assumption
      · rw [Finset.card_pair huw.symm, hQ2.2]
    have hbc : b ≠ c := by
      intro hbc; subst hbc; exact hP12 (by rw [hP1eq, hP2eq])
    -- From P1 ∩ Q2 ≠ ∅: a ∉ Q2 (since a ∈ P2 and hd2) and b ≠ u (since u ∈ Q1 and hd1) => b = w
    have hbw : b = w := by
      rcases Finset.not_disjoint_iff.1 hcross1 with ⟨x, hx1, hx2⟩
      rw [hP1eq] at hx1; rw [hQ2eq] at hx2; simp at hx1 hx2
      rcases hx1 with rfl | rfl
      · exact absurd (by rw [hQ2eq]; simp [hx2]) (Finset.disjoint_left.1 hd2 ha2)
      · rcases hx2 with rfl | rfl
        · exact absurd hu1 (Finset.disjoint_left.1 hd1 hb1)
        · rfl
    have hcv : c = v := by
      rcases Finset.not_disjoint_iff.1 hcross2 with ⟨x, hx2, hx1⟩
      rw [hP2eq] at hx2; rw [hQ1eq] at hx1; simp at hx1 hx2
      rcases hx2 with rfl | rfl
      · exact absurd (by rw [hQ1eq]; simp [hx1]) (Finset.disjoint_left.1 hd1 ha1)
      · rcases hx1 with rfl | rfl
        · exact absurd hu2 (Finset.disjoint_left.1 hd2 hc2)
        · rfl
    rw [hP1eq, hQ1eq, Finset.sum_pair hab.symm, Finset.sum_pair huv.symm] at hs1
    rw [hP2eq, hQ2eq, Finset.sum_pair hac.symm, Finset.sum_pair huw.symm] at hs2
    rw [← hcv] at hs1; rw [← hbw] at hs2
    have h2 : 2 * c = 2 * b := by linear_combination hs1 - hs2
    exact hbc (mul_two_cancel hodd h2).symm
  exact ⟨hP12, hQ12, hnorev, hcross1, hcross2, hnoswap⟩

private lemma pair_eq_of_mem_of_card_two {α : Type*} [DecidableEq α] {P : Finset α} {a : α}
    (hP : #P = 2) (ha : a ∈ P) : ∃ b, b ≠ a ∧ P = {a, b} := by
  obtain ⟨b, hb, hba⟩ := Finset.exists_mem_ne (by omega : 1 < #P) a
  refine ⟨b, hba, ?_⟩
  symm
  apply Finset.eq_of_subset_of_card_le
  · intro x hx; simp at hx; rcases hx with rfl | rfl <;> assumption
  · rw [Finset.card_pair hba.symm, hP]

private lemma u_pair_claim1_left {N : ℕ} (hodd : N % 2 = 1) {A : Finset (ZMod N)}
    (hv : IsValidMod A) {d : ZMod N} (hd0 : d ≠ 0)
    (S : Finset (Finset (ZMod N) × Finset (ZMod N)))
    (hS : ∀ p ∈ S, p.1 ∈ A.powersetCard 2 ∧ p.2 ∈ A.powersetCard 2 ∧
      Disjoint p.1 p.2 ∧ (∑ x ∈ p.2, x) - (∑ x ∈ p.1, x) = d)
    (h4 : 4 ≤ #S) {p0 p1 : Finset (ZMod N) × Finset (ZMod N)}
    (hp0 : p0 ∈ S) (hp1 : p1 ∈ S) (hne01 : p1 ≠ p0) :
    p1.1 ≠ p0.2 := by
  classical
  intro hpeq
  have h0 := hS p0 hp0
  have h1 := hS p1 hp1
  have hci01 := pair_cross_inter hodd hv hd0 h0.1 h0.2.1 h1.1 h1.2.1 h0.2.2.1 h1.2.2.1
    h0.2.2.2 h1.2.2.2 hne01.symm
  have hP0card : #p0.1 = 2 := (Finset.mem_powersetCard.1 h0.1).2
  have hQ1card : #p1.2 = 2 := (Finset.mem_powersetCard.1 h1.2.1).2
  rcases Finset.not_disjoint_iff.1 hci01.2.2.2.1 with ⟨a, haP0, haQ1⟩
  obtain ⟨b, hba, hP0eq⟩ := pair_eq_of_mem_of_card_two hP0card haP0
  obtain ⟨z, hza, hQ1eq⟩ := pair_eq_of_mem_of_card_two hQ1card haQ1
  have hbQ1 : b ∉ p1.2 := by
    intro hbQ1
    have hQ1eqP0 : p1.2 = p0.1 := by
      rw [hP0eq]
      symm; apply Finset.eq_of_subset_of_card_le
      · intro x hx; simp at hx; rcases hx with rfl | rfl <;> assumption
      · rw [Finset.card_pair hba.symm, hQ1card]
    exact hci01.2.2.1 ⟨hQ1eqP0.symm, hpeq.symm⟩
  have hS2card : 2 ≤ #((S.erase p0).erase p1) := by
    have h1' : 3 ≤ #(S.erase p0) := by rw [Finset.card_erase_of_mem hp0]; omega
    have hp1' : p1 ∈ S.erase p0 := Finset.mem_erase.2 ⟨hne01, hp1⟩
    rw [Finset.card_erase_of_mem hp1']; omega
  obtain ⟨p2, hp2, p3, hp3, hne23⟩ := Finset.one_lt_card.1 (by omega : 1 < #((S.erase p0).erase p1))
  have mem_b : ∀ p ∈ (S.erase p0).erase p1, b ∈ p.2 := by
    intro p hp
    have hnep1 : p ≠ p1 := (Finset.mem_erase.1 hp).1
    have hnep0 : p ≠ p0 := (Finset.mem_erase.1 (Finset.mem_erase.1 hp).2).1
    have hpS : p ∈ S := (Finset.mem_erase.1 (Finset.mem_erase.1 hp).2).2
    have hgp := hS p hpS
    have hci0p := pair_cross_inter hodd hv hd0 h0.1 h0.2.1 hgp.1 hgp.2.1 h0.2.2.1 hgp.2.2.1
      h0.2.2.2 hgp.2.2.2 hnep0.symm
    have hci1p := pair_cross_inter hodd hv hd0 h1.1 h1.2.1 hgp.1 hgp.2.1 h1.2.2.1 hgp.2.2.1
      h1.2.2.2 hgp.2.2.2 hnep1.symm
    have hnd1p : ¬ Disjoint p1.1 p.1 := by
      rw [hpeq]; exact fun hd => hci0p.2.2.2.2.1 hd.symm
    have hdjQ : Disjoint p1.2 p.2 := hci1p.2.2.2.2.2.resolve_left hnd1p
    have ha_not : a ∉ p.2 := Finset.disjoint_left.1 hdjQ haQ1
    rcases Finset.not_disjoint_iff.1 hci0p.2.2.2.1 with ⟨x, hxP0, hxQ⟩
    rw [hP0eq] at hxP0; simp at hxP0
    rcases hxP0 with rfl | rfl
    · exact absurd hxQ ha_not
    · exact hxQ
  have hb2 : b ∈ p2.2 := mem_b p2 hp2
  have hb3 : b ∈ p3.2 := mem_b p3 hp3
  have hp2S : p2 ∈ S := (Finset.mem_erase.1 (Finset.mem_erase.1 hp2).2).2
  have hp3S : p3 ∈ S := (Finset.mem_erase.1 (Finset.mem_erase.1 hp3).2).2
  have hnep20 : p2 ≠ p0 := (Finset.mem_erase.1 (Finset.mem_erase.1 hp2).2).1
  have hnep30 : p3 ≠ p0 := (Finset.mem_erase.1 (Finset.mem_erase.1 hp3).2).1
  have hnep21 : p2 ≠ p1 := (Finset.mem_erase.1 hp2).1
  have hnep31 : p3 ≠ p1 := (Finset.mem_erase.1 hp3).1
  have h2 := hS p2 hp2S
  have h3 := hS p3 hp3S
  have hci23 := pair_cross_inter hodd hv hd0 h2.1 h2.2.1 h3.1 h3.2.1 h2.2.2.1 h3.2.2.1
    h2.2.2.2 h3.2.2.2 hne23
  have hdjP23 : Disjoint p2.1 p3.1 :=
    hci23.2.2.2.2.2.resolve_right (Finset.not_disjoint_iff.2 ⟨b, hb2, hb3⟩)
  have hci12 := pair_cross_inter hodd hv hd0 h1.1 h1.2.1 h2.1 h2.2.1 h1.2.2.1 h2.2.2.1
    h1.2.2.2 h2.2.2.2 hnep21.symm
  have hci13 := pair_cross_inter hodd hv hd0 h1.1 h1.2.1 h3.1 h3.2.1 h1.2.2.1 h3.2.2.1
    h1.2.2.2 h3.2.2.2 hnep31.symm
  have ha_in_one : a ∈ p2.1 ∨ a ∈ p3.1 := by
    rcases Finset.not_disjoint_iff.1 hci12.2.2.2.2.1 with ⟨x, hxP2, hxQ1⟩
    rcases Finset.not_disjoint_iff.1 hci13.2.2.2.2.1 with ⟨y, hyP3, hyQ1⟩
    rw [hQ1eq] at hxQ1 hyQ1; simp at hxQ1 hyQ1
    rcases hxQ1 with rfl | rfl
    · exact Or.inl hxP2
    · rcases hyQ1 with rfl | rfl
      · exact Or.inr hyP3
      · exact absurd hyP3 (Finset.disjoint_left.1 hdjP23 hxP2)
  rcases ha_in_one with ha2 | ha3
  · have hci02 := pair_cross_inter hodd hv hd0 h0.1 h0.2.1 h2.1 h2.2.1 h0.2.2.1 h2.2.2.1
      h0.2.2.2 h2.2.2.2 hnep20.symm
    have hdjQ02 : Disjoint p0.2 p2.2 :=
      hci02.2.2.2.2.2.resolve_left (Finset.not_disjoint_iff.2 ⟨a, haP0, ha2⟩)
    rw [← hpeq] at hdjQ02
    exact hci12.2.2.2.1 hdjQ02
  · have hci03 := pair_cross_inter hodd hv hd0 h0.1 h0.2.1 h3.1 h3.2.1 h0.2.2.1 h3.2.2.1
      h0.2.2.2 h3.2.2.2 hnep30.symm
    have hdjQ03 : Disjoint p0.2 p3.2 :=
      hci03.2.2.2.2.2.resolve_left (Finset.not_disjoint_iff.2 ⟨a, haP0, ha3⟩)
    rw [← hpeq] at hdjQ03
    exact hci13.2.2.2.1 hdjQ03

private lemma u_pair_claim1_right {N : ℕ} (hodd : N % 2 = 1) {A : Finset (ZMod N)}
    (hv : IsValidMod A) {d : ZMod N} (hd0 : d ≠ 0)
    (S : Finset (Finset (ZMod N) × Finset (ZMod N)))
    (hS : ∀ p ∈ S, p.1 ∈ A.powersetCard 2 ∧ p.2 ∈ A.powersetCard 2 ∧
      Disjoint p.1 p.2 ∧ (∑ x ∈ p.2, x) - (∑ x ∈ p.1, x) = d)
    (h4 : 4 ≤ #S) {p0 p1 : Finset (ZMod N) × Finset (ZMod N)}
    (hp0 : p0 ∈ S) (hp1 : p1 ∈ S) (hne01 : p1 ≠ p0) :
    p1.2 ≠ p0.1 := by
  classical
  let Sw := S.image Prod.swap
  have hSw : ∀ p ∈ Sw, p.1 ∈ A.powersetCard 2 ∧ p.2 ∈ A.powersetCard 2 ∧
      Disjoint p.1 p.2 ∧ (∑ x ∈ p.2, x) - (∑ x ∈ p.1, x) = -d := by
    intro p hp
    rcases Finset.mem_image.1 hp with ⟨⟨P, Q⟩, hq, rfl⟩
    have h := hS (P, Q) hq
    exact ⟨h.2.1, h.1, h.2.2.1.symm, by dsimp [Prod.swap]; linear_combination -h.2.2.2⟩
  have hSw4 : 4 ≤ #Sw := by
    rw [Finset.card_image_of_injective S Prod.swap_injective]; exact h4
  have hne : Prod.swap p1 ≠ Prod.swap p0 := fun h => hne01 (Prod.swap_injective h)
  exact u_pair_claim1_left hodd hv (neg_ne_zero.2 hd0) Sw hSw hSw4
    (Finset.mem_image_of_mem _ hp0) (Finset.mem_image_of_mem _ hp1) hne

private lemma u_pair_claim2 {N : ℕ} (hodd : N % 2 = 1) {A : Finset (ZMod N)}
    (hv : IsValidMod A) {d : ZMod N} (hd0 : d ≠ 0)
    (S : Finset (Finset (ZMod N) × Finset (ZMod N)))
    (hS : ∀ p ∈ S, p.1 ∈ A.powersetCard 2 ∧ p.2 ∈ A.powersetCard 2 ∧
      Disjoint p.1 p.2 ∧ (∑ x ∈ p.2, x) - (∑ x ∈ p.1, x) = d)
    (h4 : 4 ≤ #S) {p0 p1 : Finset (ZMod N) × Finset (ZMod N)}
    (hp0 : p0 ∈ S) (hp1 : p1 ∈ S) (hne01 : p1 ≠ p0) :
    ¬ (Disjoint p1.1 p0.1 ∧ Disjoint p1.2 p0.2) := by
  classical
  rintro ⟨hdjP, hdjQ⟩
  have h0 := hS p0 hp0
  have h1 := hS p1 hp1
  have hci01 := pair_cross_inter hodd hv hd0 h0.1 h0.2.1 h1.1 h1.2.1 h0.2.2.1 h1.2.2.1
    h0.2.2.2 h1.2.2.2 hne01.symm
  have hP0c : #p0.1 = 2 := (Finset.mem_powersetCard.1 h0.1).2
  have hQ0c : #p0.2 = 2 := (Finset.mem_powersetCard.1 h0.2.1).2
  have hP1c : #p1.1 = 2 := (Finset.mem_powersetCard.1 h1.1).2
  have hQ1c : #p1.2 = 2 := (Finset.mem_powersetCard.1 h1.2.1).2
  rcases Finset.not_disjoint_iff.1 hci01.2.2.2.2.1 with ⟨c, hcP1, hcQ0⟩
  rcases Finset.not_disjoint_iff.1 hci01.2.2.2.1 with ⟨a, haP0, haQ1⟩
  obtain ⟨e, hec, hQ0eq⟩ := pair_eq_of_mem_of_card_two hQ0c hcQ0
  obtain ⟨b, hba, hP0eq⟩ := pair_eq_of_mem_of_card_two hP0c haP0
  obtain ⟨w, hwc, hP1eq⟩ := pair_eq_of_mem_of_card_two hP1c hcP1
  obtain ⟨z, hza, hQ1eq⟩ := pair_eq_of_mem_of_card_two hQ1c haQ1
  have he_not_P1 : e ∉ p1.1 := by
    intro he
    have hEq : p1.1 = p0.2 := by
      rw [hQ0eq]; symm; apply Finset.eq_of_subset_of_card_le
      · intro x hx; simp at hx; rcases hx with rfl | rfl <;> assumption
      · rw [Finset.card_pair hec.symm, hP1c]
    exact u_pair_claim1_left hodd hv hd0 S hS h4 hp0 hp1 hne01 hEq
  have hb_not_Q1 : b ∉ p1.2 := by
    intro hb
    have hEq : p1.2 = p0.1 := by
      rw [hP0eq]; symm; apply Finset.eq_of_subset_of_card_le
      · intro x hx; simp at hx; rcases hx with rfl | rfl <;> assumption
      · rw [Finset.card_pair hba.symm, hQ1c]
    exact u_pair_claim1_right hodd hv hd0 S hS h4 hp0 hp1 hne01 hEq
  have hwb : w ≠ b := by
    intro h; subst h
    have hwP1 : w ∈ p1.1 := by rw [hP1eq]; simp
    have hwP0 : w ∈ p0.1 := by rw [hP0eq]; simp
    exact Finset.disjoint_left.1 hdjP hwP1 hwP0
  have hze : z ≠ e := by
    intro h; subst h
    have hzQ1 : z ∈ p1.2 := by rw [hQ1eq]; simp
    have hzQ0 : z ∈ p0.2 := by rw [hQ0eq]; simp
    exact Finset.disjoint_left.1 hdjQ hzQ1 hzQ0
  have he_not_bw : e ≠ b ∧ e ≠ w := by
    constructor
    · intro h; subst h
      have : e ∈ p0.1 := by rw [hP0eq]; simp
      exact Finset.disjoint_left.1 h0.2.2.1 this (by rw [hQ0eq]; simp)
    · intro h; subst h; exact he_not_P1 (by rw [hP1eq]; simp)
  have hz_not_bw : z ≠ b ∧ z ≠ w := by
    constructor
    · intro h; subst h; exact hb_not_Q1 (by rw [hQ1eq]; simp)
    · intro h; subst h
      have hzP1 : z ∈ p1.1 := by rw [hP1eq]; simp
      exact Finset.disjoint_left.1 h1.2.2.1 hzP1 (by rw [hQ1eq]; simp)
  have hdj_ez_bw : Disjoint ({e, z} : Finset (ZMod N)) ({b, w} : Finset (ZMod N)) := by
    rw [Finset.disjoint_left]
    intro x hx hy
    simp at hx hy
    rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
    · exact he_not_bw.1 rfl
    · exact he_not_bw.2 rfl
    · exact hz_not_bw.1 rfl
    · exact hz_not_bw.2 rfl
  have hS2card : 2 ≤ #((S.erase p0).erase p1) := by
    have h1' : 3 ≤ #(S.erase p0) := by rw [Finset.card_erase_of_mem hp0]; omega
    have hp1' : p1 ∈ S.erase p0 := Finset.mem_erase.2 ⟨hne01, hp1⟩
    rw [Finset.card_erase_of_mem hp1']; omega
  obtain ⟨p2, hp2, p3, hp3, hne23⟩ := Finset.one_lt_card.1 (by omega : 1 < #((S.erase p0).erase p1))
  have either_eq : ∀ p ∈ (S.erase p0).erase p1, p.2 = {b, w} ∨ p.1 = {e, z} := by
    intro p hp
    have hnep1 : p ≠ p1 := (Finset.mem_erase.1 hp).1
    have hnep0 : p ≠ p0 := (Finset.mem_erase.1 (Finset.mem_erase.1 hp).2).1
    have hpS : p ∈ S := (Finset.mem_erase.1 (Finset.mem_erase.1 hp).2).2
    have hgp := hS p hpS
    have hPc : #p.1 = 2 := (Finset.mem_powersetCard.1 hgp.1).2
    have hQc : #p.2 = 2 := (Finset.mem_powersetCard.1 hgp.2.1).2
    have hci0p := pair_cross_inter hodd hv hd0 h0.1 h0.2.1 hgp.1 hgp.2.1 h0.2.2.1 hgp.2.2.1
      h0.2.2.2 hgp.2.2.2 hnep0.symm
    have hci1p := pair_cross_inter hodd hv hd0 h1.1 h1.2.1 hgp.1 hgp.2.1 h1.2.2.1 hgp.2.2.1
      h1.2.2.2 hgp.2.2.2 hnep1.symm
    by_cases hcP : c ∈ p.1
    · left
      have hdjQ1p : Disjoint p1.2 p.2 :=
        hci1p.2.2.2.2.2.resolve_left (Finset.not_disjoint_iff.2 ⟨c, hcP1, hcP⟩)
      have ha_not : a ∉ p.2 := Finset.disjoint_left.1 hdjQ1p haQ1
      have hc_not : c ∉ p.2 := Finset.disjoint_left.1 hgp.2.2.1 hcP
      have hbQ : b ∈ p.2 := by
        rcases Finset.not_disjoint_iff.1 hci0p.2.2.2.1 with ⟨x, hxP0, hxQ⟩
        rw [hP0eq] at hxP0; simp at hxP0
        rcases hxP0 with rfl | rfl
        · exact absurd hxQ ha_not
        · exact hxQ
      have hwQ : w ∈ p.2 := by
        rcases Finset.not_disjoint_iff.1 hci1p.2.2.2.1 with ⟨x, hxP1, hxQ⟩
        rw [hP1eq] at hxP1; simp at hxP1
        rcases hxP1 with rfl | rfl
        · exact absurd hxQ hc_not
        · exact hxQ
      symm; apply Finset.eq_of_subset_of_card_le
      · intro x hx; simp at hx; rcases hx with rfl | rfl <;> assumption
      · rw [Finset.card_pair hwb.symm, hQc]
    · by_cases haP : a ∈ p.1
      · left
        have hdjQ0p : Disjoint p0.2 p.2 :=
          hci0p.2.2.2.2.2.resolve_left (Finset.not_disjoint_iff.2 ⟨a, haP0, haP⟩)
        have hc_not : c ∉ p.2 := Finset.disjoint_left.1 hdjQ0p hcQ0
        have ha_not : a ∉ p.2 := Finset.disjoint_left.1 hgp.2.2.1 haP
        have hbQ : b ∈ p.2 := by
          rcases Finset.not_disjoint_iff.1 hci0p.2.2.2.1 with ⟨x, hxP0, hxQ⟩
          rw [hP0eq] at hxP0; simp at hxP0
          rcases hxP0 with rfl | rfl
          · exact absurd hxQ ha_not
          · exact hxQ
        have hwQ : w ∈ p.2 := by
          rcases Finset.not_disjoint_iff.1 hci1p.2.2.2.1 with ⟨x, hxP1, hxQ⟩
          rw [hP1eq] at hxP1; simp at hxP1
          rcases hxP1 with rfl | rfl
          · exact absurd hxQ hc_not
          · exact hxQ
        symm; apply Finset.eq_of_subset_of_card_le
        · intro x hx; simp at hx; rcases hx with rfl | rfl <;> assumption
        · rw [Finset.card_pair hwb.symm, hQc]
      · right
        have heP : e ∈ p.1 := by
          rcases Finset.not_disjoint_iff.1 hci0p.2.2.2.2.1 with ⟨x, hxP, hxQ0⟩
          rw [hQ0eq] at hxQ0; simp at hxQ0
          rcases hxQ0 with rfl | rfl
          · exact absurd hxP hcP
          · exact hxP
        have hzP : z ∈ p.1 := by
          rcases Finset.not_disjoint_iff.1 hci1p.2.2.2.2.1 with ⟨x, hxP, hxQ1⟩
          rw [hQ1eq] at hxQ1; simp at hxQ1
          rcases hxQ1 with rfl | rfl
          · exact absurd hxP haP
          · exact hxP
        symm; apply Finset.eq_of_subset_of_card_le
        · intro x hx; simp at hx; rcases hx with rfl | rfl <;> assumption
        · rw [Finset.card_pair hze.symm, hPc]
  have hp2S : p2 ∈ S := (Finset.mem_erase.1 (Finset.mem_erase.1 hp2).2).2
  have hp3S : p3 ∈ S := (Finset.mem_erase.1 (Finset.mem_erase.1 hp3).2).2
  have h2 := hS p2 hp2S
  have h3 := hS p3 hp3S
  have hci23 := pair_cross_inter hodd hv hd0 h2.1 h2.2.1 h3.1 h3.2.1 h2.2.2.1 h3.2.2.1
    h2.2.2.2 h3.2.2.2 hne23
  rcases either_eq p2 hp2 with h2Q | h2P <;> rcases either_eq p3 hp3 with h3Q | h3P
  · exact hci23.2.1 (by rw [h2Q, h3Q])
  · exact hci23.2.2.2.2.1 (by rw [h3P, h2Q]; exact hdj_ez_bw)
  · exact hci23.2.2.2.1 (by rw [h2P, h3Q]; exact hdj_ez_bw)
  · exact hci23.1 (by rw [h2P, h3P])

private lemma u_pair_no_two_A_one_B {N : ℕ} (hodd : N % 2 = 1) {A : Finset (ZMod N)}
    (hv : IsValidMod A) {d : ZMod N} (hd0 : d ≠ 0)
    (S : Finset (Finset (ZMod N) × Finset (ZMod N)))
    (hS : ∀ p ∈ S, p.1 ∈ A.powersetCard 2 ∧ p.2 ∈ A.powersetCard 2 ∧
      Disjoint p.1 p.2 ∧ (∑ x ∈ p.2, x) - (∑ x ∈ p.1, x) = d)
    {p0 p1 p2 p3 : Finset (ZMod N) × Finset (ZMod N)}
    (hp0 : p0 ∈ S) (hp1 : p1 ∈ S) (hp2 : p2 ∈ S) (hp3 : p3 ∈ S)
    (h01 : p1 ≠ p0) (h02 : p2 ≠ p0) (h03 : p3 ≠ p0)
    (h12 : p1 ≠ p2) (h13 : p1 ≠ p3) (h23 : p2 ≠ p3)
    (h1A : ¬ Disjoint p1.1 p0.1 ∧ Disjoint p1.2 p0.2)
    (h2A : ¬ Disjoint p2.1 p0.1 ∧ Disjoint p2.2 p0.2)
    (h3B : Disjoint p3.1 p0.1 ∧ ¬ Disjoint p3.2 p0.2) : False := by
  classical
  have h0 := hS p0 hp0
  have h1 := hS p1 hp1
  have h2 := hS p2 hp2
  have h3 := hS p3 hp3
  have hci01 := pair_cross_inter hodd hv hd0 h0.1 h0.2.1 h1.1 h1.2.1 h0.2.2.1 h1.2.2.1 h0.2.2.2 h1.2.2.2 h01.symm
  have hci02 := pair_cross_inter hodd hv hd0 h0.1 h0.2.1 h2.1 h2.2.1 h0.2.2.1 h2.2.2.1 h0.2.2.2 h2.2.2.2 h02.symm
  have hci03 := pair_cross_inter hodd hv hd0 h0.1 h0.2.1 h3.1 h3.2.1 h0.2.2.1 h3.2.2.1 h0.2.2.2 h3.2.2.2 h03.symm
  have hci12 := pair_cross_inter hodd hv hd0 h1.1 h1.2.1 h2.1 h2.2.1 h1.2.2.1 h2.2.2.1 h1.2.2.2 h2.2.2.2 h12
  have hci13 := pair_cross_inter hodd hv hd0 h1.1 h1.2.1 h3.1 h3.2.1 h1.2.2.1 h3.2.2.1 h1.2.2.2 h3.2.2.2 h13
  have hci23 := pair_cross_inter hodd hv hd0 h2.1 h2.2.1 h3.1 h3.2.1 h2.2.2.1 h3.2.2.1 h2.2.2.2 h3.2.2.2 h23
  have hP0c : #p0.1 = 2 := (Finset.mem_powersetCard.1 h0.1).2
  have hQ0c : #p0.2 = 2 := (Finset.mem_powersetCard.1 h0.2.1).2
  have hP1c : #p1.1 = 2 := (Finset.mem_powersetCard.1 h1.1).2
  have hQ1c : #p1.2 = 2 := (Finset.mem_powersetCard.1 h1.2.1).2
  have hP2c : #p2.1 = 2 := (Finset.mem_powersetCard.1 h2.1).2
  have hQ2c : #p2.2 = 2 := (Finset.mem_powersetCard.1 h2.2.1).2
  have hP3c : #p3.1 = 2 := (Finset.mem_powersetCard.1 h3.1).2
  have hQ3c : #p3.2 = 2 := (Finset.mem_powersetCard.1 h3.2.1).2
  rcases Finset.not_disjoint_iff.1 h1A.1 with ⟨a, haP1, haP0⟩
  obtain ⟨b, hba, hP0eq⟩ := pair_eq_of_mem_of_card_two hP0c haP0
  have hbP0 : b ∈ p0.1 := by rw [hP0eq]; simp
  have ha_not_Q1 : a ∉ p1.2 := Finset.disjoint_left.1 h1.2.2.1 haP1
  have hbQ1 : b ∈ p1.2 := by
    rcases Finset.not_disjoint_iff.1 hci01.2.2.2.1 with ⟨x, hxP0, hxQ1⟩
    rw [hP0eq] at hxP0; simp at hxP0
    rcases hxP0 with rfl | rfl
    · exact absurd hxQ1 ha_not_Q1
    · exact hxQ1
  -- p2 cannot also contain a in p2.1 (else b ∈ p2.2 and no_swap(p1,p2) fails)
  have ha_not_P2 : a ∉ p2.1 := by
    intro haP2
    have ha_not_Q2 : a ∉ p2.2 := Finset.disjoint_left.1 h2.2.2.1 haP2
    have hbQ2 : b ∈ p2.2 := by
      rcases Finset.not_disjoint_iff.1 hci02.2.2.2.1 with ⟨x, hxP0, hxQ2⟩
      rw [hP0eq] at hxP0; simp at hxP0
      rcases hxP0 with rfl | rfl
      · exact absurd hxQ2 ha_not_Q2
      · exact hxQ2
    rcases hci12.2.2.2.2.2 with hdjP | hdjQ
    · exact Finset.disjoint_left.1 hdjP haP1 haP2
    · exact Finset.disjoint_left.1 hdjQ hbQ1 hbQ2
  have hbP2 : b ∈ p2.1 := by
    rcases Finset.not_disjoint_iff.1 h2A.1 with ⟨x, hxP2, hxP0⟩
    rw [hP0eq] at hxP0; simp at hxP0
    rcases hxP0 with rfl | rfl
    · exact absurd hxP2 ha_not_P2
    · exact hxP2
  have hb_not_Q2 : b ∉ p2.2 := Finset.disjoint_left.1 h2.2.2.1 hbP2
  have haQ2 : a ∈ p2.2 := by
    rcases Finset.not_disjoint_iff.1 hci02.2.2.2.1 with ⟨x, hxP0, hxQ2⟩
    rw [hP0eq] at hxP0; simp at hxP0
    rcases hxP0 with rfl | rfl
    · exact hxQ2
    · exact absurd hxQ2 hb_not_Q2
  rcases Finset.not_disjoint_iff.1 hci01.2.2.2.2.1 with ⟨c, hcP1, hcQ0⟩
  obtain ⟨e, hec, hQ0eq⟩ := pair_eq_of_mem_of_card_two hQ0c hcQ0
  have heQ0 : e ∈ p0.2 := by rw [hQ0eq]; simp
  obtain ⟨w1, hw1b, hQ1eq⟩ := pair_eq_of_mem_of_card_two hQ1c hbQ1
  obtain ⟨w2, hw2a, hQ2eq⟩ := pair_eq_of_mem_of_card_two hQ2c haQ2
  have hw1Q1 : w1 ∈ p1.2 := by rw [hQ1eq]; simp
  have hw2Q2 : w2 ∈ p2.2 := by rw [hQ2eq]; simp
  have ha_not_P3 : a ∉ p3.1 := Finset.disjoint_right.1 h3B.1 haP0
  have hb_not_P3 : b ∉ p3.1 := Finset.disjoint_right.1 h3B.1 hbP0
  have hw1P3 : w1 ∈ p3.1 := by
    rcases Finset.not_disjoint_iff.1 hci13.2.2.2.2.1 with ⟨x, hxP3, hxQ1⟩
    rw [hQ1eq] at hxQ1; simp at hxQ1
    rcases hxQ1 with rfl | rfl
    · exact absurd hxP3 hb_not_P3
    · exact hxP3
  have hw2P3 : w2 ∈ p3.1 := by
    rcases Finset.not_disjoint_iff.1 hci23.2.2.2.2.1 with ⟨x, hxP3, hxQ2⟩
    rw [hQ2eq] at hxQ2; simp at hxQ2
    rcases hxQ2 with rfl | rfl
    · exact absurd hxP3 ha_not_P3
    · exact hxP3
  rcases Finset.not_disjoint_iff.1 hci03.2.2.2.2.1 with ⟨x0, hx0P3, hx0Q0⟩
  have hw1_ne_x0 : w1 ≠ x0 := fun h => by subst h; exact Finset.disjoint_left.1 h1A.2 hw1Q1 hx0Q0
  have hw2_ne_x0 : w2 ≠ x0 := fun h => by subst h; exact Finset.disjoint_left.1 h2A.2 hw2Q2 hx0Q0
  have hw_eq : w1 = w2 := by
    obtain ⟨y, hyx0, hP3eq'⟩ := pair_eq_of_mem_of_card_two hP3c hx0P3
    have h1y : w1 = y := by
      have : w1 ∈ ({x0, y} : Finset (ZMod N)) := by rw [← hP3eq']; exact hw1P3
      simp at this; exact this.resolve_left hw1_ne_x0
    have h2y : w2 = y := by
      have : w2 ∈ ({x0, y} : Finset (ZMod N)) := by rw [← hP3eq']; exact hw2P3
      simp at this; exact this.resolve_left hw2_ne_x0
    rw [h1y, h2y]
  subst hw_eq
  -- Now w1 ∈ Q1 ∩ Q2 ⇒ Disjoint P1 P2!
  have hdjP12 : Disjoint p1.1 p2.1 :=
    hci12.2.2.2.2.2.resolve_right (Finset.not_disjoint_iff.2 ⟨w1, hw1Q1, hw2Q2⟩)
  have hac : a ≠ c := fun h => by subst h; exact Finset.disjoint_left.1 h0.2.2.1 haP0 hcQ0
  have hae : a ≠ e := fun h => by subst h; exact Finset.disjoint_left.1 h0.2.2.1 haP0 heQ0
  have hbc : b ≠ c := fun h => by subst h; exact Finset.disjoint_left.1 h0.2.2.1 hbP0 hcQ0
  have hbe : b ≠ e := fun h => by subst h; exact Finset.disjoint_left.1 h0.2.2.1 hbP0 heQ0
  have hcw1 : c ≠ w1 := fun h => by subst h; exact Finset.disjoint_left.1 h1A.2 hw1Q1 hcQ0
  have hew1 : e ≠ w1 := fun h => by subst h; exact Finset.disjoint_left.1 h1A.2 hw1Q1 heQ0
  have hP1eq : p1.1 = {a, c} := by
    symm; apply Finset.eq_of_subset_of_card_le
    · intro x hx; simp at hx; rcases hx with rfl | rfl <;> assumption
    · rw [Finset.card_pair hac, hP1c]
  have hc_not_P2 : c ∉ p2.1 := Finset.disjoint_left.1 hdjP12 hcP1
  have heP2 : e ∈ p2.1 := by
    rcases Finset.not_disjoint_iff.1 hci02.2.2.2.2.1 with ⟨x, hxP2, hxQ0⟩
    rw [hQ0eq] at hxQ0; simp at hxQ0
    rcases hxQ0 with rfl | rfl
    · exact absurd hxP2 hc_not_P2
    · exact hxP2
  have hP2eq : p2.1 = {b, e} := by
    symm; apply Finset.eq_of_subset_of_card_le
    · intro x hx; simp at hx; rcases hx with rfl | rfl <;> assumption
    · rw [Finset.card_pair hbe, hP2c]
  have haA : a ∈ A := (Finset.mem_powersetCard.1 h0.1).1 haP0
  have hbA : b ∈ A := (Finset.mem_powersetCard.1 h0.1).1 hbP0
  have hcA : c ∈ A := (Finset.mem_powersetCard.1 h0.2.1).1 hcQ0
  have heA : e ∈ A := (Finset.mem_powersetCard.1 h0.2.1).1 heQ0
  have hwA : w1 ∈ A := (Finset.mem_powersetCard.1 h1.2.1).1 hw1Q1
  have hs0 : (c + e) - (a + b) = d := by
    have := h0.2.2.2; rw [hP0eq, hQ0eq, Finset.sum_pair hba.symm, Finset.sum_pair hec.symm] at this; exact this
  have hs1 : (b + w1) - (a + c) = d := by
    have := h1.2.2.2; rw [hP1eq, hQ1eq, Finset.sum_pair hac, Finset.sum_pair hw1b.symm] at this; exact this
  have hs2 : (a + w1) - (b + e) = d := by
    have := h2.2.2.2; rw [hP2eq, hQ2eq, Finset.sum_pair hbe, Finset.sum_pair hw2a.symm] at this; exact this
  -- Split x0 ∈ {c, e}
  rw [hQ0eq] at hx0Q0; simp at hx0Q0
  rcases hx0Q0 with hx0c | hx0e
  · -- x0 = c: P3 = {c, w1}, Q3 = {a, e}
    have hcP3 : c ∈ p3.1 := hx0c ▸ hx0P3
    have hP3eq : p3.1 = {c, w1} := by
      symm; apply Finset.eq_of_subset_of_card_le
      · intro x hx; simp at hx; rcases hx with rfl | rfl <;> assumption
      · rw [Finset.card_pair hcw1, hP3c]
    have hc_not_Q3 : c ∉ p3.2 := Finset.disjoint_left.1 h3.2.2.1 hcP3
    have heQ3 : e ∈ p3.2 := by
      rcases Finset.not_disjoint_iff.1 h3B.2 with ⟨x, hxQ3, hxQ0⟩
      rw [hQ0eq] at hxQ0; simp at hxQ0
      rcases hxQ0 with rfl | rfl
      · exact absurd hxQ3 hc_not_Q3
      · exact hxQ3
    have haQ3 : a ∈ p3.2 := by
      rcases Finset.not_disjoint_iff.1 hci13.2.2.2.1 with ⟨x, hxP1, hxQ3⟩
      rw [hP1eq] at hxP1; simp at hxP1
      rcases hxP1 with rfl | rfl
      · exact hxQ3
      · exact absurd hxQ3 hc_not_Q3
    have hQ3eq : p3.2 = {a, e} := by
      symm; apply Finset.eq_of_subset_of_card_le
      · intro x hx; simp at hx; rcases hx with rfl | rfl <;> assumption
      · rw [Finset.card_pair hae, hQ3c]
    have hs3 : (a + e) - (c + w1) = d := by
      have := h3.2.2.2; rw [hP3eq, hQ3eq, Finset.sum_pair hcw1, Finset.sum_pair hae] at this; exact this
    exact no_four_eq_four_distinct hv haA hbA hcA heA hwA
      hbc hbe hw1b.symm hec.symm hcw1 hew1 (by linear_combination -hs0 - hs1 + hs2 + hs3)
  · -- x0 = e: P3 = {e, w1}, Q3 = {b, c}
    have heP3 : e ∈ p3.1 := hx0e ▸ hx0P3
    have hP3eq : p3.1 = {e, w1} := by
      symm; apply Finset.eq_of_subset_of_card_le
      · intro x hx; simp at hx; rcases hx with rfl | rfl <;> assumption
      · rw [Finset.card_pair hew1, hP3c]
    have he_not_Q3 : e ∉ p3.2 := Finset.disjoint_left.1 h3.2.2.1 heP3
    have hcQ3 : c ∈ p3.2 := by
      rcases Finset.not_disjoint_iff.1 h3B.2 with ⟨x, hxQ3, hxQ0⟩
      rw [hQ0eq] at hxQ0; simp at hxQ0
      rcases hxQ0 with rfl | rfl
      · exact hxQ3
      · exact absurd hxQ3 he_not_Q3
    have hbQ3 : b ∈ p3.2 := by
      rcases Finset.not_disjoint_iff.1 hci23.2.2.2.1 with ⟨x, hxP2, hxQ3⟩
      rw [hP2eq] at hxP2; simp at hxP2
      rcases hxP2 with rfl | rfl
      · exact hxQ3
      · exact absurd hxQ3 he_not_Q3
    have hQ3eq : p3.2 = {b, c} := by
      symm; apply Finset.eq_of_subset_of_card_le
      · intro x hx; simp at hx; rcases hx with rfl | rfl <;> assumption
      · rw [Finset.card_pair hbc, hQ3c]
    have hs3 : (b + c) - (e + w1) = d := by
      have := h3.2.2.2; rw [hP3eq, hQ3eq, Finset.sum_pair hew1, Finset.sum_pair hbc] at this; exact this
    exact no_four_eq_four_distinct hv hbA haA hcA heA hwA
      hac hae hw2a.symm hec.symm hcw1 hew1 (by linear_combination -hs0 + hs1 - hs2 + hs3)

/-- Unconditional `U`-pair bound: at most 3 disjoint 2-subset pairs can have the same nonzero difference `d`. -/
private lemma u_pair_le_three {N : ℕ} (hodd : N % 2 = 1) {A : Finset (ZMod N)}
    (hv : IsValidMod A) {d : ZMod N} (hd0 : d ≠ 0)
    (S : Finset (Finset (ZMod N) × Finset (ZMod N)))
    (hS : ∀ p ∈ S, p.1 ∈ A.powersetCard 2 ∧ p.2 ∈ A.powersetCard 2 ∧
      Disjoint p.1 p.2 ∧ (∑ x ∈ p.2, x) - (∑ x ∈ p.1, x) = d) :
    #S ≤ 3 := by
  classical
  by_contra hlt
  have h4 : 4 ≤ #S := by omega
  obtain ⟨p0, hp0⟩ := Finset.card_pos.1 (by omega : 0 < #S)
  have h0 := hS p0 hp0
  let S' := S.erase p0
  have hS'card : 3 ≤ #S' := by rw [Finset.card_erase_of_mem hp0]; omega
  let SA := S'.filter (fun p => ¬ Disjoint p.1 p0.1)
  let SB := S'.filter (fun p => Disjoint p.1 p0.1)
  have hAB : #SA + #SB = #S' := by
    have h := Finset.card_filter_add_card_filter_not (s := S') (fun p => ¬ Disjoint p.1 p0.1)
    have e : (S'.filter fun p => ¬ ¬ Disjoint p.1 p0.1) = SB :=
      Finset.filter_congr (fun _ _ => not_not)
    rw [e] at h; exact h
  have hSA_prop : ∀ p ∈ SA, ¬ Disjoint p.1 p0.1 ∧ Disjoint p.2 p0.2 := by
    intro p hp
    have hpS' := (Finset.mem_filter.1 hp).1
    have hnd := (Finset.mem_filter.1 hp).2
    have hne : p ≠ p0 := (Finset.mem_erase.1 hpS').1
    have hpS : p ∈ S := (Finset.mem_erase.1 hpS').2
    have hgp := hS p hpS
    have hci := pair_cross_inter hodd hv hd0 h0.1 h0.2.1 hgp.1 hgp.2.1 h0.2.2.1 hgp.2.2.1
      h0.2.2.2 hgp.2.2.2 hne.symm
    exact ⟨hnd, (hci.2.2.2.2.2.resolve_left (fun h => hnd h.symm)).symm⟩
  have hSB_prop : ∀ p ∈ SB, Disjoint p.1 p0.1 ∧ ¬ Disjoint p.2 p0.2 := by
    intro p hp
    have hpS' := (Finset.mem_filter.1 hp).1
    have hdj := (Finset.mem_filter.1 hp).2
    have hne : p ≠ p0 := (Finset.mem_erase.1 hpS').1
    have hpS : p ∈ S := (Finset.mem_erase.1 hpS').2
    exact ⟨hdj, fun hdjQ => u_pair_claim2 hodd hv hd0 S hS h4 hp0 hpS hne ⟨hdj, hdjQ⟩⟩
  -- #SA ≤ 2: inject each p ∈ SA into p0.1 (no two share an element of p0.1)
  have hSA_le2 : #SA ≤ 2 := by
    have hP0c : #p0.1 = 2 := (Finset.mem_powersetCard.1 h0.1).2
    have hneP0 : p0.1.Nonempty := Finset.card_pos.1 (by omega)
    obtain ⟨a, haP0⟩ := hneP0
    obtain ⟨b, hba, hP0eq⟩ := pair_eq_of_mem_of_card_two hP0c haP0
    let SAa := SA.filter (fun p => a ∈ p.1)
    let SAb := SA.filter (fun p => a ∉ p.1)
    have hsplit : #SAa + #SAb = #SA := Finset.card_filter_add_card_filter_not _
    have hSAa_le1 : #SAa ≤ 1 := by
      by_contra h
      obtain ⟨p1, hp1, p2, hp2, hne12⟩ := Finset.one_lt_card.1 (by omega : 1 < #SAa)
      have ha1 : a ∈ p1.1 := (Finset.mem_filter.1 hp1).2
      have ha2 : a ∈ p2.1 := (Finset.mem_filter.1 hp2).2
      have hp1S' := (Finset.mem_filter.1 (Finset.mem_filter.1 hp1).1).1
      have hp2S' := (Finset.mem_filter.1 (Finset.mem_filter.1 hp2).1).1
      have h1 := hS p1 (Finset.mem_erase.1 hp1S').2
      have h2 := hS p2 (Finset.mem_erase.1 hp2S').2
      have hci01 := pair_cross_inter hodd hv hd0 h0.1 h0.2.1 h1.1 h1.2.1 h0.2.2.1 h1.2.2.1
        h0.2.2.2 h1.2.2.2 (Finset.mem_erase.1 hp1S').1.symm
      have hci02 := pair_cross_inter hodd hv hd0 h0.1 h0.2.1 h2.1 h2.2.1 h0.2.2.1 h2.2.2.1
        h0.2.2.2 h2.2.2.2 (Finset.mem_erase.1 hp2S').1.symm
      have hci12 := pair_cross_inter hodd hv hd0 h1.1 h1.2.1 h2.1 h2.2.1 h1.2.2.1 h2.2.2.1
        h1.2.2.2 h2.2.2.2 hne12
      have hb1 : b ∈ p1.2 := by
        rcases Finset.not_disjoint_iff.1 hci01.2.2.2.1 with ⟨x, hx0, hx1⟩
        rw [hP0eq] at hx0; simp at hx0
        rcases hx0 with rfl | rfl
        · exact absurd hx1 (Finset.disjoint_left.1 h1.2.2.1 ha1)
        · exact hx1
      have hb2 : b ∈ p2.2 := by
        rcases Finset.not_disjoint_iff.1 hci02.2.2.2.1 with ⟨x, hx0, hx2⟩
        rw [hP0eq] at hx0; simp at hx0
        rcases hx0 with rfl | rfl
        · exact absurd hx2 (Finset.disjoint_left.1 h2.2.2.1 ha2)
        · exact hx2
      rcases hci12.2.2.2.2.2 with hdjP | hdjQ
      · exact Finset.disjoint_left.1 hdjP ha1 ha2
      · exact Finset.disjoint_left.1 hdjQ hb1 hb2
    have hSAb_le1 : #SAb ≤ 1 := by
      by_contra h
      obtain ⟨p1, hp1, p2, hp2, hne12⟩ := Finset.one_lt_card.1 (by omega : 1 < #SAb)
      have ha1 : a ∉ p1.1 := (Finset.mem_filter.1 hp1).2
      have ha2 : a ∉ p2.1 := (Finset.mem_filter.1 hp2).2
      have hp1SA := (Finset.mem_filter.1 hp1).1
      have hp2SA := (Finset.mem_filter.1 hp2).1
      have hb1P : b ∈ p1.1 := by
        rcases Finset.not_disjoint_iff.1 (hSA_prop p1 hp1SA).1 with ⟨x, hx1, hx0⟩
        rw [hP0eq] at hx0; simp at hx0
        rcases hx0 with rfl | rfl
        · exact absurd hx1 ha1
        · exact hx1
      have hb2P : b ∈ p2.1 := by
        rcases Finset.not_disjoint_iff.1 (hSA_prop p2 hp2SA).1 with ⟨x, hx2, hx0⟩
        rw [hP0eq] at hx0; simp at hx0
        rcases hx0 with rfl | rfl
        · exact absurd hx2 ha2
        · exact hx2
      have hp1S' := (Finset.mem_filter.1 hp1SA).1
      have hp2S' := (Finset.mem_filter.1 hp2SA).1
      have h1 := hS p1 (Finset.mem_erase.1 hp1S').2
      have h2 := hS p2 (Finset.mem_erase.1 hp2S').2
      have hci01 := pair_cross_inter hodd hv hd0 h0.1 h0.2.1 h1.1 h1.2.1 h0.2.2.1 h1.2.2.1
        h0.2.2.2 h1.2.2.2 (Finset.mem_erase.1 hp1S').1.symm
      have hci02 := pair_cross_inter hodd hv hd0 h0.1 h0.2.1 h2.1 h2.2.1 h0.2.2.1 h2.2.2.1
        h0.2.2.2 h2.2.2.2 (Finset.mem_erase.1 hp2S').1.symm
      have hci12 := pair_cross_inter hodd hv hd0 h1.1 h1.2.1 h2.1 h2.2.1 h1.2.2.1 h2.2.2.1
        h1.2.2.2 h2.2.2.2 hne12
      have ha1Q : a ∈ p1.2 := by
        rcases Finset.not_disjoint_iff.1 hci01.2.2.2.1 with ⟨x, hx0, hx1⟩
        rw [hP0eq] at hx0; simp at hx0
        rcases hx0 with rfl | rfl
        · exact hx1
        · exact absurd hx1 (Finset.disjoint_left.1 h1.2.2.1 hb1P)
      have ha2Q : a ∈ p2.2 := by
        rcases Finset.not_disjoint_iff.1 hci02.2.2.2.1 with ⟨x, hx0, hx2⟩
        rw [hP0eq] at hx0; simp at hx0
        rcases hx0 with rfl | rfl
        · exact hx2
        · exact absurd hx2 (Finset.disjoint_left.1 h2.2.2.1 hb2P)
      rcases hci12.2.2.2.2.2 with hdjP | hdjQ
      · exact Finset.disjoint_left.1 hdjP hb1P hb2P
      · exact Finset.disjoint_left.1 hdjQ ha1Q ha2Q
    omega
  -- Split: either 2 ≤ #SA (and 1 ≤ #SB) or 2 ≤ #SB (and 1 ≤ #SA)
  by_cases hA2 : 2 ≤ #SA
  · have hB1 : 1 ≤ #SB := by omega
    obtain ⟨p1, hp1, p2, hp2, hne12⟩ := Finset.one_lt_card.1 (by omega : 1 < #SA)
    obtain ⟨p3, hp3⟩ := Finset.card_pos.1 (by omega : 0 < #SB)
    have hp1S' := (Finset.mem_filter.1 hp1).1
    have hp2S' := (Finset.mem_filter.1 hp2).1
    have hp3S' := (Finset.mem_filter.1 hp3).1
    have h13 : p1 ≠ p3 := fun h => by
      subst h; exact (hSA_prop p1 hp1).1 (hSB_prop p1 hp3).1
    have h23 : p2 ≠ p3 := fun h => by
      subst h; exact (hSA_prop p2 hp2).1 (hSB_prop p2 hp3).1
    exact u_pair_no_two_A_one_B hodd hv hd0 S hS hp0
      (Finset.mem_erase.1 hp1S').2 (Finset.mem_erase.1 hp2S').2 (Finset.mem_erase.1 hp3S').2
      (Finset.mem_erase.1 hp1S').1 (Finset.mem_erase.1 hp2S').1 (Finset.mem_erase.1 hp3S').1
      hne12 h13 h23 (hSA_prop p1 hp1) (hSA_prop p2 hp2) (hSB_prop p3 hp3)
  · -- #SA ≤ 1, so #SB ≥ 2; actually check if #SB ≥ 3 -> impossible by same swap argument!
    -- Even better: if #SA = 0, then #SB ≥ 3, impossible by #SA_swap ≤ 2!
    have hSB_le2 : #SB ≤ 2 := by
      have hQ0c : #p0.2 = 2 := (Finset.mem_powersetCard.1 h0.2.1).2
      obtain ⟨c, hcQ0⟩ := Finset.card_pos.1 (by omega : 0 < #p0.2)
      obtain ⟨e, hec, hQ0eq⟩ := pair_eq_of_mem_of_card_two hQ0c hcQ0
      let SBc := SB.filter (fun p => c ∈ p.2)
      let SBe := SB.filter (fun p => c ∉ p.2)
      have hsplit : #SBc + #SBe = #SB := Finset.card_filter_add_card_filter_not _
      have hSBc_le1 : #SBc ≤ 1 := by
        by_contra h
        obtain ⟨p1, hp1, p2, hp2, hne12⟩ := Finset.one_lt_card.1 (by omega : 1 < #SBc)
        have hc1 : c ∈ p1.2 := (Finset.mem_filter.1 hp1).2
        have hc2 : c ∈ p2.2 := (Finset.mem_filter.1 hp2).2
        have hp1S' := (Finset.mem_filter.1 (Finset.mem_filter.1 hp1).1).1
        have hp2S' := (Finset.mem_filter.1 (Finset.mem_filter.1 hp2).1).1
        have h1 := hS p1 (Finset.mem_erase.1 hp1S').2
        have h2 := hS p2 (Finset.mem_erase.1 hp2S').2
        have hci01 := pair_cross_inter hodd hv hd0 h0.1 h0.2.1 h1.1 h1.2.1 h0.2.2.1 h1.2.2.1
          h0.2.2.2 h1.2.2.2 (Finset.mem_erase.1 hp1S').1.symm
        have hci02 := pair_cross_inter hodd hv hd0 h0.1 h0.2.1 h2.1 h2.2.1 h0.2.2.1 h2.2.2.1
          h0.2.2.2 h2.2.2.2 (Finset.mem_erase.1 hp2S').1.symm
        have hci12 := pair_cross_inter hodd hv hd0 h1.1 h1.2.1 h2.1 h2.2.1 h1.2.2.1 h2.2.2.1
          h1.2.2.2 h2.2.2.2 hne12
        have he1 : e ∈ p1.1 := by
          rcases Finset.not_disjoint_iff.1 hci01.2.2.2.2.1 with ⟨x, hx1, hx0⟩
          rw [hQ0eq] at hx0; simp at hx0
          rcases hx0 with rfl | rfl
          · exact absurd hx1 (Finset.disjoint_right.1 h1.2.2.1 hc1)
          · exact hx1
        have he2 : e ∈ p2.1 := by
          rcases Finset.not_disjoint_iff.1 hci02.2.2.2.2.1 with ⟨x, hx2, hx0⟩
          rw [hQ0eq] at hx0; simp at hx0
          rcases hx0 with rfl | rfl
          · exact absurd hx2 (Finset.disjoint_right.1 h2.2.2.1 hc2)
          · exact hx2
        rcases hci12.2.2.2.2.2 with hdjP | hdjQ
        · exact Finset.disjoint_left.1 hdjP he1 he2
        · exact Finset.disjoint_left.1 hdjQ hc1 hc2
      have hSBe_le1 : #SBe ≤ 1 := by
        by_contra h
        obtain ⟨p1, hp1, p2, hp2, hne12⟩ := Finset.one_lt_card.1 (by omega : 1 < #SBe)
        have hc1 : c ∉ p1.2 := (Finset.mem_filter.1 hp1).2
        have hc2 : c ∉ p2.2 := (Finset.mem_filter.1 hp2).2
        have hp1SB := (Finset.mem_filter.1 hp1).1
        have hp2SB := (Finset.mem_filter.1 hp2).1
        have he1Q : e ∈ p1.2 := by
          rcases Finset.not_disjoint_iff.1 (hSB_prop p1 hp1SB).2 with ⟨x, hx1, hx0⟩
          rw [hQ0eq] at hx0; simp at hx0
          rcases hx0 with rfl | rfl
          · exact absurd hx1 hc1
          · exact hx1
        have he2Q : e ∈ p2.2 := by
          rcases Finset.not_disjoint_iff.1 (hSB_prop p2 hp2SB).2 with ⟨x, hx2, hx0⟩
          rw [hQ0eq] at hx0; simp at hx0
          rcases hx0 with rfl | rfl
          · exact absurd hx2 hc2
          · exact hx2
        have hp1S' := (Finset.mem_filter.1 hp1SB).1
        have hp2S' := (Finset.mem_filter.1 hp2SB).1
        have h1 := hS p1 (Finset.mem_erase.1 hp1S').2
        have h2 := hS p2 (Finset.mem_erase.1 hp2S').2
        have hci01 := pair_cross_inter hodd hv hd0 h0.1 h0.2.1 h1.1 h1.2.1 h0.2.2.1 h1.2.2.1
          h0.2.2.2 h1.2.2.2 (Finset.mem_erase.1 hp1S').1.symm
        have hci02 := pair_cross_inter hodd hv hd0 h0.1 h0.2.1 h2.1 h2.2.1 h0.2.2.1 h2.2.2.1
          h0.2.2.2 h2.2.2.2 (Finset.mem_erase.1 hp2S').1.symm
        have hci12 := pair_cross_inter hodd hv hd0 h1.1 h1.2.1 h2.1 h2.2.1 h1.2.2.1 h2.2.2.1
          h1.2.2.2 h2.2.2.2 hne12
        have hc1P : c ∈ p1.1 := by
          rcases Finset.not_disjoint_iff.1 hci01.2.2.2.2.1 with ⟨x, hx1, hx0⟩
          rw [hQ0eq] at hx0; simp at hx0
          rcases hx0 with rfl | rfl
          · exact hx1
          · exact absurd hx1 (Finset.disjoint_right.1 h1.2.2.1 he1Q)
        have hc2P : c ∈ p2.1 := by
          rcases Finset.not_disjoint_iff.1 hci02.2.2.2.2.1 with ⟨x, hx2, hx0⟩
          rw [hQ0eq] at hx0; simp at hx0
          rcases hx0 with rfl | rfl
          · exact hx2
          · exact absurd hx2 (Finset.disjoint_right.1 h2.2.2.1 he2Q)
        rcases hci12.2.2.2.2.2 with hdjP | hdjQ
        · exact Finset.disjoint_left.1 hdjP hc1P hc2P
        · exact Finset.disjoint_left.1 hdjQ he1Q he2Q
      omega
    have hB2 : 2 ≤ #SB := by omega
    have hA1 : 1 ≤ #SA := by omega
    obtain ⟨p1, hp1, p2, hp2, hne12⟩ := Finset.one_lt_card.1 (by omega : 1 < #SB)
    obtain ⟨p3, hp3⟩ := Finset.card_pos.1 (by omega : 0 < #SA)
    have hp1S' := (Finset.mem_filter.1 hp1).1
    have hp2S' := (Finset.mem_filter.1 hp2).1
    have hp3S' := (Finset.mem_filter.1 hp3).1
    let Sw := S.image Prod.swap
    have hSw : ∀ p ∈ Sw, p.1 ∈ A.powersetCard 2 ∧ p.2 ∈ A.powersetCard 2 ∧
        Disjoint p.1 p.2 ∧ (∑ x ∈ p.2, x) - (∑ x ∈ p.1, x) = -d := by
      intro p hp
      rcases Finset.mem_image.1 hp with ⟨⟨P, Q⟩, hq, rfl⟩
      have h := hS (P, Q) hq
      exact ⟨h.2.1, h.1, h.2.2.1.symm, by dsimp [Prod.swap]; linear_combination -h.2.2.2⟩
    have h13 : p1 ≠ p3 := fun h => by
      subst h; exact (hSA_prop p1 hp3).1 (hSB_prop p1 hp1).1
    have h23 : p2 ≠ p3 := fun h => by
      subst h; exact (hSA_prop p2 hp3).1 (hSB_prop p2 hp2).1
    exact u_pair_no_two_A_one_B hodd hv (neg_ne_zero.2 hd0) Sw hSw
      (Finset.mem_image_of_mem _ hp0)
      (Finset.mem_image_of_mem _ (Finset.mem_erase.1 hp1S').2)
      (Finset.mem_image_of_mem _ (Finset.mem_erase.1 hp2S').2)
      (Finset.mem_image_of_mem _ (Finset.mem_erase.1 hp3S').2)
      (fun h => (Finset.mem_erase.1 hp1S').1 (Prod.swap_injective h))
      (fun h => (Finset.mem_erase.1 hp2S').1 (Prod.swap_injective h))
      (fun h => (Finset.mem_erase.1 hp3S').1 (Prod.swap_injective h))
      (fun h => hne12 (Prod.swap_injective h))
      (fun h => h13 (Prod.swap_injective h))
      (fun h => h23 (Prod.swap_injective h))
      ⟨(hSB_prop p1 hp1).2, (hSB_prop p1 hp1).1⟩
      ⟨(hSB_prop p2 hp2).2, (hSB_prop p2 hp2).1⟩
      ⟨(hSA_prop p3 hp3).2, (hSA_prop p3 hp3).1⟩

/-! ### Section 3: Complement bound, `k = 2`, `k = 3`, and `n ≤ 6` -/

private lemma self_multiset_repr {N : ℕ} (A : Finset (ZMod N)) :
    ∀ x ∈ A, ∃ P : Multiset (ZMod N), (∀ a ∈ P, a ∈ A) ∧ P.card = 1 ∧ P.sum = x := by
  intro x hx
  exact ⟨{x}, fun a ha => (Multiset.mem_singleton.1 ha) ▸ hx, by simp, by simp⟩

private lemma add_multiset_repr {N : ℕ} {A X Y : Finset (ZMod N)} {k1 k2 : ℕ}
    (hX : ∀ x ∈ X, ∃ P : Multiset (ZMod N), (∀ a ∈ P, a ∈ A) ∧ P.card = k1 ∧ P.sum = x)
    (hY : ∀ y ∈ Y, ∃ Q : Multiset (ZMod N), (∀ a ∈ Q, a ∈ A) ∧ Q.card = k2 ∧ Q.sum = y) :
    ∀ z ∈ X + Y, ∃ R : Multiset (ZMod N), (∀ a ∈ R, a ∈ A) ∧ R.card = k1 + k2 ∧ R.sum = z := by
  intro z hz
  rcases Finset.mem_add.1 hz with ⟨x, hx, y, hy, rfl⟩
  rcases hX x hx with ⟨P, hP, hPc, hPs⟩
  rcases hY y hy with ⟨Q, hQ, hQc, hQs⟩
  refine ⟨P + Q, fun a ha => ?_, by rw [Multiset.card_add, hPc, hQc],
    by rw [Multiset.sum_add, hPs, hQs]⟩
  rw [Multiset.mem_add] at ha
  rcases ha with ha | ha
  · exact hP a ha
  · exact hQ a ha

private lemma complement_inter_le {N : ℕ} (hodd : N % 2 = 1) {A X Y : Finset (ZMod N)}
    (hv : IsValidMod A) {k1 k2 : ℕ} (hk : k1 + k2 = #A)
    (hX : ∀ x ∈ X, ∃ P : Multiset (ZMod N), (∀ a ∈ P, a ∈ A) ∧ P.card = k1 ∧ P.sum = x)
    (hY : ∀ y ∈ Y, ∃ Q : Multiset (ZMod N), (∀ a ∈ Q, a ∈ A) ∧ Q.card = k2 ∧ Q.sum = y) :
    #X + #Y ≤ N + (#A).choose k1 := by
  classical
  have : NeZero N := ⟨by omega⟩
  let S := ∑ a ∈ A, a
  let Y' := Y.image (fun y => S - y)
  have hY'card : #Y' = #Y := by
    apply Finset.card_image_of_injective
    intro a b hab; linear_combination -hab
  have huni : #(X ∪ Y') ≤ N := by
    calc #(X ∪ Y') ≤ Fintype.card (ZMod N) := Finset.card_le_univ _
      _ = N := ZMod.card N
  have hinter_sub : X ∩ Y' ⊆ (A.powersetCard k1).image (fun U => ∑ u ∈ U, u) := by
    intro x hx
    rcases Finset.mem_inter.1 hx with ⟨hxX, hxY'⟩
    rcases Finset.mem_image.1 hxY' with ⟨y, hyY, hyx⟩
    rcases hX x hxX with ⟨P, hP, hPc, hPs⟩
    rcases hY y hyY with ⟨Q, hQ, hQc, hQs⟩
    have hPQ : ∀ a ∈ P + Q, a ∈ A := by
      intro a ha; rw [Multiset.mem_add] at ha
      rcases ha with ha | ha
      · exact hP a ha
      · exact hQ a ha
    have hPQeq := multiset_eq_of_valid hv (P + Q) hPQ A (Finset.Subset.refl A)
      (by rw [Multiset.card_add, hPc, hQc, hk])
      (by rw [Multiset.sum_add, hPs, hQs]; linear_combination -hyx)
    have hPnd : P.Nodup := by
      have hPle : P ≤ A.val := by rw [← hPQeq]; exact Multiset.le_add_right P Q
      exact Multiset.nodup_of_le hPle A.nodup
    let U : Finset (ZMod N) := ⟨P, hPnd⟩
    have hUmem : U ∈ A.powersetCard k1 := by
      rw [Finset.mem_powersetCard]
      exact ⟨fun a ha => hP a ha, hPc⟩
    exact Finset.mem_image.2 ⟨U, hUmem, by rw [← finset_val_sum]; exact hPs⟩
  have hinter : #(X ∩ Y') ≤ (#A).choose k1 := by
    calc #(X ∩ Y') ≤ #((A.powersetCard k1).image (fun U => ∑ u ∈ U, u)) :=
          Finset.card_le_card hinter_sub
      _ = (#A).choose k1 := card_powersetCard_sum hv k1
  have hcu := Finset.card_union_add_card_inter X Y'
  omega

private lemma card_sum2 {N : ℕ} (hodd : N % 2 = 1) {A : Finset (ZMod N)} (hv : IsValidMod A) :
    #A + (#A).choose 2 ≤ #(A + A) := by
  classical
  let D2 := A.image (fun a => 2 * a)
  let S2 := (A.powersetCard 2).image (fun P => ∑ x ∈ P, x)
  have hD2 : #D2 = #A := Finset.card_image_of_injective A (mul_two_inj hodd)
  have hS2 : #S2 = (#A).choose 2 := card_powersetCard_sum hv 2
  have hdj : Disjoint D2 S2 := by
    rw [Finset.disjoint_left]
    intro g hg1 hg2
    rcases Finset.mem_image.1 hg1 with ⟨c, hc, rfl⟩
    rcases Finset.mem_image.1 hg2 with ⟨P, hP, hPsum⟩
    rw [Finset.mem_powersetCard] at hP
    obtain ⟨a, haP⟩ := Finset.card_pos.1 (by omega : 0 < #P)
    obtain ⟨b, hba, hPeq⟩ := pair_eq_of_mem_of_card_two hP.2 haP
    rw [hPeq, Finset.sum_pair hba.symm] at hPsum
    have h3 := no_3ap_of_valid_odd hodd hv (hP.1 (by rw [hPeq]; simp)) (hP.1 (by rw [hPeq]; simp))
      hc hPsum
    exact hba (by rw [h3.1, h3.2])
  have hsub : D2 ∪ S2 ⊆ A + A := by
    intro g hg
    rcases Finset.mem_union.1 hg with hg | hg
    · rcases Finset.mem_image.1 hg with ⟨a, ha, rfl⟩
      exact Finset.mem_add.2 ⟨a, ha, a, ha, by ring⟩
    · rcases Finset.mem_image.1 hg with ⟨P, hP, rfl⟩
      rw [Finset.mem_powersetCard] at hP
      obtain ⟨a, haP⟩ := Finset.card_pos.1 (by omega : 0 < #P)
      obtain ⟨b, hba, hPeq⟩ := pair_eq_of_mem_of_card_two hP.2 haP
      rw [hPeq, Finset.sum_pair hba.symm]
      exact Finset.mem_add.2 ⟨a, hP.1 (by rw [hPeq]; simp), b, hP.1 (by rw [hPeq]; simp), rfl⟩
  calc #A + (#A).choose 2 = #D2 + #S2 := by rw [hD2, hS2]
    _ = #(D2 ∪ S2) := (Finset.card_union_of_disjoint hdj).symm
    _ ≤ #(A + A) := Finset.card_le_card hsub

/-- Double-counting first moment: `∑ z ∈ A, #(F z) = ∑ g ∈ A.biUnion F, deg(g)`. -/
private lemma sum_card_eq_sum_deg {α β : Type*} [DecidableEq α] [DecidableEq β]
    (A : Finset α) (F : α → Finset β) :
    ∑ z ∈ A, #(F z) = ∑ g ∈ A.biUnion F, #(A.filter fun z => g ∈ F z) := by
  classical
  have h1 : ∀ z ∈ A, #(F z) = ∑ g ∈ A.biUnion F, (if g ∈ F z then (1 : ℕ) else 0) := by
    intro z hz
    rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul, mul_one]
    congr 1
    ext g
    simp only [Finset.mem_filter, Finset.mem_biUnion]
    exact ⟨fun hg => ⟨⟨z, hz, hg⟩, hg⟩, fun h => h.2⟩
  rw [Finset.sum_congr rfl h1, Finset.sum_comm]
  refine Finset.sum_congr rfl fun g _ => ?_
  rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul, mul_one]

/-- Double-counting second moment over `A.offDiag`. -/
private lemma sum_offDiag_inter_eq_sum_deg_mul {α β : Type*} [DecidableEq α] [DecidableEq β]
    (A : Finset α) (F : α → Finset β) :
    ∑ p ∈ A.offDiag, #(F p.1 ∩ F p.2) =
      ∑ g ∈ A.biUnion F, #(A.filter fun z => g ∈ F z) * (#(A.filter fun z => g ∈ F z) - 1) := by
  classical
  have h1 : ∀ p ∈ A.offDiag, #(F p.1 ∩ F p.2) =
      ∑ g ∈ A.biUnion F, (if g ∈ F p.1 ∧ g ∈ F p.2 then (1 : ℕ) else 0) := by
    intro p hp
    rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul, mul_one]
    congr 1
    ext g
    simp only [Finset.mem_inter, Finset.mem_filter, Finset.mem_biUnion]
    exact ⟨fun ⟨hg1, hg2⟩ => ⟨⟨p.1, (Finset.mem_offDiag.1 hp).1, hg1⟩, hg1, hg2⟩, fun h => h.2⟩
  rw [Finset.sum_congr rfl h1, Finset.sum_comm]
  refine Finset.sum_congr rfl fun g _ => ?_
  let B := A.filter fun z => g ∈ F z
  have hcard : #(B.offDiag) = #B * (#B - 1) := by
    have := Finset.offDiag_card (s := B)
    have hmul : #B * #B - #B = #B * (#B - 1) := by
      cases hb : #B with
      | zero => simp
      | succ k => simp [Nat.mul_succ]
    omega
  rw [← hcard, ← Finset.sum_filter, Finset.sum_const, smul_eq_mul, mul_one]
  congr 1
  ext p
  simp only [Finset.mem_filter, Finset.mem_offDiag, B]
  tauto

private lemma bonferroni_k3 {α β : Type*} [DecidableEq α] [DecidableEq β]
    (A : Finset α) (F : α → Finset β) :
    2 * ∑ z ∈ A, #(F z) ≤ 2 * #(A.biUnion F) + ∑ p ∈ A.offDiag, #(F p.1 ∩ F p.2) := by
  classical
  rw [sum_card_eq_sum_deg, sum_offDiag_inter_eq_sum_deg_mul, Finset.mul_sum]
  have h2U : 2 * #(A.biUnion F) = ∑ _g ∈ A.biUnion F, 2 := by
    rw [Finset.sum_const, smul_eq_mul, mul_comm]
  rw [h2U, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun g _ => ?_
  set m := #(A.filter fun z => g ∈ F z)
  rcases m with _ | m
  · simp
  · rcases m with _ | m
    · simp
    · simp only [Nat.add_sub_cancel]; nlinarith

private lemma bonferroni_k4 {α β : Type*} [DecidableEq α] [DecidableEq β]
    (A : Finset α) (F : α → Finset β) :
    4 * ∑ z ∈ A, #(F z) ≤ 6 * #(A.biUnion F) + ∑ p ∈ A.offDiag, #(F p.1 ∩ F p.2) := by
  classical
  rw [sum_card_eq_sum_deg, sum_offDiag_inter_eq_sum_deg_mul, Finset.mul_sum]
  have h6U : 6 * #(A.biUnion F) = ∑ _g ∈ A.biUnion F, 6 := by
    rw [Finset.sum_const, smul_eq_mul, mul_comm]
  rw [h6U, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun g _ => ?_
  set m := #(A.filter fun z => g ∈ F z)
  rcases m with _ | m
  · simp
  · rcases m with _ | m
    · simp
    · rcases m with _ | m
      · simp
      · simp only [Nat.add_sub_cancel]; nlinarith

private lemma card_sum3_bound {N : ℕ} (hodd : N % 2 = 1) {A : Finset (ZMod N)} (hv : IsValidMod A) :
    2 * (#A + (#A).choose 2 + (#A).choose 3) +
      #(A.offDiag.filter fun p => ¬ ∃ u ∈ A, ∃ v ∈ A, 2 * (p.1 - p.2) = u - v) ≤
      2 * #(A + A + A) := by
  classical
  let T : ZMod N → Finset (ZMod N) := fun z => A.image (fun a => 2 * z + a)
  let R3 := A.biUnion T
  let S3 := (A.powersetCard 3).image (fun P => ∑ x ∈ P, x)
  have hTcard : ∀ z ∈ A, #(T z) = #A := fun z _ => by
    apply Finset.card_image_of_injective
    intro a b hab; linear_combination hab
  have hS1 : ∑ z ∈ A, #(T z) = #A * #A := by
    rw [Finset.sum_congr rfl hTcard, Finset.sum_const, smul_eq_mul]
  let L_ord := A.offDiag.filter fun p => ∃ u ∈ A, ∃ v ∈ A, 2 * (p.1 - p.2) = u - v
  let U_ord := A.offDiag.filter fun p => ¬ ∃ u ∈ A, ∃ v ∈ A, 2 * (p.1 - p.2) = u - v
  have hLU : #L_ord + #U_ord = #A * (#A - 1) := by
    have h1 := Finset.card_filter_add_card_filter_not (s := A.offDiag)
      (fun p => ∃ u ∈ A, ∃ v ∈ A, 2 * (p.1 - p.2) = u - v)
    change #L_ord + #U_ord = #A.offDiag at h1
    have h2 := Finset.offDiag_card (s := A)
    have h3 : #A * #A - #A = #A * (#A - 1) := by
      cases hn : #A with
      | zero => simp
      | succ k => simp [Nat.mul_succ]
    omega
  have hinter_le : ∀ p ∈ A.offDiag, #(T p.1 ∩ T p.2) ≤
      if (∃ u ∈ A, ∃ v ∈ A, 2 * (p.1 - p.2) = u - v) then 1 else 0 := by
    intro p hp
    rcases Finset.mem_offDiag.1 hp with ⟨hp1, hp2, hne⟩
    split_ifs with hL
    · rw [Finset.card_le_one]
      intro g1 hg1 g2 hg2
      rcases Finset.mem_inter.1 hg1 with ⟨h11, h12⟩
      rcases Finset.mem_inter.1 hg2 with ⟨h21, h22⟩
      rcases Finset.mem_image.1 h11 with ⟨a1, ha1, rfl⟩
      rcases Finset.mem_image.1 h12 with ⟨b1, hb1, heq1⟩
      rcases Finset.mem_image.1 h21 with ⟨a2, ha2, rfl⟩
      rcases Finset.mem_image.1 h22 with ⟨b2, hb2, heq2⟩
      have hba1 : b1 - a1 = 2 * (p.1 - p.2) := by linear_combination heq1
      have hba2 : b2 - a2 = 2 * (p.1 - p.2) := by linear_combination heq2
      have hne_b1a1 : b1 ≠ a1 := by
        intro h; subst h
        have : 2 * p.1 = 2 * p.2 := by linear_combination -hba1
        exact hne (mul_two_cancel hodd this)
      have hdi := diff_inj_of_valid hodd hv hb1 ha1 hb2 ha2 hne_b1a1 (by rw [hba1, hba2])
      rw [hdi.2]
    · rw [Nat.le_zero, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
      intro g hg
      rcases Finset.mem_inter.1 hg with ⟨hg1, hg2⟩
      rcases Finset.mem_image.1 hg1 with ⟨a, ha, rfl⟩
      rcases Finset.mem_image.1 hg2 with ⟨b, hb, heq⟩
      exact hL ⟨b, hb, a, ha, by linear_combination -heq⟩
  have hS2_le : ∑ p ∈ A.offDiag, #(T p.1 ∩ T p.2) ≤ #L_ord := by
    calc ∑ p ∈ A.offDiag, #(T p.1 ∩ T p.2)
        ≤ ∑ p ∈ A.offDiag, (if (∃ u ∈ A, ∃ v ∈ A, 2 * (p.1 - p.2) = u - v) then (1 : ℕ) else 0) :=
          Finset.sum_le_sum hinter_le
      _ = #L_ord := by rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul, mul_one]
  have hbon := bonferroni_k3 A T
  rw [hS1] at hbon
  have hR3_2 : 2 * (#A + (#A).choose 2) + #U_ord ≤ 2 * #R3 := by
    have hch2 : 2 * (#A).choose 2 = #A * (#A - 1) := by
      rw [Nat.choose_two_right, Nat.mul_div_cancel']
      exact (Nat.even_mul_pred_self #A).two_dvd
    have hsq : #A * #A = #A + #A * (#A - 1) := by
      cases hn : #A with
      | zero => simp
      | succ k => simp [Nat.mul_succ]; ring
    change 2 * (#A * #A) ≤ 2 * #R3 + _ at hbon
    omega
  have hdj : Disjoint R3 S3 := by
    rw [Finset.disjoint_left]
    intro g hg1 hg2
    rcases Finset.mem_biUnion.1 hg1 with ⟨z, hz, hgT⟩
    rcases Finset.mem_image.1 hgT with ⟨y, hy, rfl⟩
    rcases Finset.mem_image.1 hg2 with ⟨P, hP, hPsum⟩
    rw [Finset.mem_powersetCard] at hP
    obtain ⟨u, huP⟩ := Finset.card_pos.1 (by omega : 0 < #P)
    have hPe1 : #(P.erase u) = 2 := by rw [Finset.card_erase_of_mem huP, hP.2]
    obtain ⟨v, hvPe⟩ := Finset.card_pos.1 (by omega : 0 < #(P.erase u))
    obtain ⟨w, hwv, hPeeq⟩ := pair_eq_of_mem_of_card_two hPe1 hvPe
    have hvu : v ≠ u := (Finset.mem_erase.1 hvPe).1
    have hwu : w ≠ u := (Finset.mem_erase.1 (by rw [hPeeq]; simp)).1
    have hPeq : P = insert u {v, w} := by rw [← hPeeq, Finset.insert_erase huP]
    have hu_not : u ∉ ({v, w} : Finset (ZMod N)) := by simp [hvu.symm, hwu.symm]
    rw [hPeq, Finset.sum_insert hu_not, Finset.sum_pair hwv.symm] at hPsum
    exact no_two_plus_one_eq_three hv hz hy (hP.1 huP)
      (hP.1 (Finset.mem_erase.1 hvPe).2) (hP.1 (Finset.mem_erase.1 (by rw [hPeeq]; simp)).2)
      hvu.symm hwu.symm hwv.symm (by linear_combination -hPsum)
  have hsub : R3 ∪ S3 ⊆ A + A + A := by
    intro g hg
    rcases Finset.mem_union.1 hg with hg | hg
    · rcases Finset.mem_biUnion.1 hg with ⟨z, hz, hgT⟩
      rcases Finset.mem_image.1 hgT with ⟨y, hy, rfl⟩
      have hzz : z + z ∈ A + A := Finset.mem_add.2 ⟨z, hz, z, hz, rfl⟩
      exact Finset.mem_add.2 ⟨z + z, hzz, y, hy, by ring⟩
    · rcases Finset.mem_image.1 hg with ⟨P, hP, rfl⟩
      rw [Finset.mem_powersetCard] at hP
      obtain ⟨u, huP⟩ := Finset.card_pos.1 (by omega : 0 < #P)
      have hPe1 : #(P.erase u) = 2 := by rw [Finset.card_erase_of_mem huP, hP.2]
      obtain ⟨v, hvPe⟩ := Finset.card_pos.1 (by omega : 0 < #(P.erase u))
      obtain ⟨w, hwv, hPeeq⟩ := pair_eq_of_mem_of_card_two hPe1 hvPe
      have hvu : v ≠ u := (Finset.mem_erase.1 hvPe).1
      have hwu : w ≠ u := (Finset.mem_erase.1 (by rw [hPeeq]; simp)).1
      have hPeq : P = insert u {v, w} := by rw [← hPeeq, Finset.insert_erase huP]
      have hu_not : u ∉ ({v, w} : Finset (ZMod N)) := by simp [hvu.symm, hwu.symm]
      rw [hPeq, Finset.sum_insert hu_not, Finset.sum_pair hwv.symm]
      have huv : u + v ∈ A + A :=
        Finset.mem_add.2 ⟨u, hP.1 huP, v, hP.1 (Finset.mem_erase.1 hvPe).2, rfl⟩
      exact Finset.mem_add.2 ⟨u + v, huv, w, hP.1 (Finset.mem_erase.1 (by rw [hPeeq]; simp)).2,
        by ring⟩
  have hS3card : #S3 = (#A).choose 3 := card_powersetCard_sum hv 3
  have hcard_le : #R3 + #S3 ≤ #(A + A + A) := by
    rw [← Finset.card_union_of_disjoint hdj]
    exact Finset.card_le_card hsub
  change 2 * (#A + (#A).choose 2 + (#A).choose 3) + #U_ord ≤ 2 * #(A + A + A)
  omega

private lemma bound_n_le_6 {N : ℕ} (hodd : N % 2 = 1) {A : Finset (ZMod N)}
    (hv : IsValidMod A) (hle : #A ≤ 6) : 2 ^ #A ≤ N + 1 := by
  have : NeZero N := ⟨by omega⟩
  have h1 := self_multiset_repr A
  have h2 := add_multiset_repr h1 h1
  have h3 := add_multiset_repr h2 h1
  have hs2 := card_sum2 hodd hv
  have hs3 := card_sum3_bound hodd hv
  have h22 : Nat.choose 2 2 = 1 := by decide
  have h32 : Nat.choose 3 2 = 3 := by decide
  have h42 : Nat.choose 4 2 = 6 := by decide
  have h52 : Nat.choose 5 2 = 10 := by decide
  have h53 : Nat.choose 5 3 = 10 := by decide
  have h62 : Nat.choose 6 2 = 15 := by decide
  have h63 : Nat.choose 6 3 = 20 := by decide
  have hn : #A = 0 ∨ #A = 1 ∨ #A = 2 ∨ #A = 3 ∨ #A = 4 ∨ #A = 5 ∨ #A = 6 := by omega
  rcases hn with h | h | h | h | h | h | h
  · rw [h]; omega
  · rw [h]; omega
  · rw [h, h22] at hs2
    rw [h]
    have hleN : #(A + A) ≤ N := by
      calc #(A + A) ≤ Fintype.card (ZMod N) := Finset.card_le_univ _
        _ = N := ZMod.card N
    omega
  · have hc := complement_inter_le hodd hv (by omega : 2 + 1 = #A) h2 h1
    rw [h, h32] at hs2 hc; rw [h]; omega
  · have hc := complement_inter_le hodd hv (by omega : 2 + 2 = #A) h2 h2
    rw [h, h42] at hs2 hc; rw [h]; omega
  · have hc := complement_inter_le hodd hv (by omega : 3 + 2 = #A) h3 h2
    rw [h, h52] at hs2; rw [h, h52, h53] at hs3; rw [h, h53] at hc; rw [h]; omega
  · have hc := complement_inter_le hodd hv (by omega : 3 + 3 = #A) h3 h3
    rw [h, h62, h63] at hs3; rw [h, h63] at hc; rw [h]; omega

/-! ### Section 4: `k = 4` Dawson–Sankoff Bound 2 (`{S_z}` only) -/

private lemma card_inter_S_le_of_U {N : ℕ} (hodd : N % 2 = 1) {A : Finset (ZMod N)}
    (hv : IsValidMod A) {z1 z2 : ZMod N} (_hz1 : z1 ∈ A) (_hz2 : z2 ∈ A) (hne : z1 ≠ z2)
    (hU : ¬ ∃ u ∈ A, ∃ v ∈ A, 2 * (z1 - z2) = u - v) :
    #(((A.powersetCard 2).image fun P => 2 * z1 + ∑ x ∈ P, x) ∩
      ((A.powersetCard 2).image fun P => 2 * z2 + ∑ x ∈ P, x)) ≤ 3 := by
  classical
  let d := 2 * (z1 - z2)
  have hd0 : d ≠ 0 := fun h => hne (mul_two_cancel hodd (by linear_combination h))
  let S_z1 := (A.powersetCard 2).image fun P => 2 * z1 + ∑ x ∈ P, x
  let S_z2 := (A.powersetCard 2).image fun P => 2 * z2 + ∑ x ∈ P, x
  let Pairs := ((A.powersetCard 2).product (A.powersetCard 2)).filter fun pq =>
    Disjoint pq.1 pq.2 ∧ (∑ x ∈ pq.2, x) - (∑ x ∈ pq.1, x) = d
  have hPairs_le3 : #Pairs ≤ 3 := by
    apply u_pair_le_three hodd hv hd0 Pairs
    intro pq hpq
    have h := Finset.mem_filter.1 hpq
    have hp := Finset.mem_product.1 h.1
    exact ⟨hp.1, hp.2, h.2.1, h.2.2⟩
  have hsub : S_z1 ∩ S_z2 ⊆ Pairs.image (fun pq => 2 * z1 + ∑ x ∈ pq.1, x) := by
    intro g hg
    rcases Finset.mem_inter.1 hg with ⟨hg1, hg2⟩
    rcases Finset.mem_image.1 hg1 with ⟨P, hP, rfl⟩
    rcases Finset.mem_image.1 hg2 with ⟨Q, hQ, hQeq⟩
    have hdiff : (∑ x ∈ Q, x) - (∑ x ∈ P, x) = d := by linear_combination hQeq
    have hdj : Disjoint P Q := by
      by_contra hnd
      rcases Finset.not_disjoint_iff.1 hnd with ⟨x, hxP, hxQ⟩
      obtain ⟨a, hax, hPeq⟩ := pair_eq_of_mem_of_card_two (Finset.mem_powersetCard.1 hP).2 hxP
      obtain ⟨c, hcx, hQeq'⟩ := pair_eq_of_mem_of_card_two (Finset.mem_powersetCard.1 hQ).2 hxQ
      rw [hPeq, hQeq', Finset.sum_pair hax.symm, Finset.sum_pair hcx.symm] at hdiff
      have haA : a ∈ A := (Finset.mem_powersetCard.1 hP).1 (by rw [hPeq]; simp)
      have hcA : c ∈ A := (Finset.mem_powersetCard.1 hQ).1 (by rw [hQeq']; simp)
      exact hU ⟨c, hcA, a, haA, by linear_combination -hdiff⟩
    exact Finset.mem_image.2 ⟨(P, Q), Finset.mem_filter.2 ⟨Finset.mem_product.2 ⟨hP, hQ⟩, hdj, hdiff⟩, rfl⟩
  calc #(S_z1 ∩ S_z2) ≤ #(Pairs.image fun pq => 2 * z1 + ∑ x ∈ pq.1, x) := Finset.card_le_card hsub
    _ ≤ #Pairs := Finset.card_image_le
    _ ≤ 3 := hPairs_le3

private lemma card_inter_S_le_of_L {N : ℕ} (hodd : N % 2 = 1) {A : Finset (ZMod N)}
    (hv : IsValidMod A) {z1 z2 : ZMod N} (_hz1 : z1 ∈ A) (_hz2 : z2 ∈ A) (hne : z1 ≠ z2)
    (hL : ∃ u ∈ A, ∃ v ∈ A, 2 * (z1 - z2) = u - v) :
    #(((A.powersetCard 2).image fun P => 2 * z1 + ∑ x ∈ P, x) ∩
      ((A.powersetCard 2).image fun P => 2 * z2 + ∑ x ∈ P, x)) ≤
      (#A - 2) + if (∃ c0 ∈ A, ∃ a0 ∈ A, 2 * (z1 - z2) = c0 - a0 ∧
        ∃ d ∈ A, ∃ b ∈ A, 2 * (c0 - a0) = d - b ∧ b ≠ c0 ∧ d ≠ a0) then 1 else 0 := by
  classical
  rcases hL with ⟨c0, hc0, a0, ha0, hca⟩
  have hca_ne : c0 ≠ a0 := by
    intro h; subst h
    have : 2 * z1 = 2 * z2 := by linear_combination hca
    exact hne (mul_two_cancel hodd this)
  let S_z1 := (A.powersetCard 2).image fun P => 2 * z1 + ∑ x ∈ P, x
  let S_z2 := (A.powersetCard 2).image fun P => 2 * z2 + ∑ x ∈ P, x
  let Sh := (A.erase c0 |>.erase a0).image (fun x => 2 * z1 + a0 + x)
  have hSh_le : #Sh ≤ #A - 2 := by
    have h1 : #(A.erase c0 |>.erase a0) = #A - 2 := by
      rw [Finset.card_erase_of_mem (Finset.mem_erase.2 ⟨hca_ne.symm, ha0⟩),
        Finset.card_erase_of_mem hc0]; omega
    calc #Sh ≤ #(A.erase c0 |>.erase a0) := Finset.card_image_le
      _ = #A - 2 := h1
  let Rem := (S_z1 ∩ S_z2) \ Sh
  have hRem_le : #Rem ≤ if (∃ c0' ∈ A, ∃ a0' ∈ A, 2 * (z1 - z2) = c0' - a0' ∧
        ∃ d ∈ A, ∃ b ∈ A, 2 * (c0' - a0') = d - b ∧ b ≠ c0' ∧ d ≠ a0') then 1 else 0 := by
    have hmem_rem : ∀ g ∈ Rem, ∃ d ∈ A, ∃ b ∈ A,
        2 * (c0 - a0) = d - b ∧ b ≠ c0 ∧ d ≠ a0 ∧ g = 2 * z1 + c0 + b := by
      intro g hg
      have hgI := (Finset.mem_sdiff.1 hg).1
      have hgN := (Finset.mem_sdiff.1 hg).2
      rcases Finset.mem_inter.1 hgI with ⟨hg1, hg2⟩
      rcases Finset.mem_image.1 hg1 with ⟨P, hP, rfl⟩
      rcases Finset.mem_image.1 hg2 with ⟨Q, hQ, hQeq⟩
      have hdiff : (∑ x ∈ Q, x) - (∑ x ∈ P, x) = c0 - a0 := by linear_combination hQeq + hca
      have hdj : Disjoint P Q := by
        by_contra hnd
        rcases Finset.not_disjoint_iff.1 hnd with ⟨x, hxP, hxQ⟩
        obtain ⟨a, hax, hPeq⟩ := pair_eq_of_mem_of_card_two (Finset.mem_powersetCard.1 hP).2 hxP
        obtain ⟨c, hcx, hQeq'⟩ := pair_eq_of_mem_of_card_two (Finset.mem_powersetCard.1 hQ).2 hxQ
        rw [hPeq, hQeq', Finset.sum_pair hax.symm, Finset.sum_pair hcx.symm] at hdiff
        have haA : a ∈ A := (Finset.mem_powersetCard.1 hP).1 (by rw [hPeq]; simp)
        have hcA : c ∈ A := (Finset.mem_powersetCard.1 hQ).1 (by rw [hQeq']; simp)
        rcases diff_inj_of_valid hodd hv hc0 ha0 hcA haA hca_ne (by linear_combination -hdiff) with ⟨rfl, rfl⟩
        have hxA : x ∈ A := (Finset.mem_powersetCard.1 hP).1 hxP
        have hxmem : x ∈ (A.erase c0).erase a0 :=
          Finset.mem_erase.2 ⟨hax.symm, Finset.mem_erase.2 ⟨hcx.symm, hxA⟩⟩
        apply hgN
        refine Finset.mem_image.2 ⟨x, hxmem, ?_⟩
        rw [hPeq, Finset.sum_pair hax.symm]; ring
      -- Disjoint P Q with sum Q + a0 = sum P + c0 ⇒ a0 ∈ Q and c0 ∈ P!
      have hPc := (Finset.mem_powersetCard.1 hP).2
      have hQc := (Finset.mem_powersetCard.1 hQ).2
      have hPsub := (Finset.mem_powersetCard.1 hP).1
      have hQsub := (Finset.mem_powersetCard.1 hQ).1
      have ha0Q : a0 ∈ Q := by
        by_contra ha0_not
        let Q' := insert a0 Q
        have hQ'c : #Q' = 3 := by rw [Finset.card_insert_of_notMem ha0_not, hQc]
        have hQ's : ∑ x ∈ Q', x = a0 + ∑ x ∈ Q, x := Finset.sum_insert ha0_not
        let P' : Multiset (ZMod N) := c0 ::ₘ P.val
        have hP'A : ∀ x ∈ P', x ∈ A := by
          intro x hx; rw [Multiset.mem_cons] at hx
          rcases hx with rfl | hx; exact hc0; exact hPsub hx
        have hmeq := multiset_eq_of_valid hv P' hP'A Q' (Finset.insert_subset ha0 hQsub)
          (by rw [Multiset.card_cons, Finset.card_val, hPc, hQ'c])
          (by rw [Multiset.sum_cons, finset_val_sum, hQ's]; linear_combination -hdiff)
        -- Every x ∈ P is in P' = Q'.val, so x ∈ Q' = insert a0 Q; since Disjoint P Q, x = a0 for ALL x ∈ P!
        obtain ⟨u, huP⟩ := Finset.card_pos.1 (by omega : 0 < #P)
        obtain ⟨v, hvu, hPeq⟩ := pair_eq_of_mem_of_card_two hPc huP
        have huQ' : u ∈ Q' := by
          have : u ∈ Q'.val := by rw [← hmeq]; exact Multiset.mem_cons_of_mem huP
          exact this
        have hvQ' : v ∈ Q' := by
          have : v ∈ Q'.val := by rw [← hmeq]; exact Multiset.mem_cons_of_mem (by rw [hPeq]; simp)
          exact this
        have hu_eq : u = a0 := (Finset.mem_insert.1 huQ').resolve_right (Finset.disjoint_left.1 hdj huP)
        have hv_eq : v = a0 := (Finset.mem_insert.1 hvQ').resolve_right
          (Finset.disjoint_left.1 hdj (by rw [hPeq]; simp))
        exact hvu (by rw [hu_eq, hv_eq])
      have hc0P : c0 ∈ P := by
        by_contra hc0_not
        let P' := insert c0 P
        have hP'c : #P' = 3 := by rw [Finset.card_insert_of_notMem hc0_not, hPc]
        have hP's : ∑ x ∈ P', x = c0 + ∑ x ∈ P, x := Finset.sum_insert hc0_not
        let Q' : Multiset (ZMod N) := a0 ::ₘ Q.val
        have hQ'A : ∀ x ∈ Q', x ∈ A := by
          intro x hx; rw [Multiset.mem_cons] at hx
          rcases hx with rfl | hx; exact ha0; exact hQsub hx
        have hmeq := multiset_eq_of_valid hv Q' hQ'A P' (Finset.insert_subset hc0 hPsub)
          (by rw [Multiset.card_cons, Finset.card_val, hQc, hP'c])
          (by rw [Multiset.sum_cons, finset_val_sum, hP's]; linear_combination hdiff)
        obtain ⟨u, huQ⟩ := Finset.card_pos.1 (by omega : 0 < #Q)
        obtain ⟨v, hvu, hQeq'⟩ := pair_eq_of_mem_of_card_two hQc huQ
        have huP' : u ∈ P' := by
          have : u ∈ P'.val := by rw [← hmeq]; exact Multiset.mem_cons_of_mem huQ
          exact this
        have hvP' : v ∈ P' := by
          have : v ∈ P'.val := by rw [← hmeq]; exact Multiset.mem_cons_of_mem (by rw [hQeq']; simp)
          exact this
        have hu_eq : u = c0 := (Finset.mem_insert.1 huP').resolve_right (Finset.disjoint_right.1 hdj huQ)
        have hv_eq : v = c0 := (Finset.mem_insert.1 hvP').resolve_right
          (Finset.disjoint_right.1 hdj (by rw [hQeq']; simp))
        exact hvu (by rw [hu_eq, hv_eq])
      obtain ⟨b, hbc0, hPeq⟩ := pair_eq_of_mem_of_card_two hPc hc0P
      obtain ⟨d, hda0, hQeq'⟩ := pair_eq_of_mem_of_card_two hQc ha0Q
      have hbA : b ∈ A := hPsub (by rw [hPeq]; simp)
      have hdA : d ∈ A := hQsub (by rw [hQeq']; simp)
      rw [hPeq, hQeq', Finset.sum_pair hbc0.symm, Finset.sum_pair hda0.symm] at hdiff
      refine ⟨d, hdA, b, hbA, by linear_combination -hdiff, hbc0, hda0, ?_⟩
      rw [hPeq, Finset.sum_pair hbc0.symm]; ring
    split_ifs with hex
    · rw [Finset.card_le_one]
      intro g1 hg1 g2 hg2
      rcases hmem_rem g1 hg1 with ⟨d1, hd1, b1, hb1, heq1, _, _, rfl⟩
      rcases hmem_rem g2 hg2 with ⟨d2, hd2, b2, hb2, heq2, _, _, rfl⟩
      have hd1b1 : d1 ≠ b1 := by
        intro h; subst h
        have : 2 * c0 = 2 * a0 := by linear_combination heq1
        exact hca_ne (mul_two_cancel hodd this)
      have hdi := diff_inj_of_valid hodd hv hd1 hb1 hd2 hb2 hd1b1 (by rw [← heq1, ← heq2])
      rw [hdi.2]
    · rw [Nat.le_zero, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
      intro g hg
      rcases hmem_rem g hg with ⟨d, hd, b, hb, heq, hbc0, hda0, _⟩
      exact hex ⟨c0, hc0, a0, ha0, hca, d, hd, b, hb, heq, hbc0, hda0⟩
  have hcu : #(S_z1 ∩ S_z2) ≤ #Sh + #Rem := by
    have hsub : S_z1 ∩ S_z2 ⊆ Sh ∪ Rem := fun x hx => by
      by_cases hxSh : x ∈ Sh
      · exact Finset.mem_union_left _ hxSh
      · exact Finset.mem_union_right _ (Finset.mem_sdiff.2 ⟨hx, hxSh⟩)
    calc #(S_z1 ∩ S_z2) ≤ #(Sh ∪ Rem) := Finset.card_le_card hsub
      _ ≤ #Sh + #Rem := Finset.card_union_le _ _
  exact le_trans hcu (Nat.add_le_add hSh_le hRem_le)

private lemma card_sum4_arith {n c2 c3 c4 L U Alive Dead R4 S4 S2 : ℕ}
    (hn2 : 2 ≤ n) (hLU : L + U = n * (n - 1)) (hLD : Alive + Dead = L)
    (hS2 : S2 ≤ (n - 2) * L + Alive + 3 * U)
    (hbon : 2 * n * n * (n - 1) ≤ 6 * R4 + S2)
    (h4A : R4 + c4 ≤ S4)
    (hch2 : 2 * c2 = n * (n - 1))
    (hch3 : 6 * c3 = n * (n - 1) * (n - 2)) :
    6 * (n + c2 + c3 + c4) + (n - 1) * U + Dead ≤ 6 * S4 + 6 * n + 3 * U := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
  simp only [Nat.add_sub_cancel] at hLU hS2 hbon hch2 hch3 ⊢
  have h1 : m + 2 - 1 = m + 1 := by omega
  rw [h1] at hLU hbon hch2 hch3 ⊢
  nlinarith

private lemma even_card_of_swap_inv {N : ℕ} [NeZero N] (S : Finset (ZMod N × ZMod N))
    (hinv : ∀ p ∈ S, p.swap ∈ S ∧ p.swap ≠ p) : Even #S := by
  classical
  let S1 := S.filter fun p => p.1.val < p.2.val
  let S2 := S.filter fun p => p.2.val < p.1.val
  have hdj : Disjoint S1 S2 := by
    rw [Finset.disjoint_left]
    intro p hp1 hp2
    have h1 := (Finset.mem_filter.1 hp1).2
    have h2 := (Finset.mem_filter.1 hp2).2
    omega
  have hcov : S1 ∪ S2 = S := by
    ext p
    simp only [Finset.mem_union, Finset.mem_filter, S1, S2]
    constructor
    · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
    · intro hp
      have hne : p.1 ≠ p.2 := fun heq => (hinv p hp).2 (Prod.ext heq.symm heq)
      have hvne : p.1.val ≠ p.2.val := fun hv => hne (ZMod.val_injective N hv)
      rcases lt_or_gt_of_ne hvne with hlt | hgt
      · exact Or.inl ⟨hp, hlt⟩
      · exact Or.inr ⟨hp, hgt⟩
  have heq : S2 = S1.image Prod.swap := by
    ext ⟨a, b⟩
    simp only [Finset.mem_filter, Finset.mem_image, S1, S2]
    constructor
    · rintro ⟨hab, hlt⟩
      exact ⟨(b, a), ⟨(hinv (a, b) hab).1, hlt⟩, rfl⟩
    · rintro ⟨⟨x, y⟩, ⟨⟨hxy, hlt⟩, hsw⟩⟩
      rcases Prod.mk.inj hsw with ⟨rfl, rfl⟩
      exact ⟨(hinv (x, y) hxy).1, hlt⟩
  have hcard : #S2 = #S1 := by
    rw [heq, Finset.card_image_of_injective S1 Prod.swap_injective]
  refine ⟨#S1, ?_⟩
  rw [← hcov, Finset.card_union_of_disjoint hdj, hcard]

/-- Main `{S_z}`-only Dawson–Sankoff Bound 2 for `4A` (subtraction-free in `ℕ`). -/
private lemma card_sum4_bound {N : ℕ} (hodd : N % 2 = 1) {A : Finset (ZMod N)}
    (hv : IsValidMod A) (hn2 : 2 ≤ #A) :
    6 * (#A + (#A).choose 2 + (#A).choose 3 + (#A).choose 4) +
      (#A - 1) * #(A.offDiag.filter fun p => ¬ ∃ u ∈ A, ∃ v ∈ A, 2 * (p.1 - p.2) = u - v) +
      #(A.offDiag.filter fun p =>
        (∃ u ∈ A, ∃ v ∈ A, 2 * (p.1 - p.2) = u - v) ∧
        ¬ ∃ c0 ∈ A, ∃ a0 ∈ A, 2 * (p.1 - p.2) = c0 - a0 ∧
          ∃ d ∈ A, ∃ b ∈ A, 2 * (c0 - a0) = d - b ∧ b ≠ c0 ∧ d ≠ a0) ≤
      6 * #(A + A + A + A) + 6 * #A +
      3 * #(A.offDiag.filter fun p => ¬ ∃ u ∈ A, ∃ v ∈ A, 2 * (p.1 - p.2) = u - v) := by
  classical
  let S : ZMod N → Finset (ZMod N) := fun z => (A.powersetCard 2).image (fun P => 2 * z + ∑ x ∈ P, x)
  let R4 := A.biUnion S
  let S4 := (A.powersetCard 4).image (fun P => ∑ x ∈ P, x)
  have hScard : ∀ z ∈ A, #(S z) = (#A).choose 2 := fun z _ => by
    rw [Finset.card_image_of_injOn]
    · exact Finset.card_powersetCard 2 A
    · intro P hP Q hQ heq
      exact subset_sum_inj hv 2 hP hQ (by linear_combination heq)
  have hS1 : 4 * ∑ z ∈ A, #(S z) = 2 * #A * #A * (#A - 1) := by
    rw [Finset.sum_congr rfl hScard, Finset.sum_const, smul_eq_mul]
    have hch2 : 2 * (#A).choose 2 = #A * (#A - 1) := by
      rw [Nat.choose_two_right, Nat.mul_div_cancel']
      exact (Nat.even_mul_pred_self #A).two_dvd
    calc 4 * (#A * (#A).choose 2) = 2 * #A * (2 * (#A).choose 2) := by ring
      _ = 2 * #A * (#A * (#A - 1)) := by rw [hch2]
      _ = 2 * #A * #A * (#A - 1) := by ring
  let P_L : ZMod N × ZMod N → Prop := fun p => ∃ u ∈ A, ∃ v ∈ A, 2 * (p.1 - p.2) = u - v
  let P_Good : ZMod N × ZMod N → Prop := fun p =>
    ∃ c0 ∈ A, ∃ a0 ∈ A, 2 * (p.1 - p.2) = c0 - a0 ∧
      ∃ d ∈ A, ∃ b ∈ A, 2 * (c0 - a0) = d - b ∧ b ≠ c0 ∧ d ≠ a0
  let L_ord := A.offDiag.filter P_L
  let U_ord := A.offDiag.filter (fun p => ¬ P_L p)
  let Dead_ord := A.offDiag.filter (fun p => P_L p ∧ ¬ P_Good p)
  let Alive_ord := A.offDiag.filter (fun p => P_L p ∧ P_Good p)
  have hLU : #L_ord + #U_ord = #A * (#A - 1) := by
    have h1 := Finset.card_filter_add_card_filter_not (s := A.offDiag) P_L
    change #L_ord + #U_ord = #A.offDiag at h1
    have h2 := Finset.offDiag_card (s := A)
    have h3 : #A * #A - #A = #A * (#A - 1) := by
      cases hn : #A with
      | zero => simp
      | succ k => simp [Nat.mul_succ]
    omega
  have hLD : #Alive_ord + #Dead_ord = #L_ord := by
    have h1 := Finset.card_filter_add_card_filter_not (s := L_ord) P_Good
    have e1 : L_ord.filter P_Good = Alive_ord := by
      ext p; simp [L_ord, Alive_ord, and_assoc]
    have e2 : L_ord.filter (fun p => ¬ P_Good p) = Dead_ord := by
      ext p; simp [L_ord, Dead_ord, and_assoc]
    rw [e1, e2] at h1; exact h1
  have hS2_le : ∑ p ∈ A.offDiag, #(S p.1 ∩ S p.2) ≤
      (#A - 2) * #L_ord + #Alive_ord + 3 * #U_ord := by
    have hpt : ∀ p ∈ A.offDiag, #(S p.1 ∩ S p.2) ≤
        (if P_L p then #A - 2 else 0) + (if P_L p ∧ P_Good p then 1 else 0) +
        (if ¬ P_L p then 3 else 0) := by
      intro p hp
      rcases Finset.mem_offDiag.1 hp with ⟨hp1, hp2, hne⟩
      by_cases hL : P_L p
      · have h := card_inter_S_le_of_L hodd hv hp1 hp2 hne hL
        by_cases hG : P_Good p
        · rw [if_pos hG] at h
          rw [if_pos hL, if_pos ⟨hL, hG⟩, if_neg (not_not.2 hL), add_zero]
          exact h
        · rw [if_neg hG, add_zero] at h
          rw [if_pos hL, if_neg (fun h' => hG h'.2), if_neg (not_not.2 hL), add_zero, add_zero]
          exact h
      · have h := card_inter_S_le_of_U hodd hv hp1 hp2 hne hL
        rw [if_neg hL, if_neg (fun h' => hL h'.1), if_pos hL, zero_add, zero_add]
        exact h
    calc ∑ p ∈ A.offDiag, #(S p.1 ∩ S p.2)
        ≤ ∑ p ∈ A.offDiag, ((if P_L p then #A - 2 else 0) +
            (if P_L p ∧ P_Good p then 1 else 0) + (if ¬ P_L p then 3 else 0)) :=
          Finset.sum_le_sum hpt
      _ = (#A - 2) * #L_ord + #Alive_ord + 3 * #U_ord := by
          rw [Finset.sum_add_distrib, Finset.sum_add_distrib,
            ← Finset.sum_filter, ← Finset.sum_filter, ← Finset.sum_filter]
          simp [L_ord, Alive_ord, U_ord, smul_eq_mul, mul_comm]
  have hbon := bonferroni_k4 A S
  rw [hS1] at hbon
  -- Disjointness of R4 and S4
  have hdj : Disjoint R4 S4 := by
    rw [Finset.disjoint_left]
    intro g hg1 hg2
    rcases Finset.mem_biUnion.1 hg1 with ⟨z, hz, hgS⟩
    rcases Finset.mem_image.1 hgS with ⟨P, hP, rfl⟩
    rcases Finset.mem_image.1 hg2 with ⟨Q, hQ, hQsum⟩
    rw [Finset.mem_powersetCard] at hP hQ
    let M : Multiset (ZMod N) := z ::ₘ z ::ₘ P.val
    have hMA : ∀ x ∈ M, x ∈ A := by
      intro x hx; simp [M] at hx
      rcases hx with rfl | hx; exact hz; exact hP.1 hx
    have hmeq := multiset_eq_of_valid hv M hMA Q hQ.1
      (by simp [M, hP.2, hQ.2])
      (by simp [M]; linear_combination -hQsum)
    have hcnt : M.count z = Q.val.count z := by rw [hmeq]
    have h1 : 2 ≤ M.count z := by simp [M]
    have h2 : Q.val.count z ≤ 1 := Multiset.nodup_iff_count_le_one.1 Q.nodup z
    omega
  have hsub : R4 ∪ S4 ⊆ A + A + A + A := by
    intro g hg
    rcases Finset.mem_union.1 hg with hg | hg
    · rcases Finset.mem_biUnion.1 hg with ⟨z, hz, hgS⟩
      rcases Finset.mem_image.1 hgS with ⟨P, hP, rfl⟩
      rw [Finset.mem_powersetCard] at hP
      obtain ⟨a, haP⟩ := Finset.card_pos.1 (by omega : 0 < #P)
      obtain ⟨b, hba, hPeq⟩ := pair_eq_of_mem_of_card_two hP.2 haP
      rw [hPeq, Finset.sum_pair hba.symm]
      have hzz : z + z ∈ A + A := Finset.mem_add.2 ⟨z, hz, z, hz, rfl⟩
      have hzza : (z + z) + a ∈ A + A + A :=
        Finset.mem_add.2 ⟨z + z, hzz, a, hP.1 (by rw [hPeq]; simp), rfl⟩
      exact Finset.mem_add.2 ⟨(z + z) + a, hzza, b, hP.1 (by rw [hPeq]; simp), by ring⟩
    · rcases Finset.mem_image.1 hg with ⟨Q, hQ, rfl⟩
      rw [Finset.mem_powersetCard] at hQ
      obtain ⟨a, haQ⟩ := Finset.card_pos.1 (by omega : 0 < #Q)
      have hc1 : #(Q.erase a) = 3 := by rw [Finset.card_erase_of_mem haQ, hQ.2]
      obtain ⟨b, hbQ1⟩ := Finset.card_pos.1 (by omega : 0 < #(Q.erase a))
      have hc2 : #((Q.erase a).erase b) = 2 := by rw [Finset.card_erase_of_mem hbQ1, hc1]
      obtain ⟨c, hcQ2⟩ := Finset.card_pos.1 (by omega : 0 < #((Q.erase a).erase b))
      obtain ⟨d, hdc, hQ2eq⟩ := pair_eq_of_mem_of_card_two hc2 hcQ2
      have hQ1eq : Q.erase a = insert b {c, d} := by rw [← hQ2eq, Finset.insert_erase hbQ1]
      have hQeq : Q = insert a (insert b {c, d}) := by rw [← hQ1eq, Finset.insert_erase haQ]
      have hb_not : b ∉ ({c, d} : Finset (ZMod N)) := by
        rw [← hQ2eq]; exact Finset.notMem_erase b (Q.erase a)
      have ha_not : a ∉ insert b ({c, d} : Finset (ZMod N)) := by
        rw [← hQ1eq]; exact Finset.notMem_erase a Q
      rw [hQeq, Finset.sum_insert ha_not, Finset.sum_insert hb_not, Finset.sum_pair hdc.symm]
      have haA : a ∈ A := hQ.1 haQ
      have hbA : b ∈ A := hQ.1 (Finset.mem_erase.1 hbQ1).2
      have hcA : c ∈ A := hQ.1 (Finset.mem_erase.1 (Finset.mem_erase.1 hcQ2).2).2
      have hdA : d ∈ A := hQ.1 (Finset.mem_erase.1 (Finset.mem_erase.1 (by rw [hQ2eq]; simp)).2).2
      have hab : a + b ∈ A + A := Finset.mem_add.2 ⟨a, haA, b, hbA, rfl⟩
      have habc : (a + b) + c ∈ A + A + A := Finset.mem_add.2 ⟨a + b, hab, c, hcA, rfl⟩
      exact Finset.mem_add.2 ⟨(a + b) + c, habc, d, hdA, by ring⟩
  have hS4card : #S4 = (#A).choose 4 := card_powersetCard_sum hv 4
  have h4A : #R4 + (#A).choose 4 ≤ #(A + A + A + A) := by
    rw [← hS4card, ← Finset.card_union_of_disjoint hdj]
    exact Finset.card_le_card hsub
  have hch2 : 2 * (#A).choose 2 = #A * (#A - 1) := by
    rw [Nat.choose_two_right, Nat.mul_div_cancel']
    exact (Nat.even_mul_pred_self #A).two_dvd
  have hch3 : 6 * (#A).choose 3 = #A * (#A - 1) * (#A - 2) := by
    obtain ⟨m, hm⟩ : ∃ m, #A = m + 2 := ⟨#A - 2, by omega⟩
    rw [hm]
    have h3 := Nat.descFactorial_eq_factorial_mul_choose (m + 2) 3
    simp only [Nat.descFactorial_succ, Nat.descFactorial_zero, Nat.factorial] at h3
    simp only [Nat.add_sub_cancel] at h3 ⊢
    have h1 : m + 2 - 1 = m + 1 := by omega
    rw [h1, Nat.sub_zero] at h3
    rw [h1]
    nlinarith
  exact card_sum4_arith hn2 hLU hLD hS2_le hbon h4A hch2 hch3

private lemma bound_n7_of_U_ord_ge_8 {N : ℕ} (hodd : N % 2 = 1) {A : Finset (ZMod N)}
    (hv : IsValidMod A) (hn : #A = 7)
    (hU : 8 ≤ #(A.offDiag.filter fun p => ¬ ∃ u ∈ A, ∃ v ∈ A, 2 * (p.1 - p.2) = u - v)) :
    2 ^ 7 ≤ N + 1 := by
  have h1 := self_multiset_repr A
  have h2 := add_multiset_repr h1 h1
  have h3 := add_multiset_repr h2 h1
  have h4 := add_multiset_repr h3 h1
  have hc := complement_inter_le hodd hv (by omega : 4 + 3 = #A) h4 h3
  have hs3 := card_sum3_bound hodd hv
  have hs4 := card_sum4_bound hodd hv (by omega)
  have h72 : Nat.choose 7 2 = 21 := by decide
  have h73 : Nat.choose 7 3 = 35 := by decide
  have h74 : Nat.choose 7 4 = 35 := by decide
  rw [hn, h74] at hc
  rw [hn, h72, h73] at hs3
  rw [hn, h72, h73, h74] at hs4
  omega

private lemma card_sum4_of_U_ord_ge_n {N : ℕ} (hodd : N % 2 = 1) {A : Finset (ZMod N)}
    (hv : IsValidMod A) (hn : 9 ≤ #A)
    (hU : #A ≤ #(A.offDiag.filter fun p => ¬ ∃ u ∈ A, ∃ v ∈ A, 2 * (p.1 - p.2) = u - v)) :
    ∑ j ∈ Finset.Icc 1 4, (#A).choose j ≤ #(A + A + A + A) := by
  have hs4 := card_sum4_bound hodd hv (by omega)
  have hsum : ∑ j ∈ Finset.Icc 1 4, (#A).choose j =
      #A + (#A).choose 2 + (#A).choose 3 + (#A).choose 4 := by
    have hIcc : Finset.Icc 1 4 = {1, 2, 3, 4} := by decide
    rw [hIcc]
    simp [Finset.sum_insert, Nat.choose_one_right]
    ring
  rw [hsum]
  set Uo := #(A.offDiag.filter fun p => ¬ ∃ u ∈ A, ∃ v ∈ A, 2 * (p.1 - p.2) = u - v)
  have hUo_even : Even Uo := by
    have : NeZero N := ⟨by omega⟩
    apply even_card_of_swap_inv
    rintro ⟨a, b⟩ hp
    rcases Finset.mem_filter.1 hp with ⟨hpO, hUa⟩
    rcases Finset.mem_offDiag.1 hpO with ⟨h1, h2, hne⟩
    refine ⟨Finset.mem_filter.2 ⟨Finset.mem_offDiag.2 ⟨h2, h1, hne.symm⟩, ?_⟩, ?_⟩
    · rintro ⟨u, hu, v, hv', heq⟩
      exact hUa ⟨v, hv', u, hu, by dsimp [Prod.swap] at heq; linear_combination -heq⟩
    · intro h
      exact hne (Prod.mk.inj h).1.symm
  rcases hUo_even with ⟨U, hUe⟩
  have hsplit : (#A - 1) * Uo = (#A - 4) * Uo + 3 * Uo := by
    have h1 : #A - 1 = (#A - 4) + 3 := by omega
    rw [h1, add_mul]
  rw [hsplit] at hs4
  have h6 : 6 * #A ≤ (#A - 4) * Uo + 4 := by
    by_cases h9 : #A = 9
    · rw [h9] at hU ⊢
      have : 5 ≤ U := by omega
      omega
    · have h10 : 10 ≤ #A := by omega
      have h6le : 6 ≤ #A - 4 := by omega
      have hmul : 6 * #A ≤ (#A - 4) * Uo := Nat.mul_le_mul h6le hU
      omega
  omega

/-! ### Section 5: `L`-Triangle, `L`-Clique Classification, and `U = 0 ⇒ 2^n ≤ N + 1` -/

private lemma eps_cancel {N : ℕ} {ε x y : ZMod N} (hε : ε = 1 ∨ ε = -1)
    (h : ε * x = ε * y) : x = y := by
  rcases hε with rfl | rfl
  · simpa using h
  · linear_combination -h

private lemma mul_two_eps_cancel {N : ℕ} (hodd : N % 2 = 1) {ε x y : ZMod N}
    (hε : ε = 1 ∨ ε = -1) (h : 2 * ε * x = 2 * ε * y) : x = y := by
  apply eps_cancel hε
  apply mul_two_cancel hodd
  linear_combination h

private lemma isLEdge_symm {N : ℕ} {A : Finset (ZMod N)} {x y : ZMod N}
    (h : ∃ u ∈ A, ∃ v ∈ A, 2 * (x - y) = u - v) :
    ∃ u ∈ A, ∃ v ∈ A, 2 * (y - x) = u - v := by
  rcases h with ⟨u, hu, v, hv, heq⟩
  exact ⟨v, hv, u, hu, by linear_combination -heq⟩

private lemma isLEdge_eps {N : ℕ} {A : Finset (ZMod N)} {ε x y : ZMod N}
    (hε : ε = 1 ∨ ε = -1) (h : ∃ u ∈ A, ∃ v ∈ A, 2 * (x - y) = u - v) :
    ∃ u ∈ A, ∃ v ∈ A, 2 * ε * (x - y) = u - v := by
  rcases h with ⟨u, hu, v, hv, heq⟩
  rcases hε with rfl | rfl
  · exact ⟨u, hu, v, hv, by linear_combination heq⟩
  · exact ⟨v, hv, u, hu, by linear_combination -heq⟩

/-- The exact 8-way classification of an `L`-triangle `{x, y, w}` with respect to a fixed
edge representation `2 * ε * (x - y) = ex - ey`. -/
private lemma L_triangle_outcomes {N : ℕ} (hodd : N % 2 = 1) {A : Finset (ZMod N)}
    (hv : IsValidMod A) {ε : ZMod N} (hε : ε = 1 ∨ ε = -1)
    {x y w ex ey ux vx uy vy : ZMod N}
    (hx : x ∈ A) (hy : y ∈ A) (hw : w ∈ A)
    (hex : ex ∈ A) (hey : ey ∈ A) (hux : ux ∈ A) (hvx : vx ∈ A) (huy : uy ∈ A) (hvy : vy ∈ A)
    (hxy : x ≠ y) (hxw : x ≠ w) (hyw : y ≠ w)
    (hexy : 2 * ε * (x - y) = ex - ey)
    (hewx : 2 * ε * (w - x) = ux - vx)
    (hewy : 2 * ε * (w - y) = uy - vy) :
    (ux = ex + 2 * ε * (w - x) ∧ uy = ex + 2 * ε * (w - x)) ∨
    (ux = ey ∧ uy = ex) ∨
    (ux = ex ∧ uy = ey) ∨
    (ux = ey + 2 * ε * (w - x) ∧ uy = ex + 2 * ε * (w - y)) ∨
    (ux = ey + 2 * ε * (w - x) ∧ uy = ey + 2 * ε * (w - x) + 2 * ε * (w - y)) ∨
    (ux = ey - 2 * ε * (w - y) ∧ uy = ey) ∨
    (ux = ex ∧ uy = ex - 2 * ε * (w - x)) ∨
    (ux = ex + 2 * ε * (w - y) + 2 * ε * (w - x) ∧ uy = ex + 2 * ε * (w - y)) := by
  classical
  have hsum : ux + vy + ex = vx + uy + ey := by linear_combination -(hewx - hewy + hexy)
  have hux_vx : ux ≠ vx := fun h => hxw.symm (mul_two_eps_cancel hodd hε (by linear_combination hewx + h))
  have huy_vy : uy ≠ vy := fun h => hyw.symm (mul_two_eps_cancel hodd hε (by linear_combination hewy + h))
  have hex_ey : ex ≠ ey := fun h => hxy (mul_two_eps_cancel hodd hε (by linear_combination hexy + h))
  -- Check whether {ux, vy, ex} are pairwise distinct
  by_cases hL : ux ≠ vy ∧ ux ≠ ex ∧ vy ≠ ex
  · -- LHS is a 3-finset, so multiset_eq_of_valid forces {vx, uy, ey} = {ux, vy, ex}!
    let Q : Finset (ZMod N) := {ux, vy, ex}
    let P : Multiset (ZMod N) := {vx, uy, ey}
    have hP : ∀ z ∈ P, z ∈ A := by
      intro z hz; simp [P] at hz; rcases hz with rfl | rfl | rfl <;> assumption
    have hQ : Q ⊆ A := by
      intro z hz; simp [Q] at hz; rcases hz with rfl | rfl | rfl <;> assumption
    have hQcard : #Q = 3 := by simp [Q, Finset.card_insert_of_notMem, hL.1, hL.2.1, hL.2.2]
    have hQsum : ∑ z ∈ Q, z = ux + vy + ex := by
      simp [Q, Finset.sum_insert, hL.1, hL.2.1, hL.2.2]; ring
    have hmeq := multiset_eq_of_valid hv P hP Q hQ (by rw [hQcard]; simp [P])
      (by rw [hQsum]; simp [P]; linear_combination -hsum)
    have hvx_mem : vx ∈ ({ux, vy, ex} : Finset (ZMod N)) := by
      have : vx ∈ Q.val := by rw [← hmeq]; simp [P]
      exact this
    have huy_mem : uy ∈ ({ux, vy, ex} : Finset (ZMod N)) := by
      have : uy ∈ Q.val := by rw [← hmeq]; simp [P]
      exact this
    have hey_mem : ey ∈ ({ux, vy, ex} : Finset (ZMod N)) := by
      have : ey ∈ Q.val := by rw [← hmeq]; simp [P]
      exact this
    simp only [Finset.mem_insert, Finset.mem_singleton] at hvx_mem huy_mem hey_mem
    have hvx2 : vx = vy ∨ vx = ex := hvx_mem.resolve_left hux_vx.symm
    have huy2 : uy = ux ∨ uy = ex := by
      rcases huy_mem with h | h | h
      · exact Or.inl h
      · exact absurd h huy_vy
      · exact Or.inr h
    have hey2 : ey = ux ∨ ey = vy := by
      rcases hey_mem with h | h | h
      · exact Or.inl h
      · exact Or.inr h
      · exact absurd h hex_ey.symm
    rcases hvx2 with hvx_eq | hvx_eq
    · -- vx = vy: since P has count 1 at vy, ey ≠ vy, so ey = ux, uy = ex!
      rcases hey2 with hey_eq | hey_eq
      · right; left
        exact ⟨hey_eq.symm, by linear_combination -hsum - hvx_eq - hey_eq⟩
      · exfalso
        have hcnt : P.count vy = Q.val.count vy := by rw [hmeq]
        have h1 : 2 ≤ P.count vy := by
          simp only [P, hvx_eq, hey_eq, Multiset.insert_eq_cons, Multiset.count_cons, Multiset.count_singleton]
          split_ifs <;> omega
        have h2 : Q.val.count vy ≤ 1 := Multiset.nodup_iff_count_le_one.1 Q.nodup vy
        omega
    · -- vx = ex: so uy ≠ ex => uy = ux, and vy = ey!
      rcases huy2 with huy_eq | huy_eq
      · left
        have hux_val : ux = ex + 2 * ε * (w - x) := by linear_combination -hewx + hvx_eq
        exact ⟨hux_val, by rw [huy_eq, hux_val]⟩
      · exfalso
        have hcnt : P.count ex = Q.val.count ex := by rw [hmeq]
        have h1 : 2 ≤ P.count ex := by
          simp only [P, hvx_eq, huy_eq, Multiset.insert_eq_cons, Multiset.count_cons, Multiset.count_singleton]
          split_ifs <;> omega
        have h2 : Q.val.count ex ≤ 1 := Multiset.nodup_iff_count_le_one.1 Q.nodup ex
        omega
  · -- LHS has a duplicate; so RHS must ALSO have a duplicate (by no_two_plus_one_eq_three)!
    have hR : vx = uy ∨ vx = ey ∨ uy = ey := by
      by_contra hR
      push Not at hR
      have hL' : ux = vy ∨ ux = ex ∨ vy = ex := by tauto
      rcases hL' with h | h | h
      · exact no_two_plus_one_eq_three hv hux hex hvx huy hey hR.1 hR.2.1 hR.2.2
          (by linear_combination hsum + h)
      · exact no_two_plus_one_eq_three hv hux hvy hvx huy hey hR.1 hR.2.1 hR.2.2
          (by linear_combination hsum + h)
      · exact no_two_plus_one_eq_three hv hvy hux hvx huy hey hR.1 hR.2.1 hR.2.2
          (by linear_combination hsum + h)
    have hL' : ux = vy ∨ ux = ex ∨ vy = ex := by tauto
    rcases hL' with h1 | h1 | h1 <;> rcases hR with h2 | h2 | h2
    · -- ux = vy ∧ vx = uy => 2*(w-x) = 2*(y-w) => x + y = 2w (3-AP)
      exfalso
      have h3 : x + y = 2 * w := by
        have := mul_two_eps_cancel hodd hε (by linear_combination hewx + hewy + h1 - h2 :
          2 * ε * (2 * w) = 2 * ε * (x + y))
        exact this.symm
      exact hxy (by have := no_3ap_of_valid_odd hodd hv hx hy hw h3; rw [this.1, this.2])
    · -- ux = vy ∧ vx = ey (B3)
      right; right; right; right; left
      have hux_val : ux = ey + 2 * ε * (w - x) := by linear_combination -hewx + h2
      exact ⟨hux_val, by linear_combination -hewy - h1 + hux_val⟩
    · -- ux = vy ∧ uy = ey (B4)
      right; right; right; right; right; left
      exact ⟨by linear_combination h1 + hewy + h2, h2⟩
    · -- ux = ex ∧ vx = uy (B5)
      right; right; right; right; right; right; left
      exact ⟨h1, by linear_combination -h2 + hewx + h1⟩
    · -- ux = ex ∧ vx = ey => 2*(w-x) = 2*(x-y) => w + y = 2x (3-AP)
      exfalso
      have h3 : w + y = 2 * x := by
        have := mul_two_eps_cancel hodd hε (by linear_combination hewx - hexy + h1 - h2 :
          2 * ε * (w + y) = 2 * ε * (2 * x))
        exact this
      exact hyw.symm (by have := no_3ap_of_valid_odd hodd hv hw hy hx h3; rw [this.1, this.2])
    · -- ux = ex ∧ uy = ey (B1)
      right; right; left
      exact ⟨h1, h2⟩
    · -- vy = ex ∧ vx = uy (B6)
      right; right; right; right; right; right; right
      have huy_val : uy = ex + 2 * ε * (w - y) := by linear_combination -hewy + h1
      exact ⟨by linear_combination -hewx + h2 + huy_val, huy_val⟩
    · -- vy = ex ∧ vx = ey (B2)
      right; right; right; left
      exact ⟨by linear_combination -hewx + h2, by linear_combination -hewy + h1⟩
    · -- vy = ex ∧ uy = ey => 2*(w-y) = 2*(y-x) => w + x = 2y (3-AP)
      exfalso
      have h3 : w + x = 2 * y := by
        have := mul_two_eps_cancel hodd hε (by linear_combination hewy + hexy - h1 + h2 :
          2 * ε * (w + x) = 2 * ε * (2 * y))
        exact this
      exact hxw.symm (by have := no_3ap_of_valid_odd hodd hv hw hx hy h3; rw [this.1, this.2])

/-- Extending a vertex-induced `L`-clique `W` (`#W ≥ 3`) by one `L`-common neighbor `w ∈ A \ W`:
either `w` joins the vertex-induced clique or `w` is a Type-1 outlier for ALL of `W`. -/
private lemma L_clique_extend_vertex {N : ℕ} (hodd : N % 2 = 1) {A W : Finset (ZMod N)}
    (hv : IsValidMod A) (hWA : W ⊆ A) (hW3 : 3 ≤ #W)
    {ε C : ZMod N} (hε : ε = 1 ∨ ε = -1)
    (hV : ∀ x ∈ W, 2 * ε * x + C ∈ A)
    {w : ZMod N} (hwA : w ∈ A) (hwW : w ∉ W)
    (hwL : ∀ x ∈ W, ∃ u ∈ A, ∃ v ∈ A, 2 * (w - x) = u - v) :
    2 * ε * w + C ∈ A ∨ ∀ x ∈ W, 4 * ε * x + C - 2 * ε * w ∈ A := by
  classical
  -- Helper: given distinct x, y ∈ W with witnesses 2*ε*(w-x) = ux - vx, 2*ε*(w-y) = uy - vy,
  -- classify ux - C and uy - C.
  have pair_cases : ∀ {x y ux vx uy vy : ZMod N}, x ∈ W → y ∈ W → x ≠ y →
      ux ∈ A → vx ∈ A → uy ∈ A → vy ∈ A →
      2 * ε * (w - x) = ux - vx → 2 * ε * (w - y) = uy - vy →
      (ux = 2 * ε * w + C ∧ uy = 2 * ε * w + C) ∨
      (ux = 2 * ε * y + C ∧ uy = 2 * ε * x + C) ∨
      (ux = 2 * ε * x + C ∧ uy = 2 * ε * y + C) ∨
      (ux = 2 * ε * (w - x + y) + C ∧ uy = 2 * ε * (w - y + x) + C) ∨
      (ux = 2 * ε * (w - x + y) + C ∧ uy = 2 * ε * (2 * w - x) + C) ∨
      (ux = 2 * ε * (2 * y - w) + C ∧ uy = 2 * ε * y + C) ∨
      (ux = 2 * ε * x + C ∧ uy = 2 * ε * (2 * x - w) + C) ∨
      (ux = 2 * ε * (2 * w - y) + C ∧ uy = 2 * ε * (w - y + x) + C) := by
    intro x y ux vx uy vy hx hy hxy hux hvx huy hvy hewx hewy
    have hxw : x ≠ w := fun h => hwW (h ▸ hx)
    have hyw : y ≠ w := fun h => hwW (h ▸ hy)
    have htri := L_triangle_outcomes hodd hv hε (hWA hx) (hWA hy) hwA
      (hV x hx) (hV y hy) hux hvx huy hvy hxy hxw hyw (by ring) hewx hewy
    rcases htri with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
    · left; exact ⟨by linear_combination h1, by linear_combination h2⟩
    · right; left; exact ⟨h1, h2⟩
    · right; right; left; exact ⟨h1, h2⟩
    · right; right; right; left; exact ⟨by linear_combination h1, by linear_combination h2⟩
    · right; right; right; right; left; exact ⟨by linear_combination h1, by linear_combination h2⟩
    · right; right; right; right; right; left; exact ⟨by linear_combination h1, h2⟩
    · right; right; right; right; right; right; left; exact ⟨h1, by linear_combination h2⟩
    · right; right; right; right; right; right; right; exact ⟨by linear_combination h1, by linear_combination h2⟩
  -- Helper: if ∃ x ∈ W with ux = 2*ε*w + C, then 2*ε*w + C ∈ A directly!
  -- First pick 3 distinct elements a, b, c ∈ W
  obtain ⟨a, haW⟩ := Finset.card_pos.1 (by omega : 0 < #W)
  have hW2 : 2 ≤ #(W.erase a) := by rw [Finset.card_erase_of_mem haW]; omega
  obtain ⟨b, hbWa, c, hcWa, hbc⟩ := Finset.one_lt_card.1 (by omega : 1 < #(W.erase a))
  have hbW : b ∈ W := (Finset.mem_erase.1 hbWa).2
  have hcW : c ∈ W := (Finset.mem_erase.1 hcWa).2
  have hab : a ≠ b := (Finset.mem_erase.1 hbWa).1.symm
  have hac : a ≠ c := (Finset.mem_erase.1 hcWa).1.symm
  have haw : a ≠ w := fun h => hwW (h ▸ haW)
  have hbw : b ≠ w := fun h => hwW (h ▸ hbW)
  have hcw : c ≠ w := fun h => hwW (h ▸ hcW)
  rcases isLEdge_eps hε (hwL a haW) with ⟨ua, hua, va, hva, hewa⟩
  rcases isLEdge_eps hε (hwL b hbW) with ⟨ub, hub, vb, hvb, hewb⟩
  rcases isLEdge_eps hε (hwL c hcW) with ⟨uc, huc, vc, hvc, hewc⟩
  -- Shortcut: if any of ua, ub, uc equals 2*ε*w + C, we win immediately!
  by_cases hwin : ua = 2 * ε * w + C ∨ ub = 2 * ε * w + C ∨ uc = 2 * ε * w + C
  · left
    rcases hwin with h | h | h
    · exact h ▸ hua
    · exact h ▸ hub
    · exact h ▸ huc
  push Not at hwin
  rcases hwin with ⟨hua_ne_w, hub_ne_w, huc_ne_w⟩
  -- Helper to kill equalities of the form 2*ε*(...) = 0 among a, b, c, w
  have kill_3ap : ∀ {p q r : ZMod N}, p ∈ A → q ∈ A → r ∈ A → p ≠ q →
      p + q = 2 * r → False := fun hp hq hr hpq heq =>
    hpq (by have := no_3ap_of_valid_odd hodd hv hp hq hr heq; rw [this.1, this.2])
  have kill_sidon : ∀ {p q r s : ZMod N}, p ∈ A → q ∈ A → r ∈ A → s ∈ A →
      r ≠ s → p ≠ r → p ≠ s → p + q = r + s → False := fun hp hq hr hs hrs hpr hps heq => by
    rcases sidon_of_valid hv hp hq hr hs hrs heq with ⟨h1, _⟩ | ⟨h1, _⟩
    · exact hpr h1
    · exact hps h1
  -- Helper: if ua = 2*ε*a + C AND ub = 2*ε*b + C, then EVERY x ∈ W has ux = 2*ε*x + C!
  have finish_outlier : ∀ {p q up vp uq vq : ZMod N}, p ∈ W → q ∈ W → p ≠ q →
      up ∈ A → vp ∈ A → uq ∈ A → vq ∈ A →
      2 * ε * (w - p) = up - vp → 2 * ε * (w - q) = uq - vq →
      up = 2 * ε * p + C → uq = 2 * ε * q + C →
      ∀ x ∈ W, 4 * ε * x + C - 2 * ε * w ∈ A := by
    intro p q up vp uq vq hpW hqW hpq hup hvp huq hvq hewp hewq hup_eq huq_eq x hxW
    by_cases hxp : x = p
    · subst hxp
      have : 4 * ε * x + C - 2 * ε * w = vp := by linear_combination -hewp - hup_eq
      exact this ▸ hvp
    by_cases hxq : x = q
    · subst hxq
      have : 4 * ε * x + C - 2 * ε * w = vq := by linear_combination -hewq - huq_eq
      exact this ▸ hvq
    rcases isLEdge_eps hε (hwL x hxW) with ⟨ux, hux, vx, hvx, hewx⟩
    have hpx := pair_cases hpW hxW (Ne.symm hxp) hup hvp hux hvx hewp hewx
    have hqx := pair_cases hqW hxW (Ne.symm hxq) huq hvq hux hvx hewq hewx
    have hpw : p ≠ w := fun h => hwW (h ▸ hpW)
    have hqw : q ≠ w := fun h => hwW (h ▸ hqW)
    have hxw : x ≠ w := fun h => hwW (h ▸ hxW)
    -- From hpx with up = 2*ε*p + C, only B1 (ux = 2*ε*x+C) or B5 (ux = 2*ε*(2*p-w)+C) survives!
    have hux_p : ux = 2 * ε * x + C ∨ ux = 2 * ε * (2 * p - w) + C := by
      rcases hpx with ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨_, h2⟩ | ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨_, h2⟩ | ⟨h1, _⟩
      · exact absurd (mul_two_eps_cancel hodd hε (by linear_combination h1 - hup_eq)) hpw
      · exact absurd (mul_two_eps_cancel hodd hε (by linear_combination h1 - hup_eq)) (Ne.symm hxp)
      · exact Or.inl h2
      · exfalso; exact kill_3ap hwA (hWA hxW) (hWA hpW) hxw.symm
          (mul_two_eps_cancel hodd hε (by linear_combination hup_eq - h1))
      · exfalso; exact kill_3ap hwA (hWA hxW) (hWA hpW) hxw.symm
          (mul_two_eps_cancel hodd hε (by linear_combination hup_eq - h1))
      · exfalso; exact kill_3ap (hWA hpW) hwA (hWA hxW) hpw
          (mul_two_eps_cancel hodd hε (by linear_combination h1 - hup_eq))
      · exact Or.inr h2
      · exfalso; exact kill_3ap (hWA hpW) (hWA hxW) hwA (Ne.symm hxp)
          (mul_two_eps_cancel hodd hε (by linear_combination h1 - hup_eq))
    have hux_q : ux = 2 * ε * x + C ∨ ux = 2 * ε * (2 * q - w) + C := by
      rcases hqx with ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨_, h2⟩ | ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨_, h2⟩ | ⟨h1, _⟩
      · exact absurd (mul_two_eps_cancel hodd hε (by linear_combination h1 - huq_eq)) hqw
      · exact absurd (mul_two_eps_cancel hodd hε (by linear_combination h1 - huq_eq)) (Ne.symm hxq)
      · exact Or.inl h2
      · exfalso; exact kill_3ap hwA (hWA hxW) (hWA hqW) hxw.symm
          (mul_two_eps_cancel hodd hε (by linear_combination huq_eq - h1))
      · exfalso; exact kill_3ap hwA (hWA hxW) (hWA hqW) hxw.symm
          (mul_two_eps_cancel hodd hε (by linear_combination huq_eq - h1))
      · exfalso; exact kill_3ap (hWA hqW) hwA (hWA hxW) hqw
          (mul_two_eps_cancel hodd hε (by linear_combination h1 - huq_eq))
      · exact Or.inr h2
      · exfalso; exact kill_3ap (hWA hqW) (hWA hxW) hwA (Ne.symm hxq)
          (mul_two_eps_cancel hodd hε (by linear_combination h1 - huq_eq))
    rcases hux_p with h1 | h1
    · have : 4 * ε * x + C - 2 * ε * w = vx := by linear_combination -hewx - h1
      exact this ▸ hvx
    · rcases hux_q with h2 | h2
      · have : 4 * ε * x + C - 2 * ε * w = vx := by linear_combination -hewx - h2
        exact this ▸ hvx
      · exfalso
        have hpq_eq : 2 * p = 2 * q := mul_two_eps_cancel hodd hε (by linear_combination h2 - h1)
        exact hpq (mul_two_cancel hodd hpq_eq)
  -- Helper: if ONE of a, b, c (say p) has up = 2*ε*p + C, then one of the other two ALSO has u = 2*ε*q + C!
  have from_one : ∀ {p q r up vp uq vq ur vr : ZMod N},
      p ∈ W → q ∈ W → r ∈ W → p ≠ q → p ≠ r → q ≠ r →
      up ∈ A → vp ∈ A → uq ∈ A → vq ∈ A → ur ∈ A → vr ∈ A →
      2 * ε * (w - p) = up - vp → 2 * ε * (w - q) = uq - vq → 2 * ε * (w - r) = ur - vr →
      up = 2 * ε * p + C → uq ≠ 2 * ε * w + C → ur ≠ 2 * ε * w + C →
      uq = 2 * ε * q + C ∨ ur = 2 * ε * r + C := by
    intro p q r up vp uq vq ur vr hpW hqW hrW hpq hpr hqr hup hvp huq hvq hur hvr
      hewp hewq hewr hup_eq huq_nw hur_nw
    have hpw : p ≠ w := fun h => hwW (h ▸ hpW)
    have hqw : q ≠ w := fun h => hwW (h ▸ hqW)
    have hrw : r ≠ w := fun h => hwW (h ▸ hrW)
    have hpq_c := pair_cases hpW hqW hpq hup hvp huq hvq hewp hewq
    have hpr_c := pair_cases hpW hrW hpr hup hvp hur hvr hewp hewr
    have hqr_c := pair_cases hqW hrW hqr huq hvq hur hvr hewq hewr
    have huq2 : uq = 2 * ε * q + C ∨ uq = 2 * ε * (2 * p - w) + C := by
      rcases hpq_c with ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨_, h2⟩ | ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨_, h2⟩ | ⟨h1, _⟩
      · exact absurd (mul_two_eps_cancel hodd hε (by linear_combination h1 - hup_eq)) hpw
      · exact absurd (mul_two_eps_cancel hodd hε (by linear_combination h1 - hup_eq)) hpq
      · exact Or.inl h2
      · exfalso; exact kill_3ap hwA (hWA hqW) (hWA hpW) hqw.symm
          (mul_two_eps_cancel hodd hε (by linear_combination hup_eq - h1))
      · exfalso; exact kill_3ap hwA (hWA hqW) (hWA hpW) hqw.symm
          (mul_two_eps_cancel hodd hε (by linear_combination hup_eq - h1))
      · exfalso; exact kill_3ap (hWA hpW) hwA (hWA hqW) hpw
          (mul_two_eps_cancel hodd hε (by linear_combination h1 - hup_eq))
      · exact Or.inr h2
      · exfalso; exact kill_3ap (hWA hpW) (hWA hqW) hwA hpq
          (mul_two_eps_cancel hodd hε (by linear_combination h1 - hup_eq))
    have hur2 : ur = 2 * ε * r + C ∨ ur = 2 * ε * (2 * p - w) + C := by
      rcases hpr_c with ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨_, h2⟩ | ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨_, h2⟩ | ⟨h1, _⟩
      · exact absurd (mul_two_eps_cancel hodd hε (by linear_combination h1 - hup_eq)) hpw
      · exact absurd (mul_two_eps_cancel hodd hε (by linear_combination h1 - hup_eq)) hpr
      · exact Or.inl h2
      · exfalso; exact kill_3ap hwA (hWA hrW) (hWA hpW) hrw.symm
          (mul_two_eps_cancel hodd hε (by linear_combination hup_eq - h1))
      · exfalso; exact kill_3ap hwA (hWA hrW) (hWA hpW) hrw.symm
          (mul_two_eps_cancel hodd hε (by linear_combination hup_eq - h1))
      · exfalso; exact kill_3ap (hWA hpW) hwA (hWA hrW) hpw
          (mul_two_eps_cancel hodd hε (by linear_combination h1 - hup_eq))
      · exact Or.inr h2
      · exfalso; exact kill_3ap (hWA hpW) (hWA hrW) hwA hpr
          (mul_two_eps_cancel hodd hε (by linear_combination h1 - hup_eq))
    rcases huq2 with hq1 | hq1
    · exact Or.inl hq1
    rcases hur2 with hr1 | hr1
    · exact Or.inr hr1
    -- Both uq and ur equal 2*ε*(2*p - w) + C! Check all 8 outcomes of hqr_c!
    exfalso
    rcases hqr_c with ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨h1, h2⟩
    · exact huq_nw h1
    · exact kill_3ap (hWA hrW) hwA (hWA hpW) hrw
        (mul_two_eps_cancel hodd hε (by linear_combination hq1 - h1))
    · exact kill_3ap (hWA hqW) hwA (hWA hpW) hqw
        (mul_two_eps_cancel hodd hε (by linear_combination hq1 - h1))
    · have : 2 * q = 2 * r := mul_two_eps_cancel hodd hε (by linear_combination h1 - h2 + hr1 - hq1)
      exact hqr (mul_two_cancel hodd this)
    · have : r = w := mul_two_eps_cancel hodd hε (by linear_combination hq1 - hr1 - h1 + h2)
      exact hrw this
    · have : 2 * p = 2 * r := mul_two_eps_cancel hodd hε (by linear_combination h1 - hq1)
      exact hpr (mul_two_cancel hodd this)
    · exact kill_3ap (hWA hqW) hwA (hWA hpW) hqw
        (mul_two_eps_cancel hodd hε (by linear_combination hq1 - h1))
    · have : w = q := mul_two_eps_cancel hodd hε (by linear_combination hq1 - hr1 - h1 + h2)
      exact hqw this.symm
  -- Now split on whether ANY of ua, ub, uc equals 2*ε*x + C!
  by_cases ha_out : ua = 2 * ε * a + C
  · right
    rcases from_one haW hbW hcW hab hac hbc hua hva hub hvb huc hvc hewa hewb hewc
      ha_out hub_ne_w huc_ne_w with hb_out | hc_out
    · exact finish_outlier haW hbW hab hua hva hub hvb hewa hewb ha_out hb_out
    · exact finish_outlier haW hcW hac hua hva huc hvc hewa hewc ha_out hc_out
  by_cases hb_out : ub = 2 * ε * b + C
  · right
    rcases from_one hbW haW hcW hab.symm hbc hac hub hvb hua hva huc hvc hewb hewa hewc
      hb_out hua_ne_w huc_ne_w with ha_out' | hc_out
    · exact absurd ha_out' ha_out
    · exact finish_outlier hbW hcW hbc hub hvb huc hvc hewb hewc hb_out hc_out
  by_cases hc_out : uc = 2 * ε * c + C
  · right
    rcases from_one hcW haW hbW hac.symm hbc.symm hab huc hvc hua hva hub hvb hewc hewa hewb
      hc_out hua_ne_w hub_ne_w with ha_out' | hb_out'
    · exact absurd ha_out' ha_out
    · exact absurd hb_out' hb_out
  -- None of a, b, c has u_x = 2*ε*w + C or 2*ε*x + C: ONLY {D2, B2, B3, B6} on (a,b) and (a,c)!
  exfalso
  have hab_c := pair_cases haW hbW hab hua hva hub hvb hewa hewb
  have hac_c := pair_cases haW hcW hac hua hva huc hvc hewa hewc
  have hua_b : ua = 2 * ε * b + C ∨ ua = 2 * ε * (w - a + b) + C ∨ ua = 2 * ε * (2 * w - b) + C := by
    rcases hab_c with ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨_, h2⟩ | ⟨h1, _⟩ | ⟨h1, _⟩
    · exact absurd h1 hua_ne_w
    · exact Or.inl h1
    · exact absurd h1 ha_out
    · exact Or.inr (Or.inl h1)
    · exact Or.inr (Or.inl h1)
    · exact absurd h2 hb_out
    · exact absurd h1 ha_out
    · exact Or.inr (Or.inr h1)
  have hua_c : ua = 2 * ε * c + C ∨ ua = 2 * ε * (w - a + c) + C ∨ ua = 2 * ε * (2 * w - c) + C := by
    rcases hac_c with ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨_, h2⟩ | ⟨h1, _⟩ | ⟨h1, _⟩
    · exact absurd h1 hua_ne_w
    · exact Or.inl h1
    · exact absurd h1 ha_out
    · exact Or.inr (Or.inl h1)
    · exact Or.inr (Or.inl h1)
    · exact absurd h2 hc_out
    · exact absurd h1 ha_out
    · exact Or.inr (Or.inr h1)
  rcases hua_b with h1 | h1 | h1 <;> rcases hua_c with h2 | h2 | h2
  · exact hbc (mul_two_eps_cancel hodd hε (by linear_combination h2 - h1))
  · exact kill_sidon (hWA haW) (hWA hbW) hwA (hWA hcW) hcw.symm haw hac
      (mul_two_eps_cancel hodd hε (by linear_combination h2 - h1))
  · exact kill_3ap (hWA hbW) (hWA hcW) hwA hbc
      (mul_two_eps_cancel hodd hε (by linear_combination h2 - h1))
  · exact kill_sidon (hWA haW) (hWA hcW) hwA (hWA hbW) hbw.symm haw hab
      (mul_two_eps_cancel hodd hε (by linear_combination h1 - h2))
  · exact hbc (mul_two_eps_cancel hodd hε (by linear_combination h2 - h1))
  · exact kill_sidon (hWA hbW) (hWA hcW) hwA (hWA haW) haw.symm hbw hab.symm
      (mul_two_eps_cancel hodd hε (by linear_combination h2 - h1))
  · exact kill_3ap (hWA hbW) (hWA hcW) hwA hbc
      (mul_two_eps_cancel hodd hε (by linear_combination h1 - h2))
  · exact kill_sidon (hWA hbW) (hWA hcW) hwA (hWA haW) haw.symm hbw hab.symm
      (mul_two_eps_cancel hodd hε (by linear_combination h1 - h2))
  · exact hbc (mul_two_eps_cancel hodd hε (by linear_combination h1 - h2))

/-- Every `L`-triangle is either vertex-induced or has a Type-1 outlier. -/
private lemma L_triangle_class {N : ℕ} (hodd : N % 2 = 1) {A : Finset (ZMod N)}
    (hv : IsValidMod A) {x y w : ZMod N} (hx : x ∈ A) (hy : y ∈ A) (hw : w ∈ A)
    (hxy : x ≠ y) (hxw : x ≠ w) (hyw : y ≠ w)
    (hLxy : ∃ u ∈ A, ∃ v ∈ A, 2 * (x - y) = u - v)
    (hLwx : ∃ u ∈ A, ∃ v ∈ A, 2 * (w - x) = u - v)
    (hLwy : ∃ u ∈ A, ∃ v ∈ A, 2 * (w - y) = u - v) :
    (∃ ε : ZMod N, (ε = 1 ∨ ε = -1) ∧ ∃ C : ZMod N,
      2 * ε * x + C ∈ A ∧ 2 * ε * y + C ∈ A ∧ 2 * ε * w + C ∈ A) ∨
    (∃ p q r : ZMod N, ({p, q, r} : Finset (ZMod N)) = {x, y, w} ∧
      p ≠ q ∧ p ≠ r ∧ q ≠ r ∧
      ∃ ε : ZMod N, (ε = 1 ∨ ε = -1) ∧ ∃ C : ZMod N,
        2 * ε * q + C ∈ A ∧ 2 * ε * r + C ∈ A ∧
        4 * ε * q + C - 2 * ε * p ∈ A ∧ 4 * ε * r + C - 2 * ε * p ∈ A) := by
  rcases hLxy with ⟨ex, hex, ey, hey, hexy⟩
  rcases hLwx with ⟨ux, hux, vx, hvx, hewx⟩
  rcases hLwy with ⟨uy, huy, vy, hvy, hewy⟩
  have htri := L_triangle_outcomes hodd hv (Or.inl rfl) hx hy hw hex hey hux hvx huy hvy
    hxy hxw hyw (by linear_combination hexy) (by linear_combination hewx) (by linear_combination hewy)
  rcases htri with ⟨h1, _⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
  · -- D1: vertex-induced ε = 1, C = ex - 2*x
    left; refine ⟨1, Or.inl rfl, ex - 2 * x, ?_, ?_, ?_⟩
    · exact (by ring : ex = 2 * 1 * x + (ex - 2 * x)) ▸ hex
    · exact (by linear_combination hexy : ey = 2 * 1 * y + (ex - 2 * x)) ▸ hey
    · exact (by linear_combination h1 : ux = 2 * 1 * w + (ex - 2 * x)) ▸ hux
  · -- D2: vertex-induced ε = -1, C = ey + 2*x
    left; refine ⟨-1, Or.inr rfl, ey + 2 * x, ?_, ?_, ?_⟩
    · exact (by ring : ey = 2 * (-1) * x + (ey + 2 * x)) ▸ hey
    · exact (by linear_combination -hexy : ex = 2 * (-1) * y + (ey + 2 * x)) ▸ hex
    · exact (by linear_combination hewx + h1 : vx = 2 * (-1) * w + (ey + 2 * x)) ▸ hvx
  · -- B1: outlier w, ε = 1, C = ex - 2*x
    right; refine ⟨w, x, y, by ext z; simp; tauto, hxw.symm, hyw.symm, hxy,
      1, Or.inl rfl, ex - 2 * x, ?_, ?_, ?_, ?_⟩
    · exact (by ring : ex = 2 * 1 * x + (ex - 2 * x)) ▸ hex
    · exact (by linear_combination hexy : ey = 2 * 1 * y + (ex - 2 * x)) ▸ hey
    · exact (by linear_combination hewx + h1 : vx = 4 * 1 * x + (ex - 2 * x) - 2 * 1 * w) ▸ hvx
    · exact (by linear_combination hewy + h2 + hexy : vy = 4 * 1 * y + (ex - 2 * x) - 2 * 1 * w) ▸ hvy
  · -- B2: outlier w, ε = -1, C = ey + 2*x
    right; refine ⟨w, x, y, by ext z; simp; tauto, hxw.symm, hyw.symm, hxy,
      -1, Or.inr rfl, ey + 2 * x, ?_, ?_, ?_, ?_⟩
    · exact (by ring : ey = 2 * (-1) * x + (ey + 2 * x)) ▸ hey
    · exact (by linear_combination -hexy : ex = 2 * (-1) * y + (ey + 2 * x)) ▸ hex
    · exact (by linear_combination h1 : ux = 4 * (-1) * x + (ey + 2 * x) - 2 * (-1) * w) ▸ hux
    · exact (by linear_combination h2 - hexy : uy = 4 * (-1) * y + (ey + 2 * x) - 2 * (-1) * w) ▸ huy
  · -- B3: outlier y, ε = 1, C = ey - 2*x
    right; refine ⟨y, w, x, by ext z; simp; tauto, hyw, hxy.symm, hxw.symm,
      1, Or.inl rfl, ey - 2 * x, ?_, ?_, ?_, ?_⟩
    · exact (by linear_combination h1 : ux = 2 * 1 * w + (ey - 2 * x)) ▸ hux
    · exact (by ring : ey = 2 * 1 * x + (ey - 2 * x)) ▸ hey
    · exact (by linear_combination h2 : uy = 4 * 1 * w + (ey - 2 * x) - 2 * 1 * y) ▸ huy
    · exact (by linear_combination -hexy : ex = 4 * 1 * x + (ey - 2 * x) - 2 * 1 * y) ▸ hex
  · -- B4: outlier x, ε = -1, C = ey + 2*y
    right; refine ⟨x, w, y, by ext z; simp; tauto, hxw, hxy, hyw.symm,
      -1, Or.inr rfl, ey + 2 * y, ?_, ?_, ?_, ?_⟩
    · exact (by linear_combination h1 : ux = 2 * (-1) * w + (ey + 2 * y)) ▸ hux
    · exact (by ring : ey = 2 * (-1) * y + (ey + 2 * y)) ▸ hey
    · exact (by linear_combination h1 + hewx : vx = 4 * (-1) * w + (ey + 2 * y) - 2 * (-1) * x) ▸ hvx
    · exact (by linear_combination -hexy : ex = 4 * (-1) * y + (ey + 2 * y) - 2 * (-1) * x) ▸ hex
  · -- B5: outlier y, ε = -1, C = ex + 2*x
    right; refine ⟨y, x, w, by ext z; simp; tauto, hxy.symm, hyw, hxw,
      -1, Or.inr rfl, ex + 2 * x, ?_, ?_, ?_, ?_⟩
    · exact (by ring : ex = 2 * (-1) * x + (ex + 2 * x)) ▸ hex
    · exact (by linear_combination h2 : uy = 2 * (-1) * w + (ex + 2 * x)) ▸ huy
    · exact (by linear_combination hexy : ey = 4 * (-1) * x + (ex + 2 * x) - 2 * (-1) * y) ▸ hey
    · exact (by linear_combination h2 + hewy : vy = 4 * (-1) * w + (ex + 2 * x) - 2 * (-1) * y) ▸ hvy
  · -- B6: outlier x, ε = 1, C = ex - 2*y
    right; refine ⟨x, w, y, by ext z; simp; tauto, hxw, hxy, hyw.symm,
      1, Or.inl rfl, ex - 2 * y, ?_, ?_, ?_, ?_⟩
    · exact (by linear_combination h2 : uy = 2 * 1 * w + (ex - 2 * y)) ▸ huy
    · exact (by ring : ex = 2 * 1 * y + (ex - 2 * y)) ▸ hex
    · exact (by linear_combination h1 : ux = 4 * 1 * w + (ex - 2 * y) - 2 * 1 * x) ▸ hux
    · exact (by linear_combination hexy : ey = 4 * 1 * y + (ex - 2 * y) - 2 * 1 * x) ▸ hey

/-- Helper for the symmetric `(B3, B3, B1)` and `(B6, B1, B3)` 5-torsion kill in `L-K_4`. -/
private lemma L_K4_kill_5tor {N : ℕ} (hodd : N % 2 = 1) {A : Finset (ZMod N)}
    (hv : IsValidMod A) {p q r w ε C sp sq tp tq up : ZMod N}
    (hε : ε = 1 ∨ ε = -1)
    (hpA : p ∈ A) (hqA : q ∈ A) (hr : r ∈ A) (hw : w ∈ A)
    (hsp : sp ∈ A) (hsq : sq ∈ A) (htp : tp ∈ A) (htq : tq ∈ A) (hup : up ∈ A)
    (hpq : p ≠ q) (hpr : p ≠ r) (hpw : p ≠ w) (hqr : q ≠ r) (hqw : q ≠ w) (_hrw : r ≠ w)
    (hsp_e : sp = 2 * ε * p + C) (hsq_e : sq = 2 * ε * q + C)
    (htp_e : tp = 4 * ε * p + C - 2 * ε * r) (htq_e : tq = 4 * ε * q + C - 2 * ε * r)
    (hup_e : up = 2 * ε * w - 2 * ε * p + 2 * ε * q + C)
    (hd1 : 2 * ε * (w - q) = 2 * ε * (2 * (r - p)))
    (hd2 : 2 * ε * (r + 2 * w) = 2 * ε * (p + 2 * q)) : False := by
  have h1 : w - q = 2 * (r - p) := mul_two_eps_cancel hodd hε hd1
  have h2 : r + 2 * w = p + 2 * q := mul_two_eps_cancel hodd hε hd2
  have h5 : 5 * r = 5 * p := by linear_combination h2 - 2 * h1
  rcases hε with rfl | rfl
  · have hwq_st : w - q = sp - tp := by linear_combination h1 - hsp_e + htp_e
    have hp_up : p - r = tq - up := by linear_combination h5 + 2 * h1 - htq_e + hup_e
    rcases diff_inj_of_valid hodd hv hw hqA hsp htp hqw.symm hwq_st with ⟨hw_sp, hq_tp⟩
    rcases diff_inj_of_valid hodd hv hpA hr htq hup hpr hp_up with ⟨hp_tq, _⟩
    have h4r : 4 * r = p + q + w + sq := by
      linear_combination hq_tp + hp_tq - hw_sp + htp_e + htq_e - hsp_e - hsq_e
    have hsq_p : sq ≠ p := fun h =>
      hqr (mul_two_cancel hodd (by linear_combination -h - hp_tq - htq_e + hsq_e))
    have hsq_q : sq ≠ q := fun h => by
      have h3 := no_3ap_of_valid_odd hodd hv hw hqA hpA
        (by linear_combination hw_sp + hsp_e - hsq_e + h : w + q = 2 * p)
      exact hqw (h3.2.trans h3.1.symm)
    have hsq_w : sq ≠ w := fun h =>
      hpq (mul_two_cancel hodd (by linear_combination -hw_sp - hsp_e + hsq_e - h))
    exact no_four_eq_four_distinct hv hr hpA hqA hw hsq
      hpq hpw hsq_p.symm hqw hsq_q.symm hsq_w.symm h4r
  · have hwq_st : w - q = tp - sp := by linear_combination h1 - htp_e + hsp_e
    have hp_up : p - r = up - tq := by linear_combination h5 + 2 * h1 - hup_e + htq_e
    rcases diff_inj_of_valid hodd hv hw hqA htp hsp hqw.symm hwq_st with ⟨_, hq_sp⟩
    rcases diff_inj_of_valid hodd hv hpA hr hup htq hpr hp_up with ⟨_, hr_tq⟩
    have h3ap : sq + q = 2 * p := by linear_combination hsq_e - hq_sp - hsp_e
    have h := no_3ap_of_valid_odd hodd hv hsq hqA hpA h3ap
    exact hpq h.2.symm

/-- Every `L-K_4` contains at least one vertex-induced triangle. -/
private lemma L_K4_has_vertex_triangle {N : ℕ} (hodd : N % 2 = 1) {A : Finset (ZMod N)}
    (hv : IsValidMod A) {a b r w : ZMod N}
    (ha : a ∈ A) (hb : b ∈ A) (hr : r ∈ A) (hw : w ∈ A)
    (hab : a ≠ b) (har : a ≠ r) (haw : a ≠ w) (hbr : b ≠ r) (hbw : b ≠ w) (hrw : r ≠ w)
    {ε C : ZMod N} (hε : ε = 1 ∨ ε = -1)
    (hsa : 2 * ε * a + C ∈ A) (hsb : 2 * ε * b + C ∈ A)
    (hta : 4 * ε * a + C - 2 * ε * r ∈ A) (htb : 4 * ε * b + C - 2 * ε * r ∈ A)
    (hLwa : ∃ u ∈ A, ∃ v ∈ A, 2 * (w - a) = u - v)
    (hLwb : ∃ u ∈ A, ∃ v ∈ A, 2 * (w - b) = u - v)
    (hLwr : ∃ u ∈ A, ∃ v ∈ A, 2 * (w - r) = u - v) :
    ∃ x y z : ZMod N, ({x, y, z} : Finset (ZMod N)) ⊆ {a, b, r, w} ∧
      x ≠ y ∧ x ≠ z ∧ y ≠ z ∧
      ∃ ε' : ZMod N, (ε' = 1 ∨ ε' = -1) ∧ ∃ C' : ZMod N,
        2 * ε' * x + C' ∈ A ∧ 2 * ε' * y + C' ∈ A ∧ 2 * ε' * z + C' ∈ A := by
  classical
  set sa := 2 * ε * a + C
  set sb := 2 * ε * b + C
  set ta := 4 * ε * a + C - 2 * ε * r
  set tb := 4 * ε * b + C - 2 * ε * r
  rcases isLEdge_eps hε hLwa with ⟨ua, hua, va, hva, hewa⟩
  rcases isLEdge_eps hε hLwb with ⟨ub, hub, vb, hvb, hewb⟩
  rcases isLEdge_eps hε hLwr with ⟨ur, hur, vr, hvr, hewr⟩
  have hO_ab := L_triangle_outcomes hodd hv hε ha hb hw hsa hsb hua hva hub hvb
    hab haw hbw (by ring) hewa hewb
  have hO_ra := L_triangle_outcomes hodd hv hε hr ha hw hsa hta hur hvr hua hva
    har.symm hrw haw (by ring) hewr hewa
  have hO_rb := L_triangle_outcomes hodd hv hε hr hb hw hsb htb hur hvr hub hvb
    hbr.symm hrw hbw (by ring) hewr hewb
  have hsub_abw : ({a, b, w} : Finset (ZMod N)) ⊆ {a, b, r, w} := by
    intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz ⊢
    rcases hz with rfl | rfl | rfl <;> simp
  have hsub_raw : ({r, a, w} : Finset (ZMod N)) ⊆ {a, b, r, w} := by
    intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz ⊢
    rcases hz with rfl | rfl | rfl <;> simp
  have hsub_rbw : ({r, b, w} : Finset (ZMod N)) ⊆ {a, b, r, w} := by
    intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz ⊢
    rcases hz with rfl | rfl | rfl <;> simp
  have hεneg : -ε = 1 ∨ -ε = -1 := by
    rcases hε with rfl | rfl
    · exact Or.inr rfl
    · exact Or.inl (by ring)
  -- If any of {a, b, w}, {r, a, w}, {r, b, w} is vertex-induced (D1 or D2), return it immediately!
  rcases hO_ab with ⟨h1, _⟩ | ⟨h1, _⟩ | hO_ab'
  · refine ⟨a, b, w, hsub_abw, hab, haw, hbw, ε, hε, C, hsa, hsb, ?_⟩
    have : 2 * ε * w + C = ua := by linear_combination -h1
    rw [this]; exact hua
  · refine ⟨a, b, w, hsub_abw, hab, haw, hbw, -ε, hεneg, sb + 2 * ε * a, ?_, ?_, ?_⟩
    · have : 2 * (-ε) * a + (sb + 2 * ε * a) = sb := by ring
      rw [this]; exact hsb
    · have : 2 * (-ε) * b + (sb + 2 * ε * a) = sa := by ring
      rw [this]; exact hsa
    · have : 2 * (-ε) * w + (sb + 2 * ε * a) = va := by linear_combination -hewa - h1
      rw [this]; exact hva
  rcases hO_ra with ⟨h1, _⟩ | ⟨h1, _⟩ | hO_ra'
  · refine ⟨r, a, w, hsub_raw, har.symm, hrw, haw, ε, hε, sa - 2 * ε * r, ?_, ?_, ?_⟩
    · have : 2 * ε * r + (sa - 2 * ε * r) = sa := by ring
      rw [this]; exact hsa
    · have : 2 * ε * a + (sa - 2 * ε * r) = ta := by ring
      rw [this]; exact hta
    · have : 2 * ε * w + (sa - 2 * ε * r) = ur := by linear_combination -h1
      rw [this]; exact hur
  · refine ⟨r, a, w, hsub_raw, har.symm, hrw, haw, -ε, hεneg, ta + 2 * ε * r, ?_, ?_, ?_⟩
    · have : 2 * (-ε) * r + (ta + 2 * ε * r) = ta := by ring
      rw [this]; exact hta
    · have : 2 * (-ε) * a + (ta + 2 * ε * r) = sa := by ring
      rw [this]; exact hsa
    · have : 2 * (-ε) * w + (ta + 2 * ε * r) = vr := by linear_combination -hewr - h1
      rw [this]; exact hvr
  rcases hO_rb with ⟨h1, _⟩ | ⟨h1, _⟩ | hO_rb'
  · refine ⟨r, b, w, hsub_rbw, hbr.symm, hrw, hbw, ε, hε, sb - 2 * ε * r, ?_, ?_, ?_⟩
    · have : 2 * ε * r + (sb - 2 * ε * r) = sb := by ring
      rw [this]; exact hsb
    · have : 2 * ε * b + (sb - 2 * ε * r) = tb := by ring
      rw [this]; exact htb
    · have : 2 * ε * w + (sb - 2 * ε * r) = ur := by linear_combination -h1
      rw [this]; exact hur
  · refine ⟨r, b, w, hsub_rbw, hbr.symm, hrw, hbw, -ε, hεneg, tb + 2 * ε * r, ?_, ?_, ?_⟩
    · have : 2 * (-ε) * r + (tb + 2 * ε * r) = tb := by ring
      rw [this]; exact htb
    · have : 2 * (-ε) * b + (tb + 2 * ε * r) = sb := by ring
      rw [this]; exact hsb
    · have : 2 * (-ε) * w + (tb + 2 * ε * r) = vr := by linear_combination -hewr - h1
      rw [this]; exact hvr
  exfalso
  have k3ap : ∀ {p q s : ZMod N}, p ∈ A → q ∈ A → s ∈ A → p ≠ q →
      2 * ε * (p + q) = 2 * ε * (2 * s) → False := fun hp hq hs hpq heq =>
    hpq (by have := no_3ap_of_valid_odd hodd hv hp hq hs (mul_two_eps_cancel hodd hε heq); rw [this.1, this.2])
  have ksid : ∀ {p q s t : ZMod N}, p ∈ A → q ∈ A → s ∈ A → t ∈ A →
      s ≠ t → p ≠ s → p ≠ t → 2 * ε * (p + q) = 2 * ε * (s + t) → False :=
    fun hp hq hs ht hst hps hpt heq => by
      rcases sidon_of_valid hv hp hq hs ht hst (mul_two_eps_cancel hodd hε heq) with ⟨h1, _⟩ | ⟨h1, _⟩
      · exact hps h1
      · exact hpt h1
  have k3eq : ∀ {x y z t : ZMod N}, x ∈ A → y ∈ A → z ∈ A → t ∈ A →
      y ≠ z → y ≠ t → z ≠ t → 2 * ε * (3 * x) = 2 * ε * (y + z + t) → False :=
    fun hx hy hz ht hyz hyt hzt heq =>
      no_two_plus_one_eq_three hv hx hx hy hz ht hyz hyt hzt
        (by have := mul_two_eps_cancel hodd hε heq; linear_combination this)
  have keq : ∀ {x y : ZMod N}, x ≠ y → 2 * ε * x = 2 * ε * y → False :=
    fun hxy h => hxy (mul_two_eps_cancel hodd hε h)
  have keq2 : ∀ {x y : ZMod N}, x ≠ y → 4 * ε * x = 4 * ε * y → False :=
    fun hxy h => hxy (mul_two_eps_cancel hodd hε (mul_two_cancel hodd (by linear_combination h)))
  rcases hO_ab' with ⟨hab1, hab2⟩ | ⟨hab1, hab2⟩ | ⟨hab1, hab2⟩ | ⟨hab1, hab2⟩ | ⟨hab1, hab2⟩ | ⟨hab1, hab2⟩
  · -- ab = B1
    have hdiff : ta - va = tb - vb := by linear_combination -hewa + hewb - hab1 + hab2
    have htv_ne : ta ≠ va := fun h => hrw (mul_two_eps_cancel hodd hε (by linear_combination -hewa - hab1 - h))
    have hdi := diff_inj_of_valid hodd hv hta hva htb hvb htv_ne hdiff
    exact hab (mul_two_cancel hodd (mul_two_eps_cancel hodd hε (by linear_combination hdi.1)))
  · -- ab = B2
    rcases hO_ra' with ⟨_, hra2⟩ | ⟨_, hra2⟩ | ⟨hra1, hra2⟩ | ⟨_, hra2⟩ | ⟨hra1, hra2⟩ | ⟨_, hra2⟩
    · exact k3eq ha hb hr hw hbr hbw hrw (by linear_combination - (hra2 - hab1))
    · exact keq hab.symm (by linear_combination (hra2 - hab1))
    · rcases hO_rb' with ⟨hrb1, hrb2⟩ | ⟨hrb1, hrb2⟩ | ⟨hrb1, hrb2⟩ | ⟨hrb1, hrb2⟩ | ⟨hrb1, hrb2⟩ | ⟨hrb1, hrb2⟩
      · exact k3eq hb ha hr hw har haw hrw (by linear_combination - (hrb2 - hab2))
      · exact keq hab (by linear_combination (hrb2 - hab2))
      · exact keq2 hab (by linear_combination (hrb1 - hra1))
      · exact k3eq hb ha hr hw har haw hrw (by linear_combination - (hrb2 - hab2))
      · exact ksid hr hw ha hb hab har.symm hbr.symm (by linear_combination (hra2 - hab1) + (hrb2 - hab2))
      · exact keq hab (by linear_combination (hrb2 - hab2))
    · exact k3eq ha hb hr hw hbr hbw hrw (by linear_combination - (hra2 - hab1))
    · rcases hO_rb' with ⟨hrb1, hrb2⟩ | ⟨hrb1, hrb2⟩ | ⟨hrb1, hrb2⟩ | ⟨hrb1, hrb2⟩ | ⟨hrb1, hrb2⟩ | ⟨hrb1, hrb2⟩
      · exact k3eq hb ha hr hw har haw hrw (by linear_combination - (hrb2 - hab2))
      · exact keq hab (by linear_combination (hrb2 - hab2))
      · exact ksid hr hw ha hb hab har.symm hbr.symm (by linear_combination (hra2 - hab1) + (hrb2 - hab2))
      · exact k3eq hb ha hr hw har haw hrw (by linear_combination - (hrb2 - hab2))
      · exact keq hab (by linear_combination (hrb1 - hra1))
      · exact keq hab (by linear_combination (hrb2 - hab2))
    · exact keq hab.symm (by linear_combination (hra2 - hab1))
  · -- ab = B3
    rcases hO_ra' with ⟨_, hra2⟩ | ⟨_, hra2⟩ | ⟨hra1, hra2⟩ | ⟨_, hra2⟩ | ⟨hra1, hra2⟩ | ⟨_, hra2⟩
    · exact k3eq ha hb hr hw hbr hbw hrw (by linear_combination - (hra2 - hab1))
    · exact keq hab.symm (by linear_combination (hra2 - hab1))
    · rcases hO_rb' with ⟨hrb1, hrb2⟩ | ⟨hrb1, hrb2⟩ | ⟨hrb1, hrb2⟩ | ⟨hrb1, hrb2⟩ | ⟨hrb1, hrb2⟩ | ⟨hrb1, hrb2⟩
      · exact L_K4_kill_5tor hodd hv hε ha hb hr hw hsa hsb hta htb hua
          hab har haw hbr hbw hrw rfl rfl rfl rfl (by linear_combination hab1)
          (by linear_combination hab1 - hra2) (by linear_combination hrb2 - hab2)
      · exact keq haw.symm (by linear_combination (hrb2 - hab2))
      · exact k3ap ha hb hr hab (by linear_combination - (hrb2 - hab2))
      · exact k3ap hr hw hb hrw (by linear_combination (hra2 - hab1) + (hrb1 - hra1))
      · exact k3eq hw ha hb hr hab har hbr (by linear_combination (hrb2 - hab2))
      · exact keq haw.symm (by linear_combination (hrb2 - hab2))
    · exact k3eq ha hb hr hw hbr hbw hrw (by linear_combination - (hra2 - hab1))
    · rcases hO_rb' with ⟨hrb1, hrb2⟩ | ⟨hrb1, hrb2⟩ | ⟨hrb1, hrb2⟩ | ⟨hrb1, hrb2⟩ | ⟨hrb1, hrb2⟩ | ⟨hrb1, hrb2⟩
      · exact keq hab (by linear_combination (hrb1 - hra1))
      · exact keq haw.symm (by linear_combination (hrb2 - hab2))
      · exact k3ap ha hb hr hab (by linear_combination - (hrb2 - hab2))
      · exact k3eq hb ha hr hw har haw hrw (by linear_combination - (hrb1 - hra1))
      · exact k3eq hw ha hb hr hab har hbr (by linear_combination (hrb2 - hab2))
      · exact keq haw.symm (by linear_combination (hrb2 - hab2))
    · exact keq hab.symm (by linear_combination (hra2 - hab1))
  · -- ab = B4
    rcases hO_rb' with ⟨_, hrb2⟩ | ⟨_, hrb2⟩ | ⟨_, hrb2⟩ | ⟨_, hrb2⟩ | ⟨_, hrb2⟩ | ⟨_, hrb2⟩
    · exact keq hbr.symm (by linear_combination (hrb2 - hab2))
    · exact keq hbw (by linear_combination (hrb2 - hab2))
    · exact keq2 hrw (by linear_combination (hrb2 - hab2))
    · exact keq hbr.symm (by linear_combination (hrb2 - hab2))
    · exact keq hrw.symm (by linear_combination (hrb2 - hab2))
    · exact keq hbw (by linear_combination (hrb2 - hab2))
  · -- ab = B5
    rcases hO_ra' with ⟨_, hra2⟩ | ⟨_, hra2⟩ | ⟨_, hra2⟩ | ⟨_, hra2⟩ | ⟨_, hra2⟩ | ⟨_, hra2⟩
    · exact keq har.symm (by linear_combination (hra2 - hab1))
    · exact keq haw (by linear_combination (hra2 - hab1))
    · exact keq2 hrw (by linear_combination (hra2 - hab1))
    · exact keq har.symm (by linear_combination (hra2 - hab1))
    · exact keq hrw.symm (by linear_combination (hra2 - hab1))
    · exact keq haw (by linear_combination (hra2 - hab1))
  · -- ab = B6
    rcases hO_rb' with ⟨_, hrb2⟩ | ⟨_, hrb2⟩ | ⟨hrb1, hrb2⟩ | ⟨_, hrb2⟩ | ⟨hrb1, hrb2⟩ | ⟨_, hrb2⟩
    · exact k3eq hb ha hr hw har haw hrw (by linear_combination - (hrb2 - hab2))
    · exact keq hab (by linear_combination (hrb2 - hab2))
    · rcases hO_ra' with ⟨hra1, hra2⟩ | ⟨hra1, hra2⟩ | ⟨hra1, hra2⟩ | ⟨hra1, hra2⟩ | ⟨hra1, hra2⟩ | ⟨hra1, hra2⟩
      · exact L_K4_kill_5tor hodd hv hε hb ha hr hw hsb hsa htb hta hub
          hab.symm hbr hbw har haw hrw rfl rfl rfl rfl (by linear_combination hab2)
          (by linear_combination hab2 - hrb2) (by linear_combination hra2 - hab1)
      · exact keq hbw.symm (by linear_combination (hra2 - hab1))
      · exact k3ap ha hb hr hab (by linear_combination - (hra2 - hab1))
      · exact k3ap hr hw ha hrw (by linear_combination (hrb2 - hab2) - (hrb1 - hra1))
      · exact k3eq hw ha hb hr hab har hbr (by linear_combination (hra2 - hab1))
      · exact keq hbw.symm (by linear_combination (hra2 - hab1))
    · exact k3eq hb ha hr hw har haw hrw (by linear_combination - (hrb2 - hab2))
    · rcases hO_ra' with ⟨hra1, hra2⟩ | ⟨hra1, hra2⟩ | ⟨hra1, hra2⟩ | ⟨hra1, hra2⟩ | ⟨hra1, hra2⟩ | ⟨hra1, hra2⟩
      · exact keq hab (by linear_combination (hrb1 - hra1))
      · exact keq hbw.symm (by linear_combination (hra2 - hab1))
      · exact k3ap ha hb hr hab (by linear_combination - (hra2 - hab1))
      · exact k3eq ha hb hr hw hbr hbw hrw (by linear_combination (hrb1 - hra1))
      · exact k3eq hw ha hb hr hab har hbr (by linear_combination (hra2 - hab1))
      · exact keq hbw.symm (by linear_combination (hra2 - hab1))
    · exact keq hab (by linear_combination (hrb2 - hab2))

/-- Full `L`-clique classification for every `L`-clique `W ⊆ A` of size `≥ 3`. -/
private lemma L_clique_class {N : ℕ} (hodd : N % 2 = 1) {A : Finset (ZMod N)}
    (hv : IsValidMod A) :
    ∀ W : Finset (ZMod N), W ⊆ A → 3 ≤ #W →
      (∀ x ∈ W, ∀ y ∈ W, x ≠ y → ∃ u ∈ A, ∃ v ∈ A, 2 * (x - y) = u - v) →
      (∃ ε : ZMod N, (ε = 1 ∨ ε = -1) ∧ ∃ C : ZMod N, ∀ x ∈ W, 2 * ε * x + C ∈ A) ∨
      (∃ p ∈ W, ∃ ε : ZMod N, (ε = 1 ∨ ε = -1) ∧ ∃ C : ZMod N,
        (∀ x ∈ W.erase p, 2 * ε * x + C ∈ A) ∧
        (∀ x ∈ W.erase p, 4 * ε * x + C - 2 * ε * p ∈ A)) := by
  classical
  intro W
  induction hcard : #W using Nat.strong_induction_on generalizing W with
  | _ k ih =>
    intro hWA hk3 hWL
    by_cases hk3eq : k = 3
    · -- Base case #W = 3
      obtain ⟨x, hxW⟩ := Finset.card_pos.1 (by omega : 0 < #W)
      have hc2 : #(W.erase x) = 2 := by rw [Finset.card_erase_of_mem hxW, hcard, hk3eq]
      obtain ⟨y, hyW1⟩ := Finset.card_pos.1 (by omega : 0 < #(W.erase x))
      obtain ⟨w, hwy, hW1eq⟩ := pair_eq_of_mem_of_card_two hc2 hyW1
      have hWeq : W = {x, y, w} := by
        rw [← Finset.insert_erase hxW, hW1eq]
      have hyW : y ∈ W := (Finset.mem_erase.1 hyW1).2
      have hwW : w ∈ W := (Finset.mem_erase.1 (by rw [hW1eq]; simp)).2
      have hxy : x ≠ y := (Finset.mem_erase.1 hyW1).1.symm
      have hxw : x ≠ w := (Finset.mem_erase.1 (by rw [hW1eq]; simp)).1.symm
      have hyw : y ≠ w := hwy.symm
      rcases L_triangle_class hodd hv (hWA hxW) (hWA hyW) (hWA hwW) hxy hxw hyw
        (hWL x hxW y hyW hxy) (hWL w hwW x hxW hxw.symm) (hWL w hwW y hyW hyw.symm) with
        ⟨ε, hε, C, h1, h2, h3⟩ | ⟨p, q, r, hset, hpq, hpr, hqr, ε, hε, C, hq, hr, htq, htr⟩
      · left; refine ⟨ε, hε, C, fun z hz => ?_⟩
        rw [hWeq] at hz; simp at hz
        rcases hz with rfl | rfl | rfl <;> assumption
      · right
        have hWset : W = {p, q, r} := by rw [hWeq, hset]
        refine ⟨p, by rw [hWset]; simp, ε, hε, C, ?_, ?_⟩
        · intro z hz; rw [hWset] at hz
          have hz1 := Finset.mem_erase.1 hz
          simp at hz1
          rcases hz1.2 with rfl | rfl | rfl
          · exact absurd rfl hz1.1
          · exact hq
          · exact hr
        · intro z hz; rw [hWset] at hz
          have hz1 := Finset.mem_erase.1 hz
          simp at hz1
          rcases hz1.2 with rfl | rfl | rfl
          · exact absurd rfl hz1.1
          · exact htq
          · exact htr
    · -- Inductive step k ≥ 4: remove one element w ∈ W
      obtain ⟨w, hwW⟩ := Finset.card_pos.1 (by omega : 0 < #W)
      let W1 := W.erase w
      have hW1card : #W1 = k - 1 := by rw [Finset.card_erase_of_mem hwW, hcard]
      have hW1A : W1 ⊆ A := (Finset.erase_subset w W).trans hWA
      have hW1L : ∀ x ∈ W1, ∀ y ∈ W1, x ≠ y → ∃ u ∈ A, ∃ v ∈ A, 2 * (x - y) = u - v :=
        fun x hx y hy hxy => hWL x (Finset.mem_of_mem_erase hx) y (Finset.mem_of_mem_erase hy) hxy
      rcases ih (k - 1) (by omega) W1 hW1card hW1A (by omega) hW1L with
        ⟨ε, hε, C, hV⟩ | ⟨p, hpW1, ε, hε, C, hV, hT⟩
      · -- W1 is vertex-induced: extend by w!
        rcases L_clique_extend_vertex hodd hv hW1A (by omega) hε hV (hWA hwW)
          (Finset.notMem_erase w W) (fun x hx => hWL w hwW x (Finset.mem_of_mem_erase hx)
            (Finset.mem_erase.1 hx).1.symm) with hwV | hwT
        · left; refine ⟨ε, hε, C, fun x hx => ?_⟩
          by_cases hxw : x = w
          · exact hxw ▸ hwV
          · exact hV x (Finset.mem_erase.2 ⟨hxw, hx⟩)
        · right; refine ⟨w, hwW, ε, hε, C, hV, hwT⟩
      · -- W1 has outlier p!
        have hpW : p ∈ W := Finset.mem_of_mem_erase hpW1
        have hpw : p ≠ w := (Finset.mem_erase.1 hpW1).1
        let W2 := W1.erase p
        have hW2card : #W2 = k - 2 := by rw [Finset.card_erase_of_mem hpW1, hW1card]; omega
        by_cases hk4 : k = 4
        · -- #W2 = 2: write W2 = {a, b}, W = {a, b, p, w}, apply L_K4_has_vertex_triangle!
          obtain ⟨a, ha2⟩ := Finset.card_pos.1 (by omega : 0 < #W2)
          obtain ⟨b, hba, hW2eq⟩ := pair_eq_of_mem_of_card_two (by omega : #W2 = 2) ha2
          have hb2 : b ∈ W2 := by rw [hW2eq]; simp
          have haW1 : a ∈ W1 := Finset.mem_of_mem_erase ha2
          have hbW1 : b ∈ W1 := Finset.mem_of_mem_erase hb2
          have haW : a ∈ W := Finset.mem_of_mem_erase haW1
          have hbW : b ∈ W := Finset.mem_of_mem_erase hbW1
          have hap : a ≠ p := (Finset.mem_erase.1 ha2).1
          have hbp : b ≠ p := (Finset.mem_erase.1 hb2).1
          have haw : a ≠ w := (Finset.mem_erase.1 haW1).1
          have hbw : b ≠ w := (Finset.mem_erase.1 hbW1).1
          have hWeq : W = {a, b, p, w} := by
            have : W = insert w (insert p W2) := by
              rw [Finset.insert_erase hpW1, Finset.insert_erase hwW]
            rw [this, hW2eq]; ext z; simp; tauto
          obtain ⟨x, y, z, hsub, hxy, hxz, hyz, ε', hε', C', hx', hy', hz'⟩ :=
            L_K4_has_vertex_triangle hodd hv (hWA haW) (hWA hbW) (hWA hpW) (hWA hwW)
              hba.symm hap haw hbp hbw hpw hε (hV a ha2) (hV b hb2) (hT a ha2) (hT b hb2)
              (hWL w hwW a haW haw.symm) (hWL w hwW b hbW hbw.symm) (hWL w hwW p hpW hpw.symm)
          let T3 : Finset (ZMod N) := {x, y, z}
          have hT3sub : T3 ⊆ W := by rw [hWeq]; exact hsub
          have hT3card : #T3 = 3 := by simp [T3, Finset.card_insert_of_notMem, hxy, hxz, hyz]
          have hRemcard : #(W \ T3) = 1 := by
            rw [Finset.card_sdiff, Finset.inter_eq_left.2 hT3sub, hcard, hk4, hT3card]
          obtain ⟨q, hqRem⟩ := Finset.card_pos.1 (by omega : 0 < #(W \ T3))
          have hqW : q ∈ W := (Finset.mem_sdiff.1 hqRem).1
          have hqT3 : q ∉ T3 := (Finset.mem_sdiff.1 hqRem).2
          have hW_ins : W = insert q T3 := by
            symm; apply Finset.eq_of_subset_of_card_le
            · exact Finset.insert_subset hqW hT3sub
            · rw [Finset.card_insert_of_notMem hqT3, hT3card, hcard, hk4]
          have hT3V : ∀ u ∈ T3, 2 * ε' * u + C' ∈ A := by
            intro u hu; simp [T3] at hu; rcases hu with rfl | rfl | rfl <;> assumption
          rcases L_clique_extend_vertex hodd hv (hT3sub.trans hWA) (by omega) hε' hT3V (hWA hqW)
            hqT3 (fun u hu => hWL q hqW u (hT3sub hu) (fun h => hqT3 (h ▸ hu))) with hqV | hqT
          · left; refine ⟨ε', hε', C', fun u hu => ?_⟩
            rw [hW_ins] at hu; rcases Finset.mem_insert.1 hu with rfl | hu
            · exact hqV
            · exact hT3V u hu
          · right; refine ⟨q, hqW, ε', hε', C', ?_, ?_⟩
            · intro u hu; have : u ∈ T3 := by
                have := Finset.mem_erase.1 hu; rw [hW_ins] at this
                exact (Finset.mem_insert.1 this.2).resolve_left this.1
              exact hT3V u this
            · intro u hu; have : u ∈ T3 := by
                have := Finset.mem_erase.1 hu; rw [hW_ins] at this
                exact (Finset.mem_insert.1 this.2).resolve_left this.1
              exact hqT u this
        · -- #W2 ≥ 3: extend W2 by w!
          have hW2A : W2 ⊆ A := (Finset.erase_subset p W1).trans hW1A
          rcases L_clique_extend_vertex hodd hv hW2A (by omega) hε hV (hWA hwW)
            (fun h => Finset.notMem_erase w W (Finset.mem_of_mem_erase h))
            (fun x hx => hWL w hwW x (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hx))
              (Finset.mem_erase.1 (Finset.mem_of_mem_erase hx)).1.symm) with hwV | hwT
          · -- w joins W2! Now extend W2 ∪ {w} (= W.erase p) by p!
            let Wp := W.erase p
            have hWp_eq : Wp = insert w W2 := by
              ext x; simp only [Wp, W2, W1, Finset.mem_erase, Finset.mem_insert]
              by_cases hxw : x = w
              · subst hxw; simp [hpw.symm, hwW]
              · simp [hxw]
            have hWpV : ∀ x ∈ Wp, 2 * ε * x + C ∈ A := by
              intro x hx; rw [hWp_eq] at hx
              rcases Finset.mem_insert.1 hx with rfl | hx
              · exact hwV
              · exact hV x hx
            have hWpcard : 3 ≤ #Wp := by rw [Finset.card_erase_of_mem hpW, hcard]; omega
            rcases L_clique_extend_vertex hodd hv ((Finset.erase_subset p W).trans hWA) hWpcard
              hε hWpV (hWA hpW) (Finset.notMem_erase p W)
              (fun x hx => hWL p hpW x (Finset.mem_of_mem_erase hx)
                (Finset.mem_erase.1 hx).1.symm) with hpV | hpT
            · left; refine ⟨ε, hε, C, fun x hx => ?_⟩
              by_cases hxp : x = p
              · exact hxp ▸ hpV
              · exact hWpV x (Finset.mem_erase.2 ⟨hxp, hx⟩)
            · right; exact ⟨p, hpW, ε, hε, C, hWpV, hpT⟩
          · -- Both p and w are Type-1 outliers of W2 (#W2 ≥ 3): 1-line diff_inj_of_valid kill!
            exfalso
            obtain ⟨x, hx2, y, hy2, hxy⟩ := Finset.one_lt_card.1 (by omega : 1 < #W2)
            have h1 : (4 * ε * x + C - 2 * ε * p) - (4 * ε * x + C - 2 * ε * w) =
                (4 * ε * y + C - 2 * ε * p) - (4 * ε * y + C - 2 * ε * w) := by ring
            have hne : 4 * ε * x + C - 2 * ε * p ≠ 4 * ε * x + C - 2 * ε * w := fun h =>
              hpw (mul_two_eps_cancel hodd hε (by linear_combination -h))
            have hdi := diff_inj_of_valid hodd hv (hT x hx2) (hwT x hx2) (hT y hy2) (hwT y hy2) hne h1
            exact hxy (mul_two_cancel hodd (mul_two_eps_cancel hodd hε (by linear_combination hdi.1)))

/-- Disjointness of `S = σ(W_V)` and `T = t_p(W_T)` for any Type-1 outlier `p ∉ W_V`. -/
private lemma outlier_disjoint_S_T {N : ℕ} (hodd : N % 2 = 1) {A W_V W_T : Finset (ZMod N)}
    (hv : IsValidMod A) (hVA : W_V ⊆ A) (hTA : W_T ⊆ A)
    {p ε C : ZMod N} (hpA : p ∈ A) (hpV : p ∉ W_V) (hε : ε = 1 ∨ ε = -1) :
    Disjoint (W_V.image fun x => 2 * ε * x + C) (W_T.image fun y => 4 * ε * y + C - 2 * ε * p) := by
  rw [Finset.disjoint_left]
  intro g hg1 hg2
  rcases Finset.mem_image.1 hg1 with ⟨x, hxV, rfl⟩
  rcases Finset.mem_image.1 hg2 with ⟨y, hyT, heq⟩
  have h3ap : x + p = 2 * y := mul_two_eps_cancel hodd hε (by linear_combination -heq)
  have hxp : x ≠ p := fun h => hpV (h ▸ hxV)
  have h := no_3ap_of_valid_odd hodd hv (hVA hxV) hpA (hTA hyT) h3ap
  exact hxp (by rw [h.1, h.2])

/-- In cyclic `ZMod N`, the solution set `{x ∈ A | 3 * x = C}` has cardinality at most 3. -/
private lemma cyclic_three_torsion_le_three {N : ℕ} (hodd : N % 2 = 1)
    (A : Finset (ZMod N)) (C : ZMod N) :
    #(A.filter fun x => 3 * x = C) ≤ 3 := by
  classical
  have : NeZero N := ⟨by omega⟩
  let S := A.filter fun x => 3 * x = C
  by_cases hne : S.Nonempty
  · obtain ⟨x0, hx0⟩ := hne
    have hx0_eq : 3 * x0 = C := (Finset.mem_filter.1 hx0).2
    let f : ZMod N → ℕ := fun x => (3 * (x - x0).val) / N
    have hf_inj : Set.InjOn f (S : Set (ZMod N)) := by
      intro x hx y hy hxy
      have hx3 : 3 * (x - x0) = 0 := by
        have := (Finset.mem_filter.1 hx).2; linear_combination this - hx0_eq
      have hy3 : 3 * (y - x0) = 0 := by
        have := (Finset.mem_filter.1 hy).2; linear_combination this - hx0_eq
      have hdx : N ∣ 3 * (x - x0).val := by
        have hcast : ((3 * (x - x0).val : ℕ) : ZMod N) = 0 := by
          push_cast; rw [ZMod.natCast_zmod_val]; exact hx3
        exact (ZMod.natCast_eq_zero_iff _ _).1 hcast
      have hdy : N ∣ 3 * (y - x0).val := by
        have hcast : ((3 * (y - x0).val : ℕ) : ZMod N) = 0 := by
          push_cast; rw [ZMod.natCast_zmod_val]; exact hy3
        exact (ZMod.natCast_eq_zero_iff _ _).1 hcast
      have hmx : 3 * (x - x0).val = f x * N := (Nat.div_mul_cancel hdx).symm
      have hmy : 3 * (y - x0).val = f y * N := (Nat.div_mul_cancel hdy).symm
      have hval : (x - x0).val = (y - x0).val := by
        have : 3 * (x - x0).val = 3 * (y - x0).val := by rw [hmx, hmy, hxy]
        omega
      have hsub : x - x0 = y - x0 := ZMod.val_injective N hval
      linear_combination hsub
    have hf_sub : S.image f ⊆ Finset.range 3 := by
      intro k hk
      rcases Finset.mem_image.1 hk with ⟨x, _, rfl⟩
      rw [Finset.mem_range]
      have hlt : (x - x0).val < N := ZMod.val_lt _
      exact Nat.div_lt_of_lt_mul (by omega)
    calc #S = #(S.image f) := (Finset.card_image_of_injOn hf_inj).symm
      _ ≤ #(Finset.range 3) := Finset.card_le_card hf_sub
      _ = 3 := Finset.card_range 3
  · change #S ≤ 3; rw [Finset.not_nonempty_iff_eq_empty.1 hne]; simp

/-- If `W ⊆ A` is vertex-induced with `ε = -1`, every `x ∈ W` whose image `C - 2*x` lies in `W`
satisfies `3 * x = C`. -/
private lemma vertex_induced_neg_fixed {N : ℕ} (hodd : N % 2 = 1) {A W : Finset (ZMod N)}
    (hv : IsValidMod A) (hWA : W ⊆ A) {C : ZMod N}
    (hV : ∀ x ∈ W, 2 * (-1 : ZMod N) * x + C ∈ A)
    {x : ZMod N} (hxW : x ∈ W) (hsxW : 2 * (-1 : ZMod N) * x + C ∈ W) :
    3 * x = C := by
  let y := 2 * (-1 : ZMod N) * x + C
  let z := 2 * (-1 : ZMod N) * y + C
  have hzA : z ∈ A := hV y hsxW
  have h3ap : y + z = 2 * x := by
    dsimp only [z, y]; ring
  have h := no_3ap_of_valid_odd hodd hv (hWA hsxW) hzA (hWA hxW) h3ap
  have hyx : 2 * (-1 : ZMod N) * x + C = x := h.1
  linear_combination -hyx

/-- Translation invariance of `IsValidMod`. -/
private lemma isValidMod_translate {N : ℕ} {A : Finset (ZMod N)} (hv : IsValidMod A)
    (c : ZMod N) : IsValidMod (A.image (fun x => x + c)) := by
  classical
  have hinj : Function.Injective (fun x : ZMod N => x + c) := fun a b h => by linear_combination h
  intro m hm_card hm_sum b hb
  rcases Finset.mem_image.1 hb with ⟨a0, ha0, rfl⟩
  rw [Finset.card_image_of_injective A hinj, Finset.sum_image (fun _ _ _ _ h => hinj h)] at hm_card
  rw [Finset.sum_image (fun _ _ _ _ h => hinj h), Finset.sum_image (fun _ _ _ _ h => hinj h)] at hm_sum
  have hsumA : ∑ a ∈ A, (m (a + c) : ZMod N) * a = ∑ a ∈ A, a := by
    have h1 : ∑ a ∈ A, (m (a + c) : ZMod N) * (a + c) =
        (∑ a ∈ A, (m (a + c) : ZMod N) * a) + ((∑ a ∈ A, m (a + c) : ℕ) : ZMod N) * c := by
      rw [Nat.cast_sum, Finset.sum_mul, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun a _ => by ring
    have h2 : ∑ a ∈ A, (a + c) = (∑ a ∈ A, a) + (#A : ZMod N) * c := by
      rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul]
    rw [h1, h2, hm_card] at hm_sum
    linear_combination hm_sum
  exact hv (fun a => m (a + c)) hm_card hsumA a0 ha0

/-- Splitting `y → z + z` on a `2`-closed set `B` (`∀ x ∈ B, 2 * x ∈ B`): starting from any
nonempty multiset `P0` supported on `B`, we can increase its cardinality by any `t ≥ 1` while
preserving its sum and support in `B`, and ensuring the resulting multiset is NOT nodup. -/
private lemma multiset_split_of_two_closed {N : ℕ} (hodd : N % 2 = 1) {B : Finset (ZMod N)}
    (hclosed : ∀ x ∈ B, 2 * x ∈ B) :
    ∀ t : ℕ, 1 ≤ t → ∀ P0 : Multiset (ZMod N), (∀ x ∈ P0, x ∈ B) → P0 ≠ 0 →
      ∃ P : Multiset (ZMod N), (∀ x ∈ P, x ∈ B) ∧ P.card = P0.card + t ∧
        P.sum = P0.sum ∧ ¬ P.Nodup := by
  classical
  -- First, 2*· is surjective onto B (bijection on finite B)
  have hsurj : ∀ y ∈ B, ∃ z ∈ B, 2 * z = y := by
    have himg : B.image (fun x => 2 * x) = B := by
      apply Finset.eq_of_subset_of_card_le
      · intro y hy; rcases Finset.mem_image.1 hy with ⟨x, hx, rfl⟩; exact hclosed x hx
      · rw [Finset.card_image_of_injective B (mul_two_inj hodd)]
    intro y hy
    rw [← himg] at hy
    exact Finset.mem_image.1 hy
  -- Induction on t ≥ 1
  intro t ht
  induction t with
  | zero => omega
  | succ k ih =>
    intro P0 hP0 hne
    by_cases hk0 : k = 0
    · subst hk0
      obtain ⟨y, hyP0⟩ := Multiset.exists_mem_of_ne_zero hne
      obtain ⟨z, hzB, h2z⟩ := hsurj y (hP0 y hyP0)
      let P := z ::ₘ z ::ₘ (P0.erase y)
      refine ⟨P, ?_, ?_, ?_, ?_⟩
      · intro x hx
        simp [P] at hx
        rcases hx with rfl | hx
        · exact hzB
        · exact hP0 x (Multiset.mem_of_mem_erase hx)
      · have h1 : (P0.erase y).card + 1 = P0.card := by
          rw [Multiset.card_erase_of_mem hyP0, Nat.pred_eq_sub_one]
          have : 0 < P0.card := Multiset.card_pos.2 hne
          omega
        simp [P]; omega
      · have h1 : y + (P0.erase y).sum = P0.sum := by
          rw [← Multiset.sum_cons, Multiset.cons_erase hyP0]
        simp [P]; linear_combination h1 + h2z
      · intro hnd
        have hcnt := Multiset.nodup_iff_count_le_one.1 hnd z
        have h2 : 2 ≤ P.count z := by simp [P]
        omega
    · obtain ⟨P1, hP1B, hP1c, hP1s, _⟩ := ih (by omega) P0 hP0 hne
      have hP1ne : P1 ≠ 0 := by
        intro h; rw [h] at hP1c; simp at hP1c; omega
      obtain ⟨y, hyP1⟩ := Multiset.exists_mem_of_ne_zero hP1ne
      obtain ⟨z, hzB, h2z⟩ := hsurj y (hP1B y hyP1)
      let P := z ::ₘ z ::ₘ (P1.erase y)
      refine ⟨P, ?_, ?_, ?_, ?_⟩
      · intro x hx
        simp [P] at hx
        rcases hx with rfl | hx
        · exact hzB
        · exact hP1B x (Multiset.mem_of_mem_erase hx)
      · have h1 : (P1.erase y).card + 1 = P1.card := by
          rw [Multiset.card_erase_of_mem hyP1, Nat.pred_eq_sub_one]
          have : 0 < P1.card := Multiset.card_pos.2 hP1ne
          omega
        simp [P]; omega
      · have h1 : y + (P1.erase y).sum = P1.sum := by
          rw [← Multiset.sum_cons, Multiset.cons_erase hyP1]
        simp [P]; linear_combination h1 + h2z + hP1s
      · intro hnd
        have hcnt := Multiset.nodup_iff_count_le_one.1 hnd z
        have h2 : 2 ≤ P.count z := by simp [P]
        omega

/-- `U = 0` theorem (cyclic `ZMod N`, `#A ≥ 4`): directly proves `2 ^ #A ≤ N + 1`! -/
private lemma bound_U_eq_zero {N : ℕ} (hodd : N % 2 = 1) {A : Finset (ZMod N)}
    (hv : IsValidMod A) (hn4 : 4 ≤ #A)
    (hU0 : #(A.offDiag.filter fun p => ¬ ∃ u ∈ A, ∃ v ∈ A, 2 * (p.1 - p.2) = u - v) = 0) :
    2 ^ #A ≤ N + 1 := by
  classical
  have : NeZero N := ⟨by omega⟩
  have hAL : ∀ x ∈ A, ∀ y ∈ A, x ≠ y → ∃ u ∈ A, ∃ v ∈ A, 2 * (x - y) = u - v := by
    intro x hx y hy hxy
    by_contra hno
    have hmem : (x, y) ∈ A.offDiag.filter fun p => ¬ ∃ u ∈ A, ∃ v ∈ A, 2 * (p.1 - p.2) = u - v :=
      Finset.mem_filter.2 ⟨Finset.mem_offDiag.2 ⟨hx, hy, hxy⟩, hno⟩
    have : 0 < #(A.offDiag.filter fun p => ¬ ∃ u ∈ A, ∃ v ∈ A, 2 * (p.1 - p.2) = u - v) :=
      Finset.card_pos.2 ⟨(x, y), hmem⟩
    omega
  -- Classify the full L-clique A (#A ≥ 4): no outlier (since 2*(#A-1) > #A), and ε ≠ -1 (3-torsion ≤ 3 < #A)!
  rcases L_clique_class hodd hv A (Finset.Subset.refl A) (by omega) hAL with
    ⟨ε, hε, C, hV⟩ | ⟨p, hpA, ε, hε, C, hV, hT⟩
  · rcases hε with rfl | rfl
    · -- ε = 1: translate B := A.image (· + C) so ∀ x ∈ B, 2 * x ∈ B!
      let B := A.image (fun x => x + C)
      have hBcard : #B = #A := Finset.card_image_of_injective A (fun a b h => by linear_combination h)
      have hvB : IsValidMod B := isValidMod_translate hv C
      have hclosed : ∀ x ∈ B, 2 * x ∈ B := by
        intro x hx
        rcases Finset.mem_image.1 hx with ⟨a, haA, rfl⟩
        exact Finset.mem_image.2 ⟨2 * 1 * a + C, hV a haA, by ring⟩
      -- Every two distinct nonempty subsets of B have distinct sums in ZMod N!
      have hinj : Set.InjOn (fun S : Finset (ZMod N) => ∑ x ∈ S, x)
          ((B.powerset.erase ∅) : Set (Finset (ZMod N))) := by
        intro S1 hS1 S2 hS2 hsum
        rw [Finset.mem_coe, Finset.mem_erase, Finset.mem_powerset] at hS1 hS2
        by_cases hceq : #S1 = #S2
        · exact Finset.val_injective (multiset_eq_of_valid hvB S1.val
            (fun x hx => hS1.2 hx) S2 hS2.2 (by rw [Finset.card_val, hceq])
            (by rw [finset_val_sum]; exact hsum))
        · exfalso
          rcases lt_or_gt_of_ne hceq with hlt | hgt
          · have hne1 : S1.val ≠ 0 := by intro h; exact hS1.1 (Finset.val_eq_zero.1 h)
            obtain ⟨P, hPB, hPc, hPs, hPnd⟩ := multiset_split_of_two_closed hodd hclosed
              (#S2 - #S1) (by omega) S1.val (fun x hx => hS1.2 hx) hne1
            have hmeq := multiset_eq_of_valid hvB P hPB S2 hS2.2
              (by rw [hPc, Finset.card_val]; omega)
              (by rw [hPs, finset_val_sum]; exact hsum)
            exact hPnd (hmeq ▸ S2.nodup)
          · have hne2 : S2.val ≠ 0 := by intro h; exact hS2.1 (Finset.val_eq_zero.1 h)
            obtain ⟨P, hPB, hPc, hPs, hPnd⟩ := multiset_split_of_two_closed hodd hclosed
              (#S1 - #S2) (by omega) S2.val (fun x hx => hS2.2 hx) hne2
            have hmeq := multiset_eq_of_valid hvB P hPB S1 hS1.2
              (by rw [hPc, Finset.card_val]; omega)
              (by rw [hPs, finset_val_sum]; exact hsum.symm)
            exact hPnd (hmeq ▸ S1.nodup)
      have hcard_er : #(B.powerset.erase ∅) = 2 ^ #A - 1 := by
        rw [Finset.card_erase_of_mem (Finset.mem_powerset.2 (Finset.empty_subset B)),
          Finset.card_powerset, hBcard]
      have hleN : #(B.powerset.erase ∅) ≤ N := by
        calc #(B.powerset.erase ∅)
            = #((B.powerset.erase ∅).image fun S => ∑ x ∈ S, x) :=
              (Finset.card_image_of_injOn hinj).symm
          _ ≤ Fintype.card (ZMod N) := Finset.card_le_univ _
          _ = N := ZMod.card N
      have hpos : 1 ≤ 2 ^ #A := Nat.one_le_two_pow
      omega
    · -- ε = -1: every x ∈ A satisfies 3 * x = C, contradicting cyclic_three_torsion_le_three!
      exfalso
      have hsub : A ⊆ A.filter (fun x => 3 * x = C) := fun x hx =>
        Finset.mem_filter.2 ⟨hx, vertex_induced_neg_fixed hodd hv (Finset.Subset.refl A) hV hx (hV x hx)⟩
      have hle3 : #A ≤ 3 := le_trans (Finset.card_le_card hsub) (cyclic_three_torsion_le_three hodd A C)
      omega
  · -- Outlier p ∈ A: S and T are disjoint subsets of A of size #A - 1 each => 2*(#A - 1) ≤ #A, contradicting #A ≥ 4!
    exfalso
    let W' := A.erase p
    let S := W'.image fun x => 2 * ε * x + C
    let T := W'.image fun y => 4 * ε * y + C - 2 * ε * p
    have hdj := outlier_disjoint_S_T (C := C) hodd hv (Finset.erase_subset p A) (Finset.erase_subset p A)
      hpA (Finset.notMem_erase p A) hε
    have hSA : S ⊆ A := fun g hg => by rcases Finset.mem_image.1 hg with ⟨x, hx, rfl⟩; exact hV x hx
    have hTA : T ⊆ A := fun g hg => by rcases Finset.mem_image.1 hg with ⟨x, hx, rfl⟩; exact hT x hx
    have hSc : #S = #W' := Finset.card_image_of_injective W' (fun a b h =>
      mul_two_eps_cancel hodd hε (by linear_combination h))
    have hTc : #T = #W' := Finset.card_image_of_injective W' (fun a b h =>
      mul_two_cancel hodd (mul_two_eps_cancel hodd hε (by linear_combination h)))
    have hle : #S + #T ≤ #A := by
      rw [← Finset.card_union_of_disjoint hdj]
      exact Finset.card_le_card (Finset.union_subset hSA hTA)
    have hW'c : #W' = #A - 1 := Finset.card_erase_of_mem hpA
    omega

/-! ### Section 6: Sharpened `U`-Gap Theorem (`n ≥ 7`, `U_ord = 0 ∨ #A ≤ U_ord`) -/

/-- Greedy extraction of an `L`-clique inside any `S ⊆ A` by deleting 1 endpoint per `U`-edge. -/
private lemma exists_L_clique_of_sdiff_U {N : ℕ} (A : Finset (ZMod N)) :
    ∀ S : Finset (ZMod N), S ⊆ A →
      ∃ W : Finset (ZMod N), W ⊆ S ∧
        (∀ x ∈ W, ∀ y ∈ W, x ≠ y → ∃ u ∈ A, ∃ v ∈ A, 2 * (x - y) = u - v) ∧
        2 * #S ≤ 2 * #W + #(S.offDiag.filter fun p => ¬ ∃ u ∈ A, ∃ v ∈ A, 2 * (p.1 - p.2) = u - v) := by
  classical
  let isU : ZMod N × ZMod N → Prop := fun p => ¬ ∃ u ∈ A, ∃ v ∈ A, 2 * (p.1 - p.2) = u - v
  intro S
  induction hk : #(S.offDiag.filter isU) using Nat.strong_induction_on generalizing S with
  | _ k ih =>
    intro hSA
    by_cases hk0 : k = 0
    · refine ⟨S, Finset.Subset.refl S, ?_, by omega⟩
      intro x hx y hy hxy
      by_contra hno
      have hmem : (x, y) ∈ S.offDiag.filter isU :=
        Finset.mem_filter.2 ⟨Finset.mem_offDiag.2 ⟨hx, hy, hxy⟩, hno⟩
      have : 0 < #(S.offDiag.filter isU) := Finset.card_pos.2 ⟨(x, y), hmem⟩
      omega
    · obtain ⟨⟨x, y⟩, hxy_mem⟩ := Finset.card_pos.1 (by omega : 0 < #(S.offDiag.filter isU))
      have hxyO := (Finset.mem_filter.1 hxy_mem).1
      have hxyU := (Finset.mem_filter.1 hxy_mem).2
      rcases Finset.mem_offDiag.1 hxyO with ⟨hxS, hyS, hxy⟩
      have hyx_mem : (y, x) ∈ S.offDiag.filter isU := by
        refine Finset.mem_filter.2 ⟨Finset.mem_offDiag.2 ⟨hyS, hxS, hxy.symm⟩, ?_⟩
        rintro ⟨u, hu, v, hv, heq⟩
        exact hxyU ⟨v, hv, u, hu, by linear_combination -heq⟩
      let S' := S.erase x
      have hsub : S'.offDiag.filter isU ⊆ ((S.offDiag.filter isU).erase (x, y)).erase (y, x) := by
        intro p hp
        rcases Finset.mem_filter.1 hp with ⟨hpO, hpU⟩
        rcases Finset.mem_offDiag.1 hpO with ⟨h1, h2, hne⟩
        have h1ne : p.1 ≠ x := (Finset.mem_erase.1 h1).1
        have h2ne : p.2 ≠ x := (Finset.mem_erase.1 h2).1
        refine Finset.mem_erase.2 ⟨fun h => h2ne (congrArg Prod.snd h),
          Finset.mem_erase.2 ⟨fun h => h1ne (congrArg Prod.fst h),
            Finset.mem_filter.2 ⟨Finset.mem_offDiag.2
              ⟨Finset.mem_of_mem_erase h1, Finset.mem_of_mem_erase h2, hne⟩, hpU⟩⟩⟩
      have hne_pair : (y, x) ≠ (x, y) := fun h => hxy (Prod.mk.inj h).1.symm
      have hcard_lt : #(S'.offDiag.filter isU) + 2 ≤ k := by
        have h1 := Finset.card_le_card hsub
        rw [Finset.card_erase_of_mem (Finset.mem_erase.2 ⟨hne_pair, hyx_mem⟩),
          Finset.card_erase_of_mem hxy_mem, hk] at h1
        have h2 : 2 ≤ k := by
          have : ({(x, y), (y, x)} : Finset (ZMod N × ZMod N)) ⊆ S.offDiag.filter isU := by
            intro p hp; simp at hp; rcases hp with rfl | rfl <;> assumption
          have hc := Finset.card_le_card this
          rw [Finset.card_pair hne_pair.symm, hk] at hc; exact hc
        omega
      obtain ⟨W, hWS', hWL, hWbound⟩ := ih #(S'.offDiag.filter isU) (by omega) S' rfl
        ((Finset.erase_subset x S).trans hSA)
      refine ⟨W, hWS'.trans (Finset.erase_subset x S), hWL, ?_⟩
      have hS'c : #S' + 1 = #S := by
        rw [Finset.card_erase_of_mem hxS]
        have : 1 ≤ #S := Finset.card_pos.2 ⟨x, hxS⟩
        omega
      omega

/-- Given a `U`-edge `(p, q)` with `0 < U_ord < #A` and `7 ≤ #A`, extract an `L`-clique `W'`
of common `L`-neighbors of `p, q` with `3 ≤ #W'` and `#A ≤ 2 * #W' + 1`. -/
private lemma exists_large_common_L_clique {N : ℕ} (hodd : N % 2 = 1) {A : Finset (ZMod N)}
    (hn7 : 7 ≤ #A)
    (hUpos : 0 < #(A.offDiag.filter fun p => ¬ ∃ u ∈ A, ∃ v ∈ A, 2 * (p.1 - p.2) = u - v))
    (hUlt : #(A.offDiag.filter fun p => ¬ ∃ u ∈ A, ∃ v ∈ A, 2 * (p.1 - p.2) = u - v) < #A) :
    ∃ p ∈ A, ∃ q ∈ A, p ≠ q ∧ (¬ ∃ u ∈ A, ∃ v ∈ A, 2 * (p - q) = u - v) ∧
      ∃ W' : Finset (ZMod N), W' ⊆ A ∧ p ∉ W' ∧ q ∉ W' ∧ 3 ≤ #W' ∧ #A ≤ 2 * #W' + 1 ∧
        (∀ x ∈ W', ∀ y ∈ W', x ≠ y → ∃ u ∈ A, ∃ v ∈ A, 2 * (x - y) = u - v) ∧
        (∀ x ∈ W', (∃ u ∈ A, ∃ v ∈ A, 2 * (x - p) = u - v) ∧
                   (∃ u ∈ A, ∃ v ∈ A, 2 * (x - q) = u - v)) := by
  classical
  have : NeZero N := ⟨by omega⟩
  let isL : ZMod N → ZMod N → Prop := fun x y => ∃ u ∈ A, ∃ v ∈ A, 2 * (x - y) = u - v
  let isU : ZMod N × ZMod N → Prop := fun e => ¬ isL e.1 e.2
  let Uset := A.offDiag.filter isU
  obtain ⟨⟨p, q⟩, hpq_mem⟩ := Finset.card_pos.1 hUpos
  have hpqO := (Finset.mem_filter.1 hpq_mem).1
  have hpqU : ¬ isL p q := (Finset.mem_filter.1 hpq_mem).2
  rcases Finset.mem_offDiag.1 hpqO with ⟨hpA, hqA, hpq⟩
  have hqpU : ¬ isL q p := fun h => hpqU (isLEdge_symm h)
  let R := (A.erase p).erase q
  have hRcard : #R = #A - 2 := by
    rw [Finset.card_erase_of_mem (Finset.mem_erase.2 ⟨hpq.symm, hqA⟩), Finset.card_erase_of_mem hpA]; omega
  let Npq := R.filter fun x => isL x p ∧ isL x q
  let Bad := R \ Npq
  have hNB : #Npq + #Bad = #R := by
    have hsub : Npq ⊆ R := Finset.filter_subset _ _
    rw [Finset.card_sdiff, Finset.inter_eq_left.2 hsub]
    have := Finset.card_le_card hsub; omega
  -- Disjoint pieces of Uset: E0 = {(p,q),(q,p)}, E1 = edges between Bad and {p,q}, E2 = Npq.offDiag ∩ Uset
  let E0 : Finset (ZMod N × ZMod N) := {(p, q), (q, p)}
  let E1a := Bad.image fun x => if isL x p then (x, q) else (x, p)
  let E1b := Bad.image fun x => if isL x p then (q, x) else (p, x)
  let E2 := Npq.offDiag.filter isU
  have hE0sub : E0 ⊆ Uset := by
    intro e he; simp [E0] at he; rcases he with rfl | rfl
    · exact hpq_mem
    · exact Finset.mem_filter.2 ⟨Finset.mem_offDiag.2 ⟨hqA, hpA, hpq.symm⟩, hqpU⟩
  have hBad_mem : ∀ x ∈ Bad, x ∈ A ∧ x ≠ p ∧ x ≠ q ∧ (¬ isL x p ∨ ¬ isL x q) := by
    intro x hx
    rcases Finset.mem_sdiff.1 hx with ⟨hxR, hxN⟩
    have hxq : x ≠ q := (Finset.mem_erase.1 hxR).1
    have hxp : x ≠ p := (Finset.mem_erase.1 (Finset.mem_erase.1 hxR).2).1
    have hxA : x ∈ A := (Finset.mem_erase.1 (Finset.mem_erase.1 hxR).2).2
    have hnot : ¬ (isL x p ∧ isL x q) := fun h => hxN (Finset.mem_filter.2 ⟨hxR, h⟩)
    refine ⟨hxA, hxp, hxq, ?_⟩
    by_cases hp : isL x p
    · exact Or.inr (fun hq => hnot ⟨hp, hq⟩)
    · exact Or.inl hp
  have hE1asub : E1a ⊆ Uset := by
    intro e he; rcases Finset.mem_image.1 he with ⟨x, hx, rfl⟩
    rcases hBad_mem x hx with ⟨hxA, hxp, hxq, hU⟩
    by_cases hxpL : isL x p
    · rw [if_pos hxpL]
      exact Finset.mem_filter.2 ⟨Finset.mem_offDiag.2 ⟨hxA, hqA, hxq⟩, hU.resolve_left (not_not.2 hxpL)⟩
    · rw [if_neg hxpL]
      exact Finset.mem_filter.2 ⟨Finset.mem_offDiag.2 ⟨hxA, hpA, hxp⟩, hxpL⟩
  have hE1bsub : E1b ⊆ Uset := by
    intro e he; rcases Finset.mem_image.1 he with ⟨x, hx, rfl⟩
    rcases hBad_mem x hx with ⟨hxA, hxp, hxq, hU⟩
    by_cases hxpL : isL x p
    · rw [if_pos hxpL]
      exact Finset.mem_filter.2 ⟨Finset.mem_offDiag.2 ⟨hqA, hxA, hxq.symm⟩,
        fun h => hU.resolve_left (not_not.2 hxpL) (isLEdge_symm h)⟩
    · rw [if_neg hxpL]
      exact Finset.mem_filter.2 ⟨Finset.mem_offDiag.2 ⟨hpA, hxA, hxp.symm⟩,
        fun h => hxpL (isLEdge_symm h)⟩
  have hE2sub : E2 ⊆ Uset := by
    intro e he; rcases Finset.mem_filter.1 he with ⟨heO, heU⟩
    rcases Finset.mem_offDiag.1 heO with ⟨h1, h2, hne⟩
    have hRsub : Npq ⊆ A := (Finset.filter_subset _ _).trans ((Finset.erase_subset _ _).trans (Finset.erase_subset _ _))
    exact Finset.mem_filter.2 ⟨Finset.mem_offDiag.2 ⟨hRsub h1, hRsub h2, hne⟩, heU⟩
  have hE0c : #E0 = 2 := Finset.card_pair (fun h => hpq (Prod.mk.inj h).1)
  have hE1ac : #E1a = #Bad := by
    apply Finset.card_image_of_injOn
    intro x _ y _ hxy
    by_cases hx : isL x p <;> by_cases hy : isL y p <;>
      simp [hx, hy] at hxy <;> first | exact hxy | exact hxy.1
  have hE1bc : #E1b = #Bad := by
    apply Finset.card_image_of_injOn
    intro x _ y _ hxy
    by_cases hx : isL x p <;> by_cases hy : isL y p <;>
      simp [hx, hy] at hxy <;> first | exact hxy | exact hxy.2
  -- Pairwise disjointness of E0, E1a, E1b, E2
  have hdj_0_1a : Disjoint E0 E1a := by
    rw [Finset.disjoint_left]; intro e he0 he1
    rcases Finset.mem_image.1 he1 with ⟨x, hx, rfl⟩
    rcases hBad_mem x hx with ⟨_, hxp, hxq, _⟩
    by_cases hxpL : isL x p
    · rw [if_pos hxpL] at he0
      simp only [E0, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at he0
      rcases he0 with ⟨h1, _⟩ | ⟨h1, _⟩
      · exact hxp h1
      · exact hxq h1
    · rw [if_neg hxpL] at he0
      simp only [E0, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at he0
      rcases he0 with ⟨h1, _⟩ | ⟨h1, _⟩
      · exact hxp h1
      · exact hxq h1
  have hdj_0_1b : Disjoint E0 E1b := by
    rw [Finset.disjoint_left]; intro e he0 he1
    rcases Finset.mem_image.1 he1 with ⟨x, hx, rfl⟩
    rcases hBad_mem x hx with ⟨_, hxp, hxq, _⟩
    by_cases hxpL : isL x p
    · rw [if_pos hxpL] at he0
      simp only [E0, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at he0
      rcases he0 with ⟨_, h2⟩ | ⟨_, h2⟩
      · exact hxq h2
      · exact hxp h2
    · rw [if_neg hxpL] at he0
      simp only [E0, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at he0
      rcases he0 with ⟨_, h2⟩ | ⟨_, h2⟩
      · exact hxq h2
      · exact hxp h2
  have hdj_1a_1b : Disjoint E1a E1b := by
    rw [Finset.disjoint_left]; intro e he1 he2
    rcases Finset.mem_image.1 he1 with ⟨x, hx, rfl⟩
    rcases Finset.mem_image.1 he2 with ⟨y, hy, heq⟩
    rcases hBad_mem x hx with ⟨_, hxp, hxq, _⟩
    by_cases hxpL : isL x p <;> by_cases hypL : isL y p <;>
      simp [hxpL, hypL] at heq <;>
      first | exact hxp heq.1.symm | exact hxq heq.1.symm
  have hNpq_no_pq : ∀ x ∈ Npq, x ≠ p ∧ x ≠ q := fun x hx => by
    have hxR := (Finset.mem_filter.1 hx).1
    exact ⟨(Finset.mem_erase.1 (Finset.mem_erase.1 hxR).2).1, (Finset.mem_erase.1 hxR).1⟩
  have hdj_2_rest : Disjoint (E0 ∪ E1a ∪ E1b) E2 := by
    rw [Finset.disjoint_left]; intro e he1 he2
    rcases Finset.mem_offDiag.1 (Finset.mem_filter.1 he2).1 with ⟨h1, h2, _⟩
    have h1pq := hNpq_no_pq e.1 h1
    have h2pq := hNpq_no_pq e.2 h2
    rcases Finset.mem_union.1 he1 with he1 | he1
    · rcases Finset.mem_union.1 he1 with he0 | he1a
      · simp [E0] at he0; rcases he0 with rfl | rfl
        · exact h1pq.1 rfl
        · exact h1pq.2 rfl
      · rcases Finset.mem_image.1 he1a with ⟨x, _, rfl⟩
        by_cases hxpL : isL x p
        · rw [if_pos hxpL] at h2pq; exact h2pq.2 rfl
        · rw [if_neg hxpL] at h2pq; exact h2pq.1 rfl
    · rcases Finset.mem_image.1 he1 with ⟨x, _, rfl⟩
      by_cases hxpL : isL x p
      · rw [if_pos hxpL] at h1pq; exact h1pq.2 rfl
      · rw [if_neg hxpL] at h1pq; exact h1pq.1 rfl
  have hU_ge : 2 + 2 * #Bad + #E2 ≤ #Uset := by
    have hsub : E0 ∪ E1a ∪ E1b ∪ E2 ⊆ Uset :=
      Finset.union_subset (Finset.union_subset (Finset.union_subset hE0sub hE1asub) hE1bsub) hE2sub
    have hc := Finset.card_le_card hsub
    rw [Finset.card_union_of_disjoint hdj_2_rest,
      Finset.card_union_of_disjoint (Finset.disjoint_union_left.2 ⟨hdj_0_1b, hdj_1a_1b⟩),
      Finset.card_union_of_disjoint hdj_0_1a, hE0c, hE1ac, hE1bc] at hc
    omega
  have hNpqA : Npq ⊆ A :=
    (Finset.filter_subset _ _).trans ((Finset.erase_subset _ _).trans (Finset.erase_subset _ _))
  obtain ⟨W', hW'sub, hW'L, hW'bound⟩ := exists_L_clique_of_sdiff_U A Npq hNpqA
  refine ⟨p, hpA, q, hqA, hpq, hpqU, W', hW'sub.trans hNpqA,
    fun h => (hNpq_no_pq p (hW'sub h)).1 rfl,
    fun h => (hNpq_no_pq q (hW'sub h)).2 rfl,
    ?_, ?_, hW'L, fun x hx => (Finset.mem_filter.1 (hW'sub hx)).2⟩
  · -- 3 ≤ #W'
    change #Uset < #A at hUlt
    change 2 * #Npq ≤ 2 * #W' + #E2 at hW'bound
    omega
  · -- #A ≤ 2 * #W' + 1
    change #Uset < #A at hUlt
    change 2 * #Npq ≤ 2 * #W' + #E2 at hW'bound
    omega

/-- Uniqueness of vertex-induced parameters on an `L`-triangle (size ≥ 3). -/
private lemma vertex_induced_unique_on_three {N : ℕ} (hodd : N % 2 = 1) {A W : Finset (ZMod N)}
    (hv : IsValidMod A) (hW3 : 3 ≤ #W)
    {ε1 C1 ε2 C2 : ZMod N} (hε1 : ε1 = 1 ∨ ε1 = -1) (hε2 : ε2 = 1 ∨ ε2 = -1)
    (hV1 : ∀ x ∈ W, 2 * ε1 * x + C1 ∈ A) (hV2 : ∀ x ∈ W, 2 * ε2 * x + C2 ∈ A) :
    ε1 = ε2 ∧ C1 = C2 := by
  obtain ⟨a, ha⟩ := Finset.card_pos.1 (by omega : 0 < #W)
  have hc2 : 2 ≤ #(W.erase a) := by rw [Finset.card_erase_of_mem ha]; omega
  obtain ⟨b, hb1, c, hc1, hbc⟩ := Finset.one_lt_card.1 (by omega : 1 < #(W.erase a))
  have hb : b ∈ W := (Finset.mem_erase.1 hb1).2
  have hc : c ∈ W := (Finset.mem_erase.1 hc1).2
  have hab : a ≠ b := (Finset.mem_erase.1 hb1).1.symm
  have hac : a ≠ c := (Finset.mem_erase.1 hc1).1.symm
  by_cases heq : ε1 = ε2
  · subst heq
    have hdiff : (2 * ε1 * a + C1) - (2 * ε1 * b + C1) = (2 * ε1 * a + C2) - (2 * ε1 * b + C2) := by ring
    have hne : 2 * ε1 * a + C1 ≠ 2 * ε1 * b + C1 := fun h =>
      hab (mul_two_eps_cancel hodd hε1 (by linear_combination h))
    have hdi := diff_inj_of_valid hodd hv (hV1 a ha) (hV1 b hb) (hV2 a ha) (hV2 b hb) hne hdiff
    exact ⟨rfl, by linear_combination hdi.1⟩
  · exfalso
    have hneg : ε2 = -ε1 := by rcases hε1 with rfl | rfl <;> rcases hε2 with rfl | rfl <;> first | exact absurd rfl heq | ring
    subst hneg
    have hdiff1 : (2 * ε1 * a + C1) - (2 * ε1 * b + C1) = (2 * (-ε1) * b + C2) - (2 * (-ε1) * a + C2) := by ring
    have hne1 : 2 * ε1 * a + C1 ≠ 2 * ε1 * b + C1 := fun h =>
      hab (mul_two_eps_cancel hodd hε1 (by linear_combination h))
    have hdi1 := diff_inj_of_valid hodd hv (hV1 a ha) (hV1 b hb) (hV2 b hb) (hV2 a ha) hne1 hdiff1
    have hdiff2 : (2 * ε1 * a + C1) - (2 * ε1 * c + C1) = (2 * (-ε1) * c + C2) - (2 * (-ε1) * a + C2) := by ring
    have hne2 : 2 * ε1 * a + C1 ≠ 2 * ε1 * c + C1 := fun h =>
      hac (mul_two_eps_cancel hodd hε1 (by linear_combination h))
    have hdi2 := diff_inj_of_valid hodd hv (hV1 a ha) (hV1 c hc) (hV2 c hc) (hV2 a ha) hne2 hdiff2
    exact hbc (mul_two_eps_cancel hodd hε1 (by linear_combination hdi1.1 - hdi2.1))

/-- An `L`-triangle cannot simultaneously be vertex-induced and have a Type-1 outlier. -/
private lemma not_vertex_and_outlier_on_three {N : ℕ} (hodd : N % 2 = 1) {A : Finset (ZMod N)}
    (hv : IsValidMod A) {p a b : ZMod N}
    (_hp : p ∈ A) (_ha : a ∈ A) (_hb : b ∈ A) (hpa : p ≠ a) (_hpb : p ≠ b) (hab : a ≠ b)
    {ε1 C1 ε2 C2 : ZMod N} (hε1 : ε1 = 1 ∨ ε1 = -1) (hε2 : ε2 = 1 ∨ ε2 = -1)
    (hV1 : 2 * ε1 * a + C1 ∈ A ∧ 2 * ε1 * b + C1 ∈ A)
    (hT1 : 4 * ε1 * a + C1 - 2 * ε1 * p ∈ A ∧ 4 * ε1 * b + C1 - 2 * ε1 * p ∈ A)
    (hV2 : 2 * ε2 * p + C2 ∈ A ∧ 2 * ε2 * a + C2 ∈ A ∧ 2 * ε2 * b + C2 ∈ A) : False := by
  by_cases heq : ε1 = ε2
  · subst heq
    have hdiff : (2 * ε1 * a + C1) - (2 * ε1 * b + C1) = (2 * ε1 * a + C2) - (2 * ε1 * b + C2) := by ring
    have hne : 2 * ε1 * a + C1 ≠ 2 * ε1 * b + C1 := fun h =>
      hab (mul_two_eps_cancel hodd hε1 (by linear_combination h))
    have hdi := diff_inj_of_valid hodd hv hV1.1 hV1.2 hV2.2.1 hV2.2.2 hne hdiff
    have hC : C1 = C2 := by linear_combination hdi.1
    subst hC
    -- Now (2*ε1*p + C1) + (4*ε1*a + C1 - 2*ε1*p) = 2 * (2*ε1*a + C1) (3-AP!)
    have h3ap : (2 * ε1 * p + C1) + (4 * ε1 * a + C1 - 2 * ε1 * p) = 2 * (2 * ε1 * a + C1) := by ring
    have h := no_3ap_of_valid_odd hodd hv hV2.1 hT1.1 hV1.1 h3ap
    exact hpa (mul_two_eps_cancel hodd hε1 (by linear_combination h.1))
  · have hneg : ε2 = -ε1 := by rcases hε1 with rfl | rfl <;> rcases hε2 with rfl | rfl <;> first | exact absurd rfl heq | ring
    subst hneg
    have hdiff : (2 * ε1 * a + C1) - (2 * ε1 * b + C1) = (2 * (-ε1) * b + C2) - (2 * (-ε1) * a + C2) := by ring
    have hne : 2 * ε1 * a + C1 ≠ 2 * ε1 * b + C1 := fun h =>
      hab (mul_two_eps_cancel hodd hε1 (by linear_combination h))
    have hdi := diff_inj_of_valid hodd hv hV1.1 hV1.2 hV2.2.2 hV2.2.1 hne hdiff
    -- So 2*ε1*a + C1 = 2*(-ε1)*b + C2 and 2*ε1*b + C1 = 2*(-ε1)*a + C2.
    -- Compare 2*ε1*(p - a): (2*ε1*a+C1) - t(a) = (2*(-ε1)*a+C2) - (2*(-ε1)*p+C2)!
    have hdiff2 : (2 * ε1 * a + C1) - (4 * ε1 * a + C1 - 2 * ε1 * p) =
        (2 * (-ε1) * a + C2) - (2 * (-ε1) * p + C2) := by ring
    have hne2 : 2 * ε1 * a + C1 ≠ 4 * ε1 * a + C1 - 2 * ε1 * p := fun h =>
      hpa (mul_two_eps_cancel hodd hε1 (by linear_combination h))
    have hdi2 := diff_inj_of_valid hodd hv hV1.1 hT1.1 hV2.2.1 hV2.1 hne2 hdiff2
    -- hdi2.1: 2*ε1*a + C1 = 2*(-ε1)*a + C2 = 2*ε1*b + C1 => a = b!
    exact hab (mul_two_eps_cancel hodd hε1 (by linear_combination hdi2.1 - hdi.2))

/-- Uniqueness of the outlier (and parameters) on an `L`-triangle. -/
private lemma outlier_unique_on_three {N : ℕ} (hodd : N % 2 = 1) {A : Finset (ZMod N)}
    (hv : IsValidMod A) {p1 p2 c : ZMod N}
    (hp1 : p1 ∈ A) (hp2 : p2 ∈ A) (hc : c ∈ A)
    (h12 : p1 ≠ p2) (h1c : p1 ≠ c) (h2c : p2 ≠ c)
    {ε1 C1 ε2 C2 : ZMod N} (hε1 : ε1 = 1 ∨ ε1 = -1) (hε2 : ε2 = 1 ∨ ε2 = -1)
    (hV1 : 2 * ε1 * p2 + C1 ∈ A ∧ 2 * ε1 * c + C1 ∈ A)
    (hT1 : 4 * ε1 * p2 + C1 - 2 * ε1 * p1 ∈ A ∧ 4 * ε1 * c + C1 - 2 * ε1 * p1 ∈ A)
    (hV2 : 2 * ε2 * p1 + C2 ∈ A ∧ 2 * ε2 * c + C2 ∈ A)
    (hT2 : 4 * ε2 * p1 + C2 - 2 * ε2 * p2 ∈ A ∧ 4 * ε2 * c + C2 - 2 * ε2 * p2 ∈ A) : False := by
  -- Edge (p2, c): 2*(p2-c) has diff s1(p2)-s1(c) (eps1) and s2(c)-t2(c) (eps2)!
  -- Edge (p1, p2): 2*(p1-p2) has diff s1(p2)-t1(p2) (eps1) and t2(p1)-s2(p1) (eps2)!
  by_cases heq : ε1 = ε2
  · subst heq
    have hdiff_2c : (2 * ε1 * p2 + C1) - (2 * ε1 * c + C1) =
        (2 * ε1 * c + C2) - (4 * ε1 * c + C2 - 2 * ε1 * p2) := by ring
    have hne_2c : 2 * ε1 * p2 + C1 ≠ 2 * ε1 * c + C1 := fun h =>
      h2c (mul_two_eps_cancel hodd hε1 (by linear_combination h))
    have hdi_2c := diff_inj_of_valid hodd hv hV1.1 hV1.2 hV2.2 hT2.2 hne_2c hdiff_2c
    have hdiff_12 : (2 * ε1 * p2 + C1) - (4 * ε1 * p2 + C1 - 2 * ε1 * p1) =
        (4 * ε1 * p1 + C2 - 2 * ε1 * p2) - (2 * ε1 * p1 + C2) := by ring
    have hne_12 : 2 * ε1 * p2 + C1 ≠ 4 * ε1 * p2 + C1 - 2 * ε1 * p1 := fun h =>
      h12 (mul_two_eps_cancel hodd hε1 (by linear_combination h))
    have hdi_12 := diff_inj_of_valid hodd hv hV1.1 hT1.1 hT2.1 hV2.1 hne_12 hdiff_12
    -- From hdi_2c.1: 2*ε1*p2 + C1 = 2*ε1*c + C2; from hdi_12.1: 2*ε1*p2 + C1 = 4*ε1*p1 + C2 - 2*ε1*p2
    -- => c + p2 = 2*p1 (3-AP!)
    have h3ap : c + p2 = 2 * p1 := mul_two_eps_cancel hodd hε1 (by linear_combination hdi_12.1 - hdi_2c.1)
    have h := no_3ap_of_valid_odd hodd hv hc hp2 hp1 h3ap
    exact h1c h.1.symm
  · have hneg : ε2 = -ε1 := by rcases hε1 with rfl | rfl <;> rcases hε2 with rfl | rfl <;> first | exact absurd rfl heq | ring
    subst hneg
    have hdiff_2c : (2 * ε1 * p2 + C1) - (2 * ε1 * c + C1) =
        (4 * (-ε1) * c + C2 - 2 * (-ε1) * p2) - (2 * (-ε1) * c + C2) := by ring
    have hne_2c : 2 * ε1 * p2 + C1 ≠ 2 * ε1 * c + C1 := fun h =>
      h2c (mul_two_eps_cancel hodd hε1 (by linear_combination h))
    have hdi_2c := diff_inj_of_valid hodd hv hV1.1 hV1.2 hT2.2 hV2.2 hne_2c hdiff_2c
    have hdiff_12 : (2 * ε1 * p2 + C1) - (4 * ε1 * p2 + C1 - 2 * ε1 * p1) =
        (2 * (-ε1) * p1 + C2) - (4 * (-ε1) * p1 + C2 - 2 * (-ε1) * p2) := by ring
    have hne_12 : 2 * ε1 * p2 + C1 ≠ 4 * ε1 * p2 + C1 - 2 * ε1 * p1 := fun h =>
      h12 (mul_two_eps_cancel hodd hε1 (by linear_combination h))
    have hdi_12 := diff_inj_of_valid hodd hv hV1.1 hT1.1 hV2.1 hT2.1 hne_12 hdiff_12
    -- hdi_2c.1: 2*ε1*p2 + C1 = -4*ε1*c + C2 + 2*ε1*p2 => C1 = C2 - 4*ε1*c
    -- hdi_12.1: 2*ε1*p2 + C1 = -2*ε1*p1 + C2 => 2*ε1*p2 - 4*ε1*c = -2*ε1*p1 => p1 + p2 = 2*c (3-AP!)
    have h3ap : p1 + p2 = 2 * c := mul_two_eps_cancel hodd hε1 (by linear_combination hdi_12.1 - hdi_2c.1)
    have h := no_3ap_of_valid_odd hodd hv hp1 hp2 hc h3ap
    exact h12 (by rw [h.1, h.2])

/-- Core dichotomy on a `U`-edge `(p, q)` with an `L`-clique `W'` (`#W' ≥ 3`) of common `L`-neighbors:
WLOG `W' ∪ {q}` is vertex-induced `(ε, C)` and `p` is a Type-1 outlier of `W' ∪ {p}` with the same `(ε, C)`. -/
private lemma clique_dichotomy_of_U_edge {N : ℕ} (hodd : N % 2 = 1) {A W' : Finset (ZMod N)}
    (hv : IsValidMod A) (hW'A : W' ⊆ A) (hW'3 : 3 ≤ #W')
    {p q : ZMod N} (hpA : p ∈ A) (hqA : q ∈ A) (hpq : p ≠ q) (hpW : p ∉ W') (hqW : q ∉ W')
    (hpqU : ¬ ∃ u ∈ A, ∃ v ∈ A, 2 * (p - q) = u - v)
    (hW'L : ∀ x ∈ W', ∀ y ∈ W', x ≠ y → ∃ u ∈ A, ∃ v ∈ A, 2 * (x - y) = u - v)
    (hW'pq : ∀ x ∈ W', (∃ u ∈ A, ∃ v ∈ A, 2 * (x - p) = u - v) ∧
                       (∃ u ∈ A, ∃ v ∈ A, 2 * (x - q) = u - v)) :
    ∃ p' q' : ZMod N, ((p' = p ∧ q' = q) ∨ (p' = q ∧ q' = p)) ∧
      ∃ ε : ZMod N, (ε = 1 ∨ ε = -1) ∧ ∃ C : ZMod N,
        (∀ x ∈ insert q' W', 2 * ε * x + C ∈ A) ∧
        (∀ x ∈ W', 4 * ε * x + C - 2 * ε * p' ∈ A) := by
  classical
  -- Step 1: Prove W' itself MUST be vertex-induced (cannot have an outlier r ∈ W')!
  have hW'_vertex : ∃ ε : ZMod N, (ε = 1 ∨ ε = -1) ∧ ∃ C : ZMod N, ∀ x ∈ W', 2 * ε * x + C ∈ A := by
    rcases L_clique_class hodd hv W' hW'A hW'3 hW'L with hV | ⟨r, hrW', ε, hε, C, hV, hT⟩
    · exact hV
    · exfalso
      -- Apply L_clique_class to W_p = insert p W' and W_q = insert q W'
      let Wp := insert p W'
      let Wq := insert q W'
      have hWpL : ∀ x ∈ Wp, ∀ y ∈ Wp, x ≠ y → ∃ u ∈ A, ∃ v ∈ A, 2 * (x - y) = u - v := by
        intro x hx y hy hxy
        rcases Finset.mem_insert.1 hx with rfl | hx' <;> rcases Finset.mem_insert.1 hy with rfl | hy'
        · exact absurd rfl hxy
        · exact isLEdge_symm (hW'pq y hy').1
        · exact (hW'pq x hx').1
        · exact hW'L x hx' y hy' hxy
      have hWqL : ∀ x ∈ Wq, ∀ y ∈ Wq, x ≠ y → ∃ u ∈ A, ∃ v ∈ A, 2 * (x - y) = u - v := by
        intro x hx y hy hxy
        rcases Finset.mem_insert.1 hx with rfl | hx' <;> rcases Finset.mem_insert.1 hy with rfl | hy'
        · exact absurd rfl hxy
        · exact isLEdge_symm (hW'pq y hy').2
        · exact (hW'pq x hx').2
        · exact hW'L x hx' y hy' hxy
      have hWpc : 3 ≤ #Wp := by rw [Finset.card_insert_of_notMem hpW]; omega
      have hWqc : 3 ≤ #Wq := by rw [Finset.card_insert_of_notMem hqW]; omega
      obtain ⟨a, ha1, b, hb1, hab⟩ := Finset.one_lt_card.1 (by
        rw [Finset.card_erase_of_mem hrW']; omega : 1 < #(W'.erase r))
      have haW' : a ∈ W' := (Finset.mem_erase.1 ha1).2
      have hbW' : b ∈ W' := (Finset.mem_erase.1 hb1).2
      have hra : r ≠ a := (Finset.mem_erase.1 ha1).1.symm
      have hrb : r ≠ b := (Finset.mem_erase.1 hb1).1.symm
      -- Helper: any L-clique W_ext containing W' must have r as its outlier with (ε', C') matching (ε, C) on {a, b}, so its new vertex x has 2*ε'*x + C' ∈ A!
      have force_ext : ∀ {z : ZMod N}, z ∈ A → z ∉ W' →
          (∀ x ∈ insert z W', ∀ y ∈ insert z W', x ≠ y → ∃ u ∈ A, ∃ v ∈ A, 2 * (x - y) = u - v) →
          ∃ ε' : ZMod N, (ε' = 1 ∨ ε' = -1) ∧ ∃ C' : ZMod N,
            (∀ x ∈ (insert z W').erase r, 2 * ε' * x + C' ∈ A) ∧
            (∀ x ∈ (insert z W').erase r, 4 * ε' * x + C' - 2 * ε' * r ∈ A) := by
        intro z hzA hzW' hWzL
        have hWzc : 3 ≤ #(insert z W') := by rw [Finset.card_insert_of_notMem hzW']; omega
        rcases L_clique_class hodd hv (insert z W') (Finset.insert_subset hzA hW'A) hWzc hWzL with
          ⟨ε', hε', C', hV'⟩ | ⟨r', hr'W, ε', hε', C', hV', hT'⟩
        · exact absurd (not_vertex_and_outlier_on_three hodd hv (hW'A hrW') (hW'A haW') (hW'A hbW')
            hra hrb hab hε hε' ⟨hV a ha1, hV b hb1⟩ ⟨hT a ha1, hT b hb1⟩
            ⟨hV' r (Finset.mem_insert_of_mem hrW'), hV' a (Finset.mem_insert_of_mem haW'),
             hV' b (Finset.mem_insert_of_mem hbW')⟩) id
        · by_cases hrr' : r' = r
          · subst hrr'; exact ⟨ε', hε', C', hV', hT'⟩
          · exfalso
            -- r' ≠ r: if r' ∈ {a, b}, say r' = a, then {r, a, b} has two distinct outliers r and a!
            -- If r' ∉ {a, b}, then {r, a, b} ⊆ (insert z W').erase r', so {r, a, b} is vertex-induced!
            by_cases hr'a : r' = a
            · subst r'
              exact outlier_unique_on_three hodd hv (hW'A hrW') (hW'A haW') (hW'A hbW')
                hra hrb hab hε hε' ⟨hV a ha1, hV b hb1⟩ ⟨hT a ha1, hT b hb1⟩
                ⟨hV' r (Finset.mem_erase.2 ⟨hra, Finset.mem_insert_of_mem hrW'⟩),
                 hV' b (Finset.mem_erase.2 ⟨hab.symm, Finset.mem_insert_of_mem hbW'⟩)⟩
                ⟨hT' r (Finset.mem_erase.2 ⟨hra, Finset.mem_insert_of_mem hrW'⟩),
                 hT' b (Finset.mem_erase.2 ⟨hab.symm, Finset.mem_insert_of_mem hbW'⟩)⟩
            by_cases hr'b : r' = b
            · subst r'
              exact outlier_unique_on_three hodd hv (hW'A hrW') (hW'A hbW') (hW'A haW')
                hrb hra hab.symm hε hε' ⟨hV b hb1, hV a ha1⟩ ⟨hT b hb1, hT a ha1⟩
                ⟨hV' r (Finset.mem_erase.2 ⟨hrb, Finset.mem_insert_of_mem hrW'⟩),
                 hV' a (Finset.mem_erase.2 ⟨hab, Finset.mem_insert_of_mem haW'⟩)⟩
                ⟨hT' r (Finset.mem_erase.2 ⟨hrb, Finset.mem_insert_of_mem hrW'⟩),
                 hT' a (Finset.mem_erase.2 ⟨hab, Finset.mem_insert_of_mem haW'⟩)⟩
            exact not_vertex_and_outlier_on_three hodd hv (hW'A hrW') (hW'A haW') (hW'A hbW')
              hra hrb hab hε hε' ⟨hV a ha1, hV b hb1⟩ ⟨hT a ha1, hT b hb1⟩
              ⟨hV' r (Finset.mem_erase.2 ⟨Ne.symm hrr', Finset.mem_insert_of_mem hrW'⟩),
               hV' a (Finset.mem_erase.2 ⟨Ne.symm hr'a, Finset.mem_insert_of_mem haW'⟩),
               hV' b (Finset.mem_erase.2 ⟨Ne.symm hr'b, Finset.mem_insert_of_mem hbW'⟩)⟩
      obtain ⟨εp, hεp, Cp, hVp, hTp⟩ := force_ext hpA hpW hWpL
      obtain ⟨εq, hεq, Cq, hVq, hTq⟩ := force_ext hqA hqW hWqL
      -- Both (εp, Cp) and (εq, Cq) agree with (ε, C) on outlier r + {a, b}!
      have param_eq : ∀ {ε' C' : ZMod N}, (ε' = 1 ∨ ε' = -1) →
          2 * ε' * a + C' ∈ A → 2 * ε' * b + C' ∈ A →
          4 * ε' * a + C' - 2 * ε' * r ∈ A → 4 * ε' * b + C' - 2 * ε' * r ∈ A →
          ε' = ε ∧ C' = C := by
        intro ε' C' hε' ha' hb' hta' htb'
        by_cases he : ε' = ε
        · subst he
          have hdiff : (2 * ε' * a + C') - (2 * ε' * b + C') = (2 * ε' * a + C) - (2 * ε' * b + C) := by ring
          have hne : 2 * ε' * a + C' ≠ 2 * ε' * b + C' := fun h =>
            hab (mul_two_eps_cancel hodd hε' (by linear_combination h))
          have hdi := diff_inj_of_valid hodd hv ha' hb' (hV a ha1) (hV b hb1) hne hdiff
          exact ⟨rfl, by linear_combination hdi.1⟩
        · exfalso
          have hneg : ε' = -ε := by rcases hε with rfl | rfl <;> rcases hε' with rfl | rfl <;> first | exact absurd rfl he | ring
          subst hneg
          have hdiff : (2 * ε * a + C) - (2 * ε * b + C) = (2 * (-ε) * b + C') - (2 * (-ε) * a + C') := by ring
          have hne : 2 * ε * a + C ≠ 2 * ε * b + C := fun h =>
            hab (mul_two_eps_cancel hodd hε (by linear_combination h))
          have hdi := diff_inj_of_valid hodd hv (hV a ha1) (hV b hb1) hb' ha' hne hdiff
          have hdiff2 : (2 * ε * a + C) - (4 * ε * a + C - 2 * ε * r) =
              (4 * (-ε) * a + C' - 2 * (-ε) * r) - (2 * (-ε) * a + C') := by ring
          have hne2 : 2 * ε * a + C ≠ 4 * ε * a + C - 2 * ε * r := fun h =>
            hra (mul_two_eps_cancel hodd hε (by linear_combination h))
          have hdi2 := diff_inj_of_valid hodd hv (hV a ha1) (hT a ha1) hta' ha' hne2 hdiff2
          -- hdi2.2: 4*ε*a + C - 2*ε*r = 2*(-ε)*a + C' = 2*ε*b + C => a + b = r? Wait: 2*(2*a - r) = 2*b => b + r = 2*a (3-AP!)
          have h3ap : b + r = 2 * a := mul_two_eps_cancel hodd hε (by linear_combination hdi.2 - hdi2.2)
          have h := no_3ap_of_valid_odd hodd hv (hW'A hbW') (hW'A hrW') (hW'A haW') h3ap
          exact hab h.1.symm
      have hp_eq := param_eq hεp
        (hVp a (Finset.mem_erase.2 ⟨hra.symm, Finset.mem_insert_of_mem haW'⟩))
        (hVp b (Finset.mem_erase.2 ⟨hrb.symm, Finset.mem_insert_of_mem hbW'⟩))
        (hTp a (Finset.mem_erase.2 ⟨hra.symm, Finset.mem_insert_of_mem haW'⟩))
        (hTp b (Finset.mem_erase.2 ⟨hrb.symm, Finset.mem_insert_of_mem hbW'⟩))
      have hq_eq := param_eq hεq
        (hVq a (Finset.mem_erase.2 ⟨hra.symm, Finset.mem_insert_of_mem haW'⟩))
        (hVq b (Finset.mem_erase.2 ⟨hrb.symm, Finset.mem_insert_of_mem hbW'⟩))
        (hTq a (Finset.mem_erase.2 ⟨hra.symm, Finset.mem_insert_of_mem haW'⟩))
        (hTq b (Finset.mem_erase.2 ⟨hrb.symm, Finset.mem_insert_of_mem hbW'⟩))
      rw [hp_eq.1, hp_eq.2] at hVp
      rw [hq_eq.1, hq_eq.2] at hVq
      have hspA : 2 * ε * p + C ∈ A := hVp p (Finset.mem_erase.2 ⟨fun h => hpW (h ▸ hrW'), Finset.mem_insert_self p W'⟩)
      have hsqA : 2 * ε * q + C ∈ A := hVq q (Finset.mem_erase.2 ⟨fun h => hqW (h ▸ hrW'), Finset.mem_insert_self q W'⟩)
      rcases hε with rfl | rfl
      · exact hpqU ⟨2 * 1 * p + C, hspA, 2 * 1 * q + C, hsqA, by ring⟩
      · exact hpqU ⟨2 * (-1) * q + C, hsqA, 2 * (-1) * p + C, hspA, by ring⟩
  -- Step 2: W' is vertex-induced (ε, C). Extend by p and by q via L_clique_extend_vertex!
  rcases hW'_vertex with ⟨ε, hε, C, hV⟩
  rcases L_clique_extend_vertex hodd hv hW'A hW'3 hε hV hpA hpW
      (fun x hx => isLEdge_symm (hW'pq x hx).1) with hpV | hpT
  · rcases L_clique_extend_vertex hodd hv hW'A hW'3 hε hV hqA hqW
        (fun x hx => isLEdge_symm (hW'pq x hx).2) with hqV | hqT
    · exfalso
      rcases hε with rfl | rfl
      · exact hpqU ⟨2 * 1 * p + C, hpV, 2 * 1 * q + C, hqV, by ring⟩
      · exact hpqU ⟨2 * (-1) * q + C, hqV, 2 * (-1) * p + C, hpV, by ring⟩
    · refine ⟨q, p, Or.inr ⟨rfl, rfl⟩, ε, hε, C, ?_, hqT⟩
      intro x hx; rcases Finset.mem_insert.1 hx with rfl | hx
      · exact hpV
      · exact hV x hx
  · rcases L_clique_extend_vertex hodd hv hW'A hW'3 hε hV hqA hqW
        (fun x hx => isLEdge_symm (hW'pq x hx).2) with hqV | hqT
    · refine ⟨p, q, Or.inl ⟨rfl, rfl⟩, ε, hε, C, ?_, hpT⟩
      intro x hx; rcases Finset.mem_insert.1 hx with rfl | hx
      · exact hqV
      · exact hV x hx
    · exfalso
      obtain ⟨x0, hx0⟩ := Finset.card_pos.1 (by omega : 0 < #W')
      rcases hε with rfl | rfl
      · exact hpqU ⟨4 * 1 * x0 + C - 2 * 1 * q, hqT x0 hx0, 4 * 1 * x0 + C - 2 * 1 * p, hpT x0 hx0, by ring⟩
      · exact hpqU ⟨4 * (-1) * x0 + C - 2 * (-1) * p, hpT x0 hx0, 4 * (-1) * x0 + C - 2 * (-1) * q, hqT x0 hx0, by ring⟩

/-- Kill the tight `U`-Gap boundary case `A = S ⊔ T` for `ε = -1` (`3 ≤ #W'`). -/
private lemma kill_outlier_tight_neg {N : ℕ} (hodd : N % 2 = 1) {A W' : Finset (ZMod N)}
    (hv : IsValidMod A) (hW'A : W' ⊆ A) (hW'3 : 3 ≤ #W')
    {p q C : ZMod N} (hpA : p ∈ A) (hqA : q ∈ A) (hpq : p ≠ q) (hpW : p ∉ W') (hqW : q ∉ W')
    (hV : ∀ x ∈ insert q W', 2 * (-1 : ZMod N) * x + C ∈ A)
    (hT : ∀ x ∈ W', 4 * (-1 : ZMod N) * x + C - 2 * (-1 : ZMod N) * p ∈ A)
    (htight : #A ≤ 2 * #W' + 1) : False := by
  classical
  let s : ZMod N → ZMod N := fun x => C - 2 * x
  let t : ZMod N → ZMod N := fun x => C + 2 * p - 4 * x
  let S := (insert q W').image s
  let T := W'.image t
  have hs_eq : ∀ x, 2 * (-1 : ZMod N) * x + C = s x := fun x => by dsimp [s]; ring
  have ht_eq : ∀ x, 4 * (-1 : ZMod N) * x + C - 2 * (-1 : ZMod N) * p = t x := fun x => by dsimp [t]; ring
  have hsA : ∀ x ∈ insert q W', s x ∈ A := fun x hx => (hs_eq x) ▸ hV x hx
  have htA : ∀ x ∈ W', t x ∈ A := fun x hx => (ht_eq x) ▸ hT x hx
  have hs_inj : Function.Injective s := fun a b h =>
    mul_two_cancel hodd (by dsimp [s] at h; linear_combination -h)
  have ht_inj : Function.Injective t := fun a b h =>
    mul_two_cancel hodd (mul_two_cancel hodd (by dsimp [t] at h; linear_combination -h))
  have hdj : Disjoint S T := by
    have h := outlier_disjoint_S_T (C := C) hodd hv (Finset.insert_subset hqA hW'A) hW'A hpA
      (fun h' => by rcases Finset.mem_insert.1 h' with rfl | h'; exact hpq rfl; exact hpW h') (Or.inr rfl)
    have eS : (insert q W').image (fun x => 2 * (-1 : ZMod N) * x + C) = S :=
      Finset.image_congr fun x _ => hs_eq x
    have eT : W'.image (fun y => 4 * (-1 : ZMod N) * y + C - 2 * (-1 : ZMod N) * p) = T :=
      Finset.image_congr fun x _ => ht_eq x
    rw [eS, eT] at h; exact h
  have hSc : #S = #W' + 1 := by rw [Finset.card_image_of_injective _ hs_inj, Finset.card_insert_of_notMem hqW]
  have hTc : #T = #W' := Finset.card_image_of_injective _ ht_inj
  have hSTsub : S ∪ T ⊆ A := Finset.union_subset
    (fun g hg => by rcases Finset.mem_image.1 hg with ⟨x, hx, rfl⟩; exact hsA x hx)
    (fun g hg => by rcases Finset.mem_image.1 hg with ⟨x, hx, rfl⟩; exact htA x hx)
  have hSTeq : S ∪ T = A := Finset.eq_of_subset_of_card_le hSTsub
    (by rw [Finset.card_union_of_disjoint hdj, hSc, hTc]; omega)
  -- Step 1: W' ∩ S = ∅, hence W' = T!
  have hW'_sub_T : W' ⊆ T := by
    intro x hxW'
    have hxST : x ∈ S ∪ T := hSTeq.symm ▸ hW'A hxW'
    rcases Finset.mem_union.1 hxST with hxS | hxT
    · exfalso
      rcases Finset.mem_image.1 hxS with ⟨y, hy, hsy⟩
      by_cases hxy : x = y
      · subst hxy
        have h3ap : x + t x = 2 * p := by dsimp [s, t] at hsy ⊢; linear_combination hsy
        have h := no_3ap_of_valid_odd hodd hv (hW'A hxW') (htA x hxW') hpA h3ap
        exact hpW (h.1 ▸ hxW')
      · have h3ap : x + s x = 2 * y := by dsimp [s] at hsy ⊢; linear_combination hsy
        have hyA : y ∈ A := (Finset.insert_subset hqA hW'A) hy
        have h := no_3ap_of_valid_odd hodd hv (hW'A hxW') (hsA x (Finset.mem_insert_of_mem hxW')) hyA h3ap
        exact hxy h.1
    · exact hxT
  have hW'eqT : W' = T := Finset.eq_of_subset_of_card_le hW'_sub_T (by rw [hTc])
  -- Step 2: Every x ∈ W' satisfies t x = x!
  have ht_fix : ∀ x ∈ W', t x = x := by
    intro x hxW'
    have hxT : x ∈ T := hW'eqT ▸ hxW'
    rcases Finset.mem_image.1 hxT with ⟨y, hyW', hty⟩
    by_cases hxy : x = y
    · subst hxy; exact hty
    · exfalso
      -- 2 * y + s x = x + s y + t x (no_two_plus_one_eq_three)!
      have heq : 2 * y + s x = x + s y + t x := by dsimp [s, t] at hty ⊢; linear_combination -hty
      have hx_ne_sy : x ≠ s y := fun h =>
        Finset.disjoint_left.1 hdj (Finset.mem_image_of_mem s (Finset.mem_insert_of_mem hyW'))
          (h ▸ (hW'eqT ▸ hxW'))
      have hsy_ne_tx : s y ≠ t x := fun h =>
        Finset.disjoint_left.1 hdj (Finset.mem_image_of_mem s (Finset.mem_insert_of_mem hyW'))
          (h ▸ Finset.mem_image_of_mem t hxW')
      have hx_ne_tx : x ≠ t x := fun h => hxy (ht_inj (hty.trans h)).symm
      exact no_two_plus_one_eq_three hv (hW'A hyW') (hsA x (Finset.mem_insert_of_mem hxW'))
        (hW'A hxW') (hsA y (Finset.mem_insert_of_mem hyW')) (htA x hxW')
        hx_ne_sy hx_ne_tx hsy_ne_tx heq
  -- Step 3: q ∈ S ⇒ q = s q; p ∈ S ⇒ p = s x1 for some x1 ∈ W'!
  have hqS : q ∈ S := by
    have hqST : q ∈ S ∪ T := hSTeq.symm ▸ hqA
    exact (Finset.mem_union.1 hqST).resolve_right (by rw [← hW'eqT]; exact hqW)
  have hq_sq : q = s q := by
    rcases Finset.mem_image.1 hqS with ⟨y, hy, hsy⟩
    rcases Finset.mem_insert.1 hy with rfl | hyW'
    · exact hsy.symm
    · exfalso
      -- q = s y => s q + t y = 2 * p (3-AP!)
      have h3ap : s q + t y = 2 * p := by dsimp [s, t] at hsy ⊢; linear_combination 2 * hsy
      have h := no_3ap_of_valid_odd hodd hv (hsA q (Finset.mem_insert_self q W')) (htA y hyW') hpA h3ap
      have hty_fix := ht_fix y hyW'
      rw [hty_fix] at h
      exact hpW (h.2 ▸ hyW')
  have hpS : p ∈ S := by
    have hpST : p ∈ S ∪ T := hSTeq.symm ▸ hpA
    exact (Finset.mem_union.1 hpST).resolve_right (by rw [← hW'eqT]; exact hpW)
  rcases Finset.mem_image.1 hpS with ⟨x1, hx1_ins, hsx1⟩
  have hx1W' : x1 ∈ W' := by
    rcases Finset.mem_insert.1 hx1_ins with rfl | hx1W'
    · exact absurd (hq_sq.trans hsx1) hpq.symm
    · exact hx1W'
  -- Step 4: Pick two other distinct x2, x3 ∈ W'.erase x1 => 2*s x2 + 2*s x3 = x1 + x2 + x3 + p!
  obtain ⟨x2, hx2', x3, hx3', h23⟩ := Finset.one_lt_card.1 (by
    rw [Finset.card_erase_of_mem hx1W']; omega : 1 < #(W'.erase x1))
  have hx2W' : x2 ∈ W' := (Finset.mem_erase.1 hx2').2
  have hx3W' : x3 ∈ W' := (Finset.mem_erase.1 hx3').2
  have h12 : x1 ≠ x2 := (Finset.mem_erase.1 hx2').1.symm
  have h13 : x1 ≠ x3 := (Finset.mem_erase.1 hx3').1.symm
  have h1p : x1 ≠ p := fun h => hpW (h ▸ hx1W')
  have h2p : x2 ≠ p := fun h => hpW (h ▸ hx2W')
  have h3p : x3 ≠ p := fun h => hpW (h ▸ hx3W')
  have hf1 := ht_fix x1 hx1W'
  have hf2 := ht_fix x2 hx2W'
  have hf3 := ht_fix x3 hx3W'
  have heq4 : 2 * s x2 + 2 * s x3 = x1 + x2 + x3 + p := by
    dsimp [s, t] at hf1 hf2 hf3 hsx1 ⊢
    linear_combination -hf1 + hf2 + hf3 + 3 * hsx1
  let P : Multiset (ZMod N) := {s x2, s x2, s x3, s x3}
  let Q : Finset (ZMod N) := {x1, x2, x3, p}
  have hPA : ∀ z ∈ P, z ∈ A := by
    intro z hz; simp [P] at hz
    rcases hz with rfl | rfl
    · exact hsA x2 (Finset.mem_insert_of_mem hx2W')
    · exact hsA x3 (Finset.mem_insert_of_mem hx3W')
  have hQA : Q ⊆ A := by
    intro z hz; simp [Q] at hz
    rcases hz with rfl | rfl | rfl | rfl
    · exact hW'A hx1W'
    · exact hW'A hx2W'
    · exact hW'A hx3W'
    · exact hpA
  have hQcard : #Q = 4 := by
    simp [Q, Finset.card_insert_of_notMem, h12, h13, h1p, h23, h2p, h3p]
  have hQsum : ∑ z ∈ Q, z = x1 + x2 + x3 + p := by
    simp [Q, Finset.sum_insert, h12, h13, h1p, h23, h2p, h3p]; ring
  have hmeq := multiset_eq_of_valid hv P hPA Q hQA (by rw [hQcard]; simp [P])
    (by rw [hQsum]; simp [P]; linear_combination heq4)
  have hcnt : P.count (s x2) = Q.val.count (s x2) := by rw [hmeq]
  have h1 : 2 ≤ P.count (s x2) := by simp [P]
  have h2 : Q.val.count (s x2) ≤ 1 := Multiset.nodup_iff_count_le_one.1 Q.nodup (s x2)
  omega

/-- Path decomposition helper for an injective map `t` on finite `W'` with no cycles inside `W'`
and at most one element `x0 ∈ W'` outside `t(W')`. -/
private lemma finset_path_of_no_cycle {α : Type*} [DecidableEq α]
    {W' : Finset α} {t : α → α} (ht_inj : Function.Injective t)
    {x0 : α} (hx0 : x0 ∈ W')
    (hcov : ∀ x ∈ W', x ≠ x0 → ∃ y ∈ W', t y = x)
    (hno_cyc : ∀ C : Finset α, C ⊆ W' → C.Nonempty → (∀ x ∈ C, t x ∈ C) → False) :
    (∀ k < #W', t^[k] x0 ∈ W') ∧
    t^[#W'] x0 ∉ W' ∧
    Set.InjOn (fun k => t^[k] x0) (Finset.range #W' : Set ℕ) ∧
    (Finset.range #W').image (fun k => t^[k] x0) = W' := by
  classical
  -- Helper: any collision t^[i] x0 = t^[j] x0 (i < j) with all iterates < j in W' gives a cycle!
  have kill_collision : ∀ i j : ℕ, i < j → (∀ k < j, t^[k] x0 ∈ W') → t^[i] x0 = t^[j] x0 → False := by
    intro i j hlt hkin hij_eq
    let C := (Finset.Ico i j).image (fun k => t^[k] x0)
    apply hno_cyc C
    · intro y hy; rcases Finset.mem_image.1 hy with ⟨k, hk, rfl⟩
      exact hkin k (Finset.mem_Ico.1 hk).2
    · exact ⟨t^[i] x0, Finset.mem_image.2 ⟨i, Finset.mem_Ico.2 ⟨le_refl i, hlt⟩, rfl⟩⟩
    · intro y hy; rcases Finset.mem_image.1 hy with ⟨k, hk, rfl⟩
      rcases Finset.mem_Ico.1 hk with ⟨hik, hkj⟩
      by_cases hk1 : k + 1 = j
      · refine Finset.mem_image.2 ⟨i, Finset.mem_Ico.2 ⟨le_refl i, hlt⟩, ?_⟩
        rw [hij_eq, ← hk1, Function.iterate_succ_apply']
      · refine Finset.mem_image.2 ⟨k + 1, Finset.mem_Ico.2 ⟨by omega, by omega⟩, ?_⟩
        rw [Function.iterate_succ_apply']
  -- Step 1: ∃ k ≤ #W', t^[k] x0 ∉ W' (otherwise by pigeonhole on #W'+1 values, we get a cycle!)
  have hex_out : ∃ k : ℕ, t^[k] x0 ∉ W' := by
    by_contra hall
    push Not at hall
    have hsub : (Finset.range (#W' + 1)).image (fun k => t^[k] x0) ⊆ W' := by
      intro y hy; rcases Finset.mem_image.1 hy with ⟨k, _, rfl⟩; exact hall k
    have hnotinj : ¬ Set.InjOn (fun k => t^[k] x0) (Finset.range (#W' + 1) : Set ℕ) := by
      intro hinj
      have hcard := Finset.card_le_card hsub
      rw [Finset.card_image_of_injOn hinj, Finset.card_range] at hcard; omega
    rw [Set.InjOn] at hnotinj
    push Not at hnotinj
    rcases hnotinj with ⟨i, _, j, _, hij_eq, hij_ne⟩
    rcases lt_or_gt_of_ne hij_ne with hlt | hlt
    · exact kill_collision i j hlt (fun k _ => hall k) hij_eq
    · exact kill_collision j i hlt (fun k _ => hall k) hij_eq.symm
  let m := Nat.find hex_out
  have hm_out : t^[m] x0 ∉ W' := Nat.find_spec hex_out
  have hm_in : ∀ k < m, t^[k] x0 ∈ W' := fun k hk => by
    by_contra h; exact Nat.find_min hex_out hk h
  have hm_pos : 0 < m := by
    by_contra h0; have : m = 0 := by omega
    rw [this] at hm_out; exact hm_out hx0
  -- Step 2: k ↦ t^[k] x0 is injective on range m (otherwise cycle!)
  have hm_inj : Set.InjOn (fun k => t^[k] x0) (Finset.range m : Set ℕ) := by
    intro i hi j hj hij_eq
    by_contra hij_ne
    rw [Finset.mem_coe, Finset.mem_range] at hi hj
    rcases lt_or_gt_of_ne hij_ne with hlt | hlt
    · exact kill_collision i j hlt (fun k hk => hm_in k (by omega)) hij_eq
    · exact kill_collision j i hlt (fun k hk => hm_in k (by omega)) hij_eq.symm
  -- Step 3: P := (range m).image (t^[·] x0) equals W' (otherwise W' \ P is nonempty and t-closed!)
  let P := (Finset.range m).image (fun k => t^[k] x0)
  have hPsub : P ⊆ W' := fun y hy => by
    rcases Finset.mem_image.1 hy with ⟨k, hk, rfl⟩; exact hm_in k (Finset.mem_range.1 hk)
  have hPeq : P = W' := by
    by_contra hne
    let R := W' \ P
    have hRne : R.Nonempty := Finset.sdiff_nonempty.2 (fun h => hne (Finset.Subset.antisymm hPsub h))
    -- Every x ∈ R has a preimage y ∈ R (so R ⊆ R.image t, hence R.image t = R, so t maps R into R!)
    have hRsub_img : R ⊆ R.image t := by
      intro x hxR
      rcases Finset.mem_sdiff.1 hxR with ⟨hxW', hxP⟩
      have hxx0 : x ≠ x0 := fun h => hxP (h ▸ Finset.mem_image.2 ⟨0, Finset.mem_range.2 hm_pos, rfl⟩)
      rcases hcov x hxW' hxx0 with ⟨y, hyW', hty⟩
      have hyP : y ∉ P := by
        intro hyP
        rcases Finset.mem_image.1 hyP with ⟨k, hk, rfl⟩
        have hkm : k < m := Finset.mem_range.1 hk
        by_cases hk1 : k + 1 = m
        · apply hm_out
          rw [← hk1, Function.iterate_succ_apply', hty]; exact hxW'
        · apply hxP
          refine Finset.mem_image.2 ⟨k + 1, Finset.mem_range.2 (by omega), ?_⟩
          rw [Function.iterate_succ_apply', hty]
      exact Finset.mem_image.2 ⟨y, Finset.mem_sdiff.2 ⟨hyW', hyP⟩, hty⟩
    have hRimg_eq : R.image t = R :=
      (Finset.eq_of_subset_of_card_le hRsub_img (by rw [Finset.card_image_of_injective R ht_inj])).symm
    exact hno_cyc R (Finset.sdiff_subset) hRne (fun x hx => hRimg_eq ▸ Finset.mem_image_of_mem t hx)
  have hmeq : m = #W' := by
    rw [← hPeq, Finset.card_image_of_injOn hm_inj, Finset.card_range]
  rw [← hmeq]
  exact ⟨hm_in, hm_out, hm_inj, hPeq⟩

/-- Kill the tight `U`-Gap boundary case `A = S ⊔ T` for `ε = +1` (`3 ≤ #W'`). -/
private lemma kill_outlier_tight_pos {N : ℕ} (hodd : N % 2 = 1) {A W' : Finset (ZMod N)}
    (hv : IsValidMod A) (hW'A : W' ⊆ A) (hW'3 : 3 ≤ #W')
    {p q C : ZMod N} (hpA : p ∈ A) (hqA : q ∈ A) (hpq : p ≠ q) (hpW : p ∉ W') (hqW : q ∉ W')
    (hV : ∀ x ∈ insert q W', 2 * (1 : ZMod N) * x + C ∈ A)
    (hT : ∀ x ∈ W', 4 * (1 : ZMod N) * x + C - 2 * (1 : ZMod N) * p ∈ A)
    (htight : #A ≤ 2 * #W' + 1) : False := by
  classical
  let s : ZMod N → ZMod N := fun x => 2 * x + C
  let t : ZMod N → ZMod N := fun x => 4 * x + C - 2 * p
  let S := (insert q W').image s
  let T := W'.image t
  have hs_eq : ∀ x, 2 * (1 : ZMod N) * x + C = s x := fun x => by dsimp [s]; ring
  have ht_eq : ∀ x, 4 * (1 : ZMod N) * x + C - 2 * (1 : ZMod N) * p = t x := fun x => by dsimp [t]; ring
  have hsA : ∀ x ∈ insert q W', s x ∈ A := fun x hx => (hs_eq x) ▸ hV x hx
  have htA : ∀ x ∈ W', t x ∈ A := fun x hx => (ht_eq x) ▸ hT x hx
  have hs_inj : Function.Injective s := fun a b h =>
    mul_two_cancel hodd (by dsimp [s] at h; linear_combination h)
  have ht_inj : Function.Injective t := fun a b h =>
    mul_two_cancel hodd (mul_two_cancel hodd (by dsimp [t] at h; linear_combination h))
  have hdj : Disjoint S T := by
    have h := outlier_disjoint_S_T (C := C) hodd hv (Finset.insert_subset hqA hW'A) hW'A hpA
      (fun h' => by rcases Finset.mem_insert.1 h' with rfl | h'; exact hpq rfl; exact hpW h') (Or.inl rfl)
    have eS : (insert q W').image (fun x => 2 * (1 : ZMod N) * x + C) = S :=
      Finset.image_congr fun x _ => hs_eq x
    have eT : W'.image (fun y => 4 * (1 : ZMod N) * y + C - 2 * (1 : ZMod N) * p) = T :=
      Finset.image_congr fun x _ => ht_eq x
    rw [eS, eT] at h; exact h
  have hSc : #S = #W' + 1 := by rw [Finset.card_image_of_injective _ hs_inj, Finset.card_insert_of_notMem hqW]
  have hTc : #T = #W' := Finset.card_image_of_injective _ ht_inj
  have hSTsub : S ∪ T ⊆ A := Finset.union_subset
    (fun g hg => by rcases Finset.mem_image.1 hg with ⟨x, hx, rfl⟩; exact hsA x hx)
    (fun g hg => by rcases Finset.mem_image.1 hg with ⟨x, hx, rfl⟩; exact htA x hx)
  have hSTeq : S ∪ T = A := Finset.eq_of_subset_of_card_le hSTsub
    (by rw [Finset.card_union_of_disjoint hdj, hSc, hTc]; omega)
  -- Step 1: No x ∈ W' equals s y for any y ∈ W'!
  have hW'_no_sW : ∀ x ∈ W', ∀ y ∈ W', x ≠ s y := by
    intro x hxW' y hyW' hxy
    by_cases heq : x = y
    · subst heq
      obtain ⟨z, hzW', hzx⟩ := Finset.exists_mem_ne (by omega : 1 < #W') x
      have h3ap : x + s z = 2 * z := by dsimp [s] at hxy ⊢; linear_combination -hxy
      have h := no_3ap_of_valid_odd hodd hv (hW'A hxW') (hsA z (Finset.mem_insert_of_mem hzW')) (hW'A hzW') h3ap
      exact hzx h.1.symm
    · -- 2 * z + t x = s x + s z + t y for a third z ∈ W' \ {x, y}!
      have hc1 : 1 ≤ #((W'.erase x).erase y) := by
        rw [Finset.card_erase_of_mem (Finset.mem_erase.2 ⟨Ne.symm heq, hyW'⟩),
          Finset.card_erase_of_mem hxW']; omega
      obtain ⟨z, hz'⟩ := Finset.card_pos.1 (by omega : 0 < #((W'.erase x).erase y))
      have hzy : z ≠ y := (Finset.mem_erase.1 hz').1
      have hzx : z ≠ x := (Finset.mem_erase.1 (Finset.mem_erase.1 hz').2).1
      have hzW' : z ∈ W' := (Finset.mem_erase.1 (Finset.mem_erase.1 hz').2).2
      have h21 : 2 * z + t x = s x + s z + t y := by
        dsimp [s, t] at hxy ⊢; linear_combination 2 * hxy
      have hsxz : s x ≠ s z := fun h => hzx (hs_inj h).symm
      have hsxty : s x ≠ t y := fun h =>
        Finset.disjoint_left.1 hdj (Finset.mem_image_of_mem s (Finset.mem_insert_of_mem hxW'))
          (h ▸ Finset.mem_image_of_mem t hyW')
      have hszty : s z ≠ t y := fun h =>
        Finset.disjoint_left.1 hdj (Finset.mem_image_of_mem s (Finset.mem_insert_of_mem hzW'))
          (h ▸ Finset.mem_image_of_mem t hyW')
      exact no_two_plus_one_eq_three hv (hW'A hzW') (htA x hxW')
        (hsA x (Finset.mem_insert_of_mem hxW')) (hsA z (Finset.mem_insert_of_mem hzW'))
        (htA y hyW') hsxz hsxty hszty h21
  -- Step 2: Every x ∈ W' satisfies x = s q ∨ x ∈ T!
  have hW'_in : ∀ x ∈ W', x = s q ∨ x ∈ T := by
    intro x hxW'
    have hxST : x ∈ S ∪ T := hSTeq.symm ▸ hW'A hxW'
    rcases Finset.mem_union.1 hxST with hxS | hxT
    · rcases Finset.mem_image.1 hxS with ⟨y, hy, hsy⟩
      rcases Finset.mem_insert.1 hy with rfl | hyW'
      · exact Or.inl hsy.symm
      · exact absurd hsy.symm (hW'_no_sW x hxW' y hyW')
    · exact Or.inr hxT
  -- Step 3: t has NO nonempty cycle C ⊆ W' (since (2*#C)*p = ∑ C + ∑ s(C) violates multiset_eq_of_valid!)
  have hno_cyc : ∀ K : Finset (ZMod N), K ⊆ W' → K.Nonempty → (∀ x ∈ K, t x ∈ K) → False := by
    intro K hKW' hKne hKt
    have hKimg : K.image t = K :=
      Finset.eq_of_subset_of_card_le
        (fun y hy => by rcases Finset.mem_image.1 hy with ⟨x, hx, rfl⟩; exact hKt x hx)
        (by rw [Finset.card_image_of_injective K ht_inj])
    -- Notice K ⊆ T (since K = K.image t ⊆ W'.image t = T), so K is disjoint from K.image s ⊆ S!
    have hK_sub_T : K ⊆ T := by
      rw [← hKimg]; exact Finset.image_subset_image hKW'
    have hKs_sub_S : K.image s ⊆ S :=
      Finset.image_subset_image (hKW'.trans (Finset.subset_insert q W'))
    have hdjK : Disjoint K (K.image s) := hdj.symm.mono hK_sub_T hKs_sub_S
    have hsum_t : ∑ x ∈ K, t x = ∑ x ∈ K, x := by
      conv_rhs => rw [← hKimg]
      rw [Finset.sum_image (fun _ _ _ _ h => ht_inj h)]
    have hsum_eq : ((2 * #K : ℕ) : ZMod N) * p = ∑ x ∈ K ∪ K.image s, x := by
      rw [Finset.sum_union hdjK, Finset.sum_image (fun _ _ _ _ h => hs_inj h)]
      have h1 : ∑ x ∈ K, (4 * x + C - 2 * p) = ∑ x ∈ K, x := hsum_t
      have h2 : ∑ x ∈ K, (4 * x + C - 2 * p) =
          4 * (∑ x ∈ K, x) + (#K : ZMod N) * C - (2 * (#K : ZMod N)) * p := by
        rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
          Finset.sum_const, Finset.sum_const, nsmul_eq_mul, nsmul_eq_mul]
        ring
      have h3 : ∑ x ∈ K, s x = 2 * (∑ x ∈ K, x) + (#K : ZMod N) * C := by
        dsimp [s]
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul]
      rw [h3]
      push_cast
      linear_combination h2 - h1
    let P := Multiset.replicate (2 * #K) p
    let Q := K ∪ K.image s
    have hPA : ∀ z ∈ P, z ∈ A := fun z hz => by
      rw [Multiset.mem_replicate] at hz; exact hz.2 ▸ hpA
    have hQA : Q ⊆ A := Finset.union_subset (hKW'.trans hW'A)
      (fun g hg => by rcases Finset.mem_image.1 hg with ⟨x, hx, rfl⟩; exact hsA x (Finset.mem_insert_of_mem (hKW' hx)))
    have hQcard : #Q = 2 * #K := by
      rw [Finset.card_union_of_disjoint hdjK, Finset.card_image_of_injective K hs_inj]; omega
    have hmeq := multiset_eq_of_valid hv P hPA Q hQA
      (by rw [Multiset.card_replicate, hQcard])
      (by rw [Multiset.sum_replicate, nsmul_eq_mul, hsum_eq])
    have hcnt : P.count p = Q.val.count p := by rw [hmeq]
    have h1 : 2 ≤ P.count p := by
      rw [Multiset.count_replicate_self]
      have : 1 ≤ #K := Finset.card_pos.2 hKne; omega
    have h2 : Q.val.count p ≤ 1 := Multiset.nodup_iff_count_le_one.1 Q.nodup p
    omega
  -- Step 4: Therefore s q ∈ W' (else W' ⊆ T ⇒ W' = T ⇒ t maps W' into W', cycle!)
  have hsqW' : s q ∈ W' := by
    by_contra hnot
    have hsub : W' ⊆ T := fun x hx => (hW'_in x hx).resolve_left (fun h => hnot (h ▸ hx))
    have heq : W' = T := Finset.eq_of_subset_of_card_le hsub (by rw [hTc])
    exact hno_cyc W' (Finset.Subset.refl W') (Finset.card_pos.1 (by omega))
      (fun x hx => heq.symm ▸ Finset.mem_image_of_mem t hx)
  -- Step 5: Apply finset_path_of_no_cycle starting from x0 = s q!
  obtain ⟨hg_in, hg_out, hg_inj, hg_eq⟩ := finset_path_of_no_cycle ht_inj hsqW'
    (fun x hx hne => by
      have hxT : x ∈ T := (hW'_in x hx).resolve_left hne
      exact Finset.mem_image.1 hxT) hno_cyc
  set m := #W'
  let g : ℕ → ZMod N := fun k => t^[k] (s q)
  have hg_step : ∀ k, g (k + 1) = 4 * g k + C - 2 * p := fun k => by
    dsimp only [g]; rw [Function.iterate_succ_apply']
  -- Step 6: p = t (g (m - 1)) = g m!
  have hp_not_S : p ∉ S := by
    intro hpS
    rcases Finset.mem_image.1 hpS with ⟨y, hy, hsy⟩
    rcases Finset.mem_insert.1 hy with rfl | hyW'
    · exact hpW (hsy ▸ hsqW')
    · have h3ap : p + t y = 2 * y := by dsimp [s, t] at hsy ⊢; linear_combination hsy
      have h := no_3ap_of_valid_odd hodd hv hpA (htA y hyW') (hW'A hyW') h3ap
      exact hpW (h.1 ▸ hyW')
  have hpT : p ∈ T := (Finset.mem_union.1 (hSTeq.symm ▸ hpA)).resolve_left hp_not_S
  have hp_eq_gm : p = g m := by
    rcases Finset.mem_image.1 hpT with ⟨y, hyW', hty⟩
    rw [← hg_eq] at hyW'
    rcases Finset.mem_image.1 hyW' with ⟨k, hk, rfl⟩
    have hkm : k < m := Finset.mem_range.1 hk
    by_cases hkm1 : k + 1 = m
    · rw [← hty, ← hkm1]; dsimp only [g]; rw [Function.iterate_succ_apply']
    · exfalso; apply hpW
      rw [← hty]; have := hg_in (k + 1) (by omega)
      rwa [Function.iterate_succ_apply'] at this
  -- Step 7: q ∈ S and q ≠ s q ⇒ q = s (g r) for some r < m!
  have hq_not_T : q ∉ T := by
    intro hqT
    rcases Finset.mem_image.1 hqT with ⟨y, hyW', hty⟩
    rw [← hg_eq] at hyW'
    rcases Finset.mem_image.1 hyW' with ⟨k, hk, rfl⟩
    have hkm : k < m := Finset.mem_range.1 hk
    by_cases hkm1 : k + 1 = m
    · apply hpq; rw [hp_eq_gm, ← hkm1]; dsimp only [g]; rw [Function.iterate_succ_apply']; exact hty
    · apply hqW; rw [← hty]; have := hg_in (k + 1) (by omega)
      rwa [Function.iterate_succ_apply'] at this
  have hqS : q ∈ S := (Finset.mem_union.1 (hSTeq.symm ▸ hqA)).resolve_right hq_not_T
  rcases Finset.mem_image.1 hqS with ⟨yq, hyq, hsq_eq⟩
  have hyqW' : yq ∈ W' := by
    rcases Finset.mem_insert.1 hyq with hyq_eq | hyqW'
    · exfalso
      subst yq
      obtain ⟨x, hxW'⟩ := Finset.card_pos.1 (by omega : 0 < #W')
      have h3ap : q + s x = 2 * x := by dsimp [s] at hsq_eq ⊢; linear_combination hsq_eq
      have h := no_3ap_of_valid_odd hodd hv hqA (hsA x (Finset.mem_insert_of_mem hxW')) (hW'A hxW') h3ap
      exact hqW (h.1 ▸ hxW')
    · exact hyqW'
  rw [← hg_eq] at hyqW'
  rcases Finset.mem_image.1 hyqW' with ⟨r, hr_rng, rfl⟩
  have hr_lt : r < m := Finset.mem_range.1 hr_rng
  -- Helper sum formula: for any K < m,
  --   ∑ i ∈ range K, g (i + 1) = 2 * (∑ i ∈ range K, g i) + ∑ i ∈ range K, s (g i) - 2 * K * p
  have hsum_step : ∀ K : ℕ,
      ∑ i ∈ Finset.range K, g (i + 1) =
        2 * (∑ i ∈ Finset.range K, g i) + (∑ i ∈ Finset.range K, s (g i)) - (2 * (K : ZMod N)) * p := by
    intro K
    have h1 : ∀ i ∈ Finset.range K, g (i + 1) = 2 * g i + s (g i) - 2 * p := fun i _ => by
      rw [hg_step]; dsimp [s]; ring
    rw [Finset.sum_congr rfl h1, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
      Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    ring
  have hshift : ∀ K : ℕ, (∑ i ∈ Finset.range K, g (i + 1)) + g 0 = (∑ i ∈ Finset.range K, g i) + g K := by
    intro K; induction K with
    | zero => simp
    | succ k ih => rw [Finset.sum_range_succ, Finset.sum_range_succ]; linear_combination ih
  -- Step 8: Split on r = 0, 1 ≤ r ≤ m - 2, r = m - 1!
  by_cases hr0 : r = 0
  · -- Case r = 0: q = s (g 0), g 0 = s q => 3 * s (g 1) = g 0 + g 1 + g 2!
    subst hr0
    have hg0_eq : g 0 = 2 * q + C := rfl
    have hq_eq' : q = 2 * g 0 + C := hsq_eq.symm
    have hg1_eq : g 1 = 4 * g 0 + C - 2 * p := hg_step 0
    have hg2_eq : g 2 = 4 * g 1 + C - 2 * p := hg_step 1
    have h21 : 2 * s (g 1) + s (g 1) = g 0 + g 1 + g 2 := by
      dsimp [s] at *; linear_combination -hg2_eq + hg1_eq - hg0_eq - 2 * hq_eq'
    have h01 : g 0 ≠ g 1 := fun h => by
      have := hg_inj (Finset.mem_range.2 (by omega)) (Finset.mem_range.2 (by omega)) h; omega
    have h02 : g 0 ≠ g 2 := fun h => by
      have := hg_inj (Finset.mem_range.2 (by omega)) (Finset.mem_range.2 (by omega)) h; omega
    have h12 : g 1 ≠ g 2 := fun h => by
      have := hg_inj (Finset.mem_range.2 (by omega)) (Finset.mem_range.2 (by omega)) h; omega
    exact no_two_plus_one_eq_three hv (hsA (g 1) (Finset.mem_insert_of_mem (hg_in 1 (by omega))))
      (hsA (g 1) (Finset.mem_insert_of_mem (hg_in 1 (by omega))))
      (hW'A (hg_in 0 (by omega))) (hW'A (hg_in 1 (by omega))) (hW'A (hg_in 2 (by omega)))
      h01 h02 h12 h21
  by_cases hrm1 : r = m - 1
  · -- Case r = m - 1: 3 * g (m - 1) + 4 * g (m - 2) + (2*m - 6) * p = ∑ a ∈ A, a!
    have hg0W' : g 0 ∈ W' := hsqW'
    have hsumA : ∑ a ∈ A, a = (∑ i ∈ Finset.range m, g i) + (∑ i ∈ Finset.range m, s (g i)) + p := by
      -- A = S ⊔ T; S = insert (s q) (W'.image s) = insert (g 0) ((range m).image (s ∘ g));
      -- T = (W'.erase (g 0)) ∪ {p} = (range m \ {0}).image g ∪ {p}!
      have hT_eq : T = insert p (W'.erase (g 0)) := by
        symm; apply Finset.eq_of_subset_of_card_le
        · refine Finset.insert_subset hpT (fun x hx => ?_)
          exact (hW'_in x (Finset.mem_of_mem_erase hx)).resolve_left (Finset.mem_erase.1 hx).1
        · rw [Finset.card_insert_of_notMem (fun h => hpW (Finset.mem_of_mem_erase h)),
            Finset.card_erase_of_mem hg0W', hTc]; omega
      have hS_eq : S = insert (g 0) (W'.image s) := Finset.image_insert s q W'
      have hg0_not_sW : g 0 ∉ W'.image s := by
        intro h; rcases Finset.mem_image.1 h with ⟨y, hyW', hy⟩
        exact hW'_no_sW (g 0) hg0W' y hyW' hy.symm
      rw [← hSTeq, Finset.sum_union hdj, hS_eq, hT_eq,
        Finset.sum_insert hg0_not_sW,
        Finset.sum_insert (fun h => hpW (Finset.mem_of_mem_erase h))]
      have hW'sum : g 0 + ∑ x ∈ W'.erase (g 0), x = ∑ x ∈ W', x :=
        Finset.add_sum_erase W' (fun x => x) hg0W'
      have hW'g : ∑ x ∈ W', x = ∑ i ∈ Finset.range m, g i := by
        rw [← hg_eq, Finset.sum_image (fun i hi j hj h => hg_inj hi hj h)]
      have hW'sg : ∑ x ∈ W'.image s, x = ∑ i ∈ Finset.range m, s (g i) := by
        rw [Finset.sum_image (fun _ _ _ _ h => hs_inj h), ← hg_eq,
          Finset.sum_image (fun i hi j hj h => hg_inj hi hj h)]
      linear_combination hW'sum + hW'g + hW'sg
    have hK := hsum_step (m - 2)
    have hsh := hshift (m - 2)
    -- Split ∑ range m = (∑ range (m - 2)) + g (m - 2) + g (m - 1)
    have hsplit_g : ∑ i ∈ Finset.range m, g i =
        (∑ i ∈ Finset.range (m - 2), g i) + g (m - 2) + g (m - 1) := by
      have hm2 : m = (m - 2) + 1 + 1 := by omega
      conv_lhs => rw [hm2, Finset.sum_range_succ, Finset.sum_range_succ]
      have h1 : m - 2 + 1 = m - 1 := by omega
      rw [h1]
    have hsplit_sg : ∑ i ∈ Finset.range m, s (g i) =
        (∑ i ∈ Finset.range (m - 2), s (g i)) + s (g (m - 2)) + s (g (m - 1)) := by
      have hm2 : m = (m - 2) + 1 + 1 := by omega
      conv_lhs => rw [hm2, Finset.sum_range_succ, Finset.sum_range_succ]
      have h1 : m - 2 + 1 = m - 1 := by omega
      rw [h1]
    have hg0_eq : g 0 = 2 * q + C := rfl
    have hq_eq' : q = 2 * g (m - 1) + C := by rw [← hrm1]; exact hsq_eq.symm
    have hp_step : p = 4 * g (m - 1) + C - 2 * p := by
      have hm1 : m = (m - 1) + 1 := by omega
      conv_lhs => rw [hp_eq_gm, hm1]
      exact hg_step (m - 1)
    have hsum_final : 3 * g (m - 1) + 4 * g (m - 2) + ((2 * m - 6 : ℕ) : ZMod N) * p = ∑ a ∈ A, a := by
      have hcast1 : ((2 * m - 6 : ℕ) : ZMod N) = 2 * ((m - 2 : ℕ) : ZMod N) - 2 := by
        have h1 : 2 * m - 6 + 2 = 2 * (m - 2) := by omega
        have h2 := congrArg (Nat.cast (R := ZMod N)) h1
        push_cast at h2; linear_combination h2
      rw [hcast1, hsumA, hsplit_g, hsplit_sg]
      dsimp [s] at hK hq_eq' ⊢
      linear_combination hK - hsh + hg0_eq + 2 * hq_eq' - hp_step
    let P : Multiset (ZMod N) :=
      Multiset.replicate 3 (g (m - 1)) + Multiset.replicate 4 (g (m - 2)) + Multiset.replicate (2 * m - 6) p
    have hPA : ∀ z ∈ P, z ∈ A := by
      intro z hz
      simp only [P, Multiset.mem_add, Multiset.mem_replicate] at hz
      rcases hz with (⟨_, rfl⟩ | ⟨_, rfl⟩) | ⟨_, rfl⟩
      · exact hW'A (hg_in (m - 1) (by omega))
      · exact hW'A (hg_in (m - 2) (by omega))
      · exact hpA
    have hAcard : #A = 2 * m + 1 := by
      rw [← hSTeq, Finset.card_union_of_disjoint hdj, hSc, hTc]; omega
    have hmeq := multiset_eq_of_valid hv P hPA A (Finset.Subset.refl A)
      (by simp only [P, Multiset.card_add, Multiset.card_replicate]; omega)
      (by simp only [P, Multiset.sum_add, Multiset.sum_replicate, nsmul_eq_mul]; push_cast; exact hsum_final)
    have hcnt : P.count (g (m - 1)) = A.val.count (g (m - 1)) := by rw [hmeq]
    have h1 : 3 ≤ P.count (g (m - 1)) := by
      simp only [P, Multiset.count_add, Multiset.count_replicate_self]; omega
    have h2 : A.val.count (g (m - 1)) ≤ 1 := Multiset.nodup_iff_count_le_one.1 A.nodup _
    omega
  · -- Case 1 ≤ r ≤ m - 2: on Q = {g 0..g (r+1)} ∪ {s(g 0)..s(g (r+1))} ∪ {p} (#Q = 2*r + 5),
    -- 2 * g (r + 1) + 4 * g r + (2*r - 1) * p = ∑ a ∈ Q, a!
    have hr1 : 1 ≤ r := by omega
    have hr2 : r + 1 < m := by omega
    let Gset := (Finset.range (r + 2)).image g
    let Sset := (Finset.range (r + 2)).image (fun i => s (g i))
    have hGsubW' : Gset ⊆ W' := fun x hx => by
      rcases Finset.mem_image.1 hx with ⟨i, hi, rfl⟩
      exact hg_in i (by have := Finset.mem_range.1 hi; omega)
    have hSsubS : Sset ⊆ S := fun x hx => by
      rcases Finset.mem_image.1 hx with ⟨i, hi, rfl⟩
      exact Finset.mem_image_of_mem s (Finset.mem_insert_of_mem (hg_in i (by have := Finset.mem_range.1 hi; omega)))
    have hdjGS : Disjoint Gset Sset := by
      rw [Finset.disjoint_left]; intro x hxG hxS
      rcases Finset.mem_image.1 hxG with ⟨i, hi, rfl⟩
      rcases Finset.mem_image.1 hxS with ⟨j, hj, hjeq⟩
      exact hW'_no_sW (g i) (hg_in i (by have := Finset.mem_range.1 hi; omega))
        (g j) (hg_in j (by have := Finset.mem_range.1 hj; omega)) hjeq.symm
    have hp_not_GS : p ∉ Gset ∪ Sset := by
      intro h; rcases Finset.mem_union.1 h with hG | hS
      · exact hpW (hGsubW' hG)
      · exact hp_not_S (hSsubS hS)
    let Q := insert p (Gset ∪ Sset)
    have hQA : Q ⊆ A := Finset.insert_subset hpA (Finset.union_subset (hGsubW'.trans hW'A)
      (fun x hx => by rcases Finset.mem_image.1 (hSsubS hx) with ⟨y, hy, rfl⟩; exact hsA y hy))
    have hGinj : Set.InjOn g (Finset.range (r + 2) : Set ℕ) :=
      hg_inj.mono (fun i hi => Finset.mem_range.2 (by have := Finset.mem_range.1 hi; omega))
    have hSinj : Set.InjOn (fun i => s (g i)) (Finset.range (r + 2) : Set ℕ) :=
      fun i hi j hj h => hGinj hi hj (hs_inj h)
    have hQcard : #Q = 2 * r + 5 := by
      rw [Finset.card_insert_of_notMem hp_not_GS, Finset.card_union_of_disjoint hdjGS,
        Finset.card_image_of_injOn hGinj, Finset.card_image_of_injOn hSinj, Finset.card_range]
      omega
    have hQsum : ∑ x ∈ Q, x = p + (∑ i ∈ Finset.range (r + 2), g i) + (∑ i ∈ Finset.range (r + 2), s (g i)) := by
      rw [Finset.sum_insert hp_not_GS, Finset.sum_union hdjGS,
        Finset.sum_image (fun i hi j hj h => hGinj hi hj h),
        Finset.sum_image (fun i hi j hj h => hSinj hi hj h)]
      ring
    have hK := hsum_step r
    have hsh := hshift r
    have hsplit_g : ∑ i ∈ Finset.range (r + 2), g i = (∑ i ∈ Finset.range r, g i) + g r + g (r + 1) := by
      rw [Finset.sum_range_succ, Finset.sum_range_succ]
    have hsplit_sg : ∑ i ∈ Finset.range (r + 2), s (g i) =
        (∑ i ∈ Finset.range r, s (g i)) + s (g r) + s (g (r + 1)) := by
      rw [Finset.sum_range_succ, Finset.sum_range_succ]
    have hg0_eq : g 0 = 2 * q + C := rfl
    have hq_eq' : q = 2 * g r + C := hsq_eq.symm
    have hgr1 : g (r + 1) = 4 * g r + C - 2 * p := hg_step r
    have hsum_final : 2 * g (r + 1) + 4 * g r + ((2 * r - 1 : ℕ) : ZMod N) * p = ∑ x ∈ Q, x := by
      have hcast : ((2 * r - 1 : ℕ) : ZMod N) = 2 * (r : ZMod N) - 1 := by
        have h1 : 2 * r - 1 + 1 = 2 * r := by omega
        have h2 := congrArg (Nat.cast (R := ZMod N)) h1
        push_cast at h2; linear_combination h2
      rw [hcast, hQsum, hsplit_g, hsplit_sg]
      dsimp [s] at hK hq_eq' ⊢
      linear_combination hK - hsh + hg0_eq + 2 * hq_eq' - hgr1
    let P : Multiset (ZMod N) :=
      Multiset.replicate 2 (g (r + 1)) + Multiset.replicate 4 (g r) + Multiset.replicate (2 * r - 1) p
    have hPA : ∀ z ∈ P, z ∈ A := by
      intro z hz
      simp only [P, Multiset.mem_add, Multiset.mem_replicate] at hz
      rcases hz with (⟨_, rfl⟩ | ⟨_, rfl⟩) | ⟨_, rfl⟩
      · exact hW'A (hg_in (r + 1) (by omega))
      · exact hW'A (hg_in r (by omega))
      · exact hpA
    have hmeq := multiset_eq_of_valid hv P hPA Q hQA
      (by simp only [P, Multiset.card_add, Multiset.card_replicate]; omega)
      (by simp only [P, Multiset.sum_add, Multiset.sum_replicate, nsmul_eq_mul]; push_cast; exact hsum_final)
    have hcnt : P.count (g (r + 1)) = Q.val.count (g (r + 1)) := by rw [hmeq]
    have h1 : 2 ≤ P.count (g (r + 1)) := by
      simp only [P, Multiset.count_add, Multiset.count_replicate_self]; omega
    have h2 : Q.val.count (g (r + 1)) ≤ 1 := Multiset.nodup_iff_count_le_one.1 Q.nodup _
    omega

/-- Sharpened `U`-Gap Theorem (`n ≥ 7`): either `U_ord = 0` or `#A ≤ U_ord` (i.e. `U ≥ ⌈n / 2⌉`). -/
private lemma u_gap_theorem {N : ℕ} (hodd : N % 2 = 1) {A : Finset (ZMod N)}
    (hv : IsValidMod A) (hn7 : 7 ≤ #A) :
    #(A.offDiag.filter fun p => ¬ ∃ u ∈ A, ∃ v ∈ A, 2 * (p.1 - p.2) = u - v) = 0 ∨
    #A ≤ #(A.offDiag.filter fun p => ¬ ∃ u ∈ A, ∃ v ∈ A, 2 * (p.1 - p.2) = u - v) := by
  by_contra h
  rw [not_or] at h
  obtain ⟨p, hpA, q, hqA, hpq, hpqU, W', hW'A, hpW, hqW, hW'3, htight, hW'L, hW'pq⟩ :=
    exists_large_common_L_clique hodd hn7 (Nat.pos_of_ne_zero h.1) (Nat.lt_of_not_ge h.2)
  obtain ⟨p', q', hsw, ε, hε, C, hV, hT⟩ :=
    clique_dichotomy_of_U_edge hodd hv hW'A hW'3 hpA hqA hpq hpW hqW hpqU hW'L hW'pq
  rcases hsw with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · rcases hε with rfl | rfl
    · exact kill_outlier_tight_pos hodd hv hW'A hW'3 hpA hqA hpq hpW hqW hV hT htight
    · exact kill_outlier_tight_neg hodd hv hW'A hW'3 hpA hqA hpq hpW hqW hV hT htight
  · rcases hε with rfl | rfl
    · exact kill_outlier_tight_pos hodd hv hW'A hW'3 hqA hpA hpq.symm hqW hpW hV hT htight
    · exact kill_outlier_tight_neg hodd hv hW'A hW'3 hqA hpA hpq.symm hqW hpW hV hT htight

/-! ### Section 7 of `R1.H1.R2`: closing `n = 7` and `n = 8` for odd moduli -/

private lemma U_ord_even {N : ℕ} (hodd : N % 2 = 1) (A : Finset (ZMod N)) :
    Even #(A.offDiag.filter fun p => ¬ ∃ u ∈ A, ∃ v ∈ A, 2 * (p.1 - p.2) = u - v) := by
  have : NeZero N := ⟨by omega⟩
  apply even_card_of_swap_inv
  rintro ⟨a, b⟩ hp
  rcases Finset.mem_filter.1 hp with ⟨hpO, hUa⟩
  rcases Finset.mem_offDiag.1 hpO with ⟨h1, h2, hne⟩
  refine ⟨Finset.mem_filter.2 ⟨Finset.mem_offDiag.2 ⟨h2, h1, hne.symm⟩, ?_⟩, ?_⟩
  · rintro ⟨u, hu, v, hv', heq⟩
    exact hUa ⟨v, hv', u, hu, by dsimp [Prod.swap] at heq; linear_combination -heq⟩
  · intro h; exact hne (Prod.mk.inj h).1.symm

/-- Closing `n = 7` unconditionally for all odd moduli `N`. -/
private lemma bound_n7 {N : ℕ} (hodd : N % 2 = 1) {A : Finset (ZMod N)}
    (hv : IsValidMod A) (hn : #A = 7) : 2 ^ 7 ≤ N + 1 := by
  rcases u_gap_theorem hodd hv (by omega) with hU0 | hUge
  · have := bound_U_eq_zero hodd hv (by omega) hU0
    rwa [hn] at this
  · rcases U_ord_even hodd A with ⟨U, hUe⟩
    exact bound_n7_of_U_ord_ge_8 hodd hv hn (by omega)

/-- Arithmetic closing step for `n = 8`: `43 ≤ 4 * U_ord + Dead_ord` forces `162 ≤ #(4A)`
and hence `254 ≤ N` (odd `N` ⇒ `255 ≤ N`). -/
private lemma bound_n8_of_sum4 {N : ℕ} (hodd : N % 2 = 1) {A : Finset (ZMod N)}
    (hv : IsValidMod A) (hn : #A = 8)
    (h43 : 43 ≤ 4 * #(A.offDiag.filter fun p => ¬ ∃ u ∈ A, ∃ v ∈ A, 2 * (p.1 - p.2) = u - v) +
      #(A.offDiag.filter fun p =>
        (∃ u ∈ A, ∃ v ∈ A, 2 * (p.1 - p.2) = u - v) ∧
        ¬ ∃ c0 ∈ A, ∃ a0 ∈ A, 2 * (p.1 - p.2) = c0 - a0 ∧
          ∃ d ∈ A, ∃ b ∈ A, 2 * (c0 - a0) = d - b ∧ b ≠ c0 ∧ d ≠ a0)) :
    2 ^ 8 ≤ N + 1 := by
  have h1 := self_multiset_repr A
  have h2 := add_multiset_repr h1 h1
  have h3 := add_multiset_repr h2 h1
  have h4 := add_multiset_repr h3 h1
  have hc := complement_inter_le hodd hv (by omega : 4 + 4 = #A) h4 h4
  have hs4 := card_sum4_bound hodd hv (by omega)
  have h82 : Nat.choose 8 2 = 28 := by decide
  have h83 : Nat.choose 8 3 = 56 := by decide
  have h84 : Nat.choose 8 4 = 70 := by decide
  rw [hn, h84] at hc
  rw [hn, h82, h83, h84] at hs4
  omega

/-- Case `(P1)` for `n = 8`: `G_U` is a star centered at `v ∈ A` (`A.erase v` is an `L`-clique of size 7)
with `8 ≤ U_ord` ⇒ `43 ≤ 4 * U_ord + Dead_ord` ⇒ `2^8 ≤ N + 1`. -/
private lemma bound_n8_star {N : ℕ} (hodd : N % 2 = 1) {A : Finset (ZMod N)}
    (hv : IsValidMod A) (hn : #A = 8)
    (hU8 : 8 ≤ #(A.offDiag.filter fun p => ¬ ∃ u ∈ A, ∃ v ∈ A, 2 * (p.1 - p.2) = u - v))
    {v : ZMod N} (hvA : v ∈ A)
    (hW0L : ∀ x ∈ A.erase v, ∀ y ∈ A.erase v, x ≠ y → ∃ u ∈ A, ∃ v' ∈ A, 2 * (x - y) = u - v') :
    2 ^ 8 ≤ N + 1 := by
  classical
  let W0 := A.erase v
  have hW0A : W0 ⊆ A := Finset.erase_subset v A
  have hW0c : #W0 = 7 := by rw [Finset.card_erase_of_mem hvA, hn]
  let isL : ZMod N → ZMod N → Prop := fun x y => ∃ u ∈ A, ∃ v' ∈ A, 2 * (x - y) = u - v'
  let P_Good : ZMod N × ZMod N → Prop := fun p =>
    ∃ c0 ∈ A, ∃ a0 ∈ A, 2 * (p.1 - p.2) = c0 - a0 ∧
      ∃ d ∈ A, ∃ b ∈ A, 2 * (c0 - a0) = d - b ∧ b ≠ c0 ∧ d ≠ a0
  let Dead := A.offDiag.filter fun p => isL p.1 p.2 ∧ ¬ P_Good p
  let Uset := A.offDiag.filter fun p => ¬ isL p.1 p.2
  -- Step 1: W0 (# = 7) must be vertex-induced with ε = 1!
  have hV1 : ∃ C : ZMod N, ∀ x ∈ W0, 2 * x + C ∈ A := by
    rcases L_clique_class hodd hv W0 hW0A (by omega) hW0L with
      ⟨ε, hε, C, hV⟩ | ⟨p, hpW0, ε, hε, C, hV, hT⟩
    · rcases hε with rfl | rfl
      · refine ⟨C, fun x hx => ?_⟩
        have h := hV x hx
        have : 2 * (1 : ZMod N) * x + C = 2 * x + C := by ring
        rwa [this] at h
      · exfalso
        let s : ZMod N → ZMod N := fun x => 2 * (-1 : ZMod N) * x + C
        have hs_inj : Function.Injective s := fun a b h =>
          mul_two_cancel hodd (by dsimp [s] at h; linear_combination -h)
        let W0_in := W0.filter fun x => s x ∈ W0
        have hsub3 : W0_in ⊆ W0.filter (fun x => 3 * x = C) := by
          intro x hx
          rcases Finset.mem_filter.1 hx with ⟨hxW0, hsxW0⟩
          exact Finset.mem_filter.2 ⟨hxW0, vertex_induced_neg_fixed hodd hv hW0A hV hxW0 hsxW0⟩
        have hle3 : #W0_in ≤ 3 :=
          le_trans (Finset.card_le_card hsub3) (cyclic_three_torsion_le_three hodd W0 C)
        -- At most 1 element of W0 can map to v under injective s!
        have hout_le1 : #(W0 \ W0_in) ≤ 1 := by
          rw [Finset.card_le_one]
          intro a ha b hb
          rcases Finset.mem_sdiff.1 ha with ⟨haW0, haNot⟩
          rcases Finset.mem_sdiff.1 hb with ⟨hbW0, hbNot⟩
          have hsa_v : s a = v := by
            by_contra hne
            exact haNot (Finset.mem_filter.2 ⟨haW0, Finset.mem_erase.2 ⟨hne, hV a haW0⟩⟩)
          have hsb_v : s b = v := by
            by_contra hne
            exact hbNot (Finset.mem_filter.2 ⟨hbW0, Finset.mem_erase.2 ⟨hne, hV b hbW0⟩⟩)
          exact hs_inj (hsa_v.trans hsb_v.symm)
        have hsumc : #W0_in + #(W0 \ W0_in) = #W0 := by
          have hsub : W0_in ⊆ W0 := Finset.filter_subset _ _
          rw [Finset.card_sdiff, Finset.inter_eq_left.2 hsub]
          have := Finset.card_le_card hsub; omega
        omega
    · exfalso
      let W' := W0.erase p
      let S := W'.image fun x => 2 * ε * x + C
      let T := W'.image fun y => 4 * ε * y + C - 2 * ε * p
      have hdj := outlier_disjoint_S_T (C := C) hodd hv ((Finset.erase_subset p W0).trans hW0A)
        ((Finset.erase_subset p W0).trans hW0A) (hW0A hpW0) (Finset.notMem_erase p W0) hε
      have hSA : S ⊆ A := fun g hg => by rcases Finset.mem_image.1 hg with ⟨x, hx, rfl⟩; exact hV x hx
      have hTA : T ⊆ A := fun g hg => by rcases Finset.mem_image.1 hg with ⟨x, hx, rfl⟩; exact hT x hx
      have hSc : #S = #W' := Finset.card_image_of_injective W' (fun a b h =>
        mul_two_eps_cancel hodd hε (by linear_combination h))
      have hTc : #T = #W' := Finset.card_image_of_injective W' (fun a b h =>
        mul_two_cancel hodd (mul_two_eps_cancel hodd hε (by linear_combination h)))
      have hle : #S + #T ≤ #A := by
        rw [← Finset.card_union_of_disjoint hdj]
        exact Finset.card_le_card (Finset.union_subset hSA hTA)
      have hW'c : #W' = 6 := by rw [Finset.card_erase_of_mem hpW0, hW0c]
      omega
  rcases hV1 with ⟨C, hsA⟩
  let s : ZMod N → ZMod N := fun x => 2 * x + C
  have hs_inj : Function.Injective s := fun a b h =>
    mul_two_cancel hodd (by dsimp [s] at h; linear_combination h)
  have hs_nofix : ∀ x ∈ W0, s x ≠ x := by
    intro x hxW0 hfix
    obtain ⟨y, hyW0, hyx⟩ := Finset.exists_mem_ne (by omega : 1 < #W0) x
    have h3ap : x + s y = 2 * y := by dsimp [s] at hfix ⊢; linear_combination hfix
    have h := no_3ap_of_valid_odd hodd hv (hW0A hxW0) (hsA y hyW0) (hW0A hyW0) h3ap
    exact hyx h.1.symm
  -- At most 2 elements of W0 satisfy s (s x) = x (since -C satisfies 3*(-C) = -3*C and -C ∉ W0)!
  have h2cyc_le2 : #(W0.filter fun x => s (s x) = x) ≤ 2 := by
    have hnegC_not : -C ∉ W0 := fun h => hs_nofix (-C) h (by dsimp [s]; ring)
    let S2 := W0.filter fun x => s (s x) = x
    let S3 := insert (-C) S2
    have hS3_sub : S3 ⊆ S3.filter (fun x => 3 * x = -3 * C) := by
      intro x hx
      refine Finset.mem_filter.2 ⟨hx, ?_⟩
      rcases Finset.mem_insert.1 hx with rfl | hx2
      · ring
      · have h := (Finset.mem_filter.1 hx2).2
        dsimp [s] at h; linear_combination h
    have hle3 : #S3 ≤ 3 :=
      le_trans (Finset.card_le_card hS3_sub) (cyclic_three_torsion_le_three hodd S3 (-3 * C))
    have hnegC_not2 : -C ∉ S2 := fun h => hnegC_not (Finset.mem_filter.1 h).1
    rw [Finset.card_insert_of_notMem hnegC_not2] at hle3
    change #S2 ≤ 2
    omega
  -- Helper: if x ∈ W0, s x ∈ W0, s (s x) ∈ W0, then BOTH (x, s x) and (s x, x) lie in Dead!
  have dead_step : ∀ x ∈ W0, s x ∈ W0 → s (s x) ∈ W0 → (x, s x) ∈ Dead ∧ (s x, x) ∈ Dead := by
    intro x hxW0 hsxW0 hssxW0
    have hne : x ≠ s x := (hs_nofix x hxW0).symm
    have hne1 : s x ≠ s (s x) := fun h => hne (hs_inj h)
    have hne2 : s (s x) ≠ s (s (s x)) := fun h => hne1 (hs_inj h)
    have hL1 : isL x (s x) := ⟨s x, hsA x hxW0, s (s x), hsA (s x) hsxW0, by dsimp [s]; ring⟩
    have hL2 : isL (s x) x := ⟨s (s x), hsA (s x) hsxW0, s x, hsA x hxW0, by dsimp [s]; ring⟩
    constructor
    · refine Finset.mem_filter.2 ⟨Finset.mem_offDiag.2 ⟨hW0A hxW0, hW0A hsxW0, hne⟩, hL1, ?_⟩
      rintro ⟨c0, hc0, a0, ha0, hca, d, hd, b, hb, hdb, _, hda⟩
      have hdi1 := diff_inj_of_valid hodd hv (hsA x hxW0) (hsA (s x) hsxW0) hc0 ha0 hne1
        (by dsimp [s] at hca ⊢; linear_combination hca)
      have hdi2 := diff_inj_of_valid hodd hv (hsA (s x) hsxW0) (hsA (s (s x)) hssxW0) hd hb hne2
        (by rw [← hdi1.1, ← hdi1.2] at hdb; dsimp [s] at hdb ⊢; linear_combination hdb)
      exact hda (hdi2.1.symm.trans hdi1.2)
    · refine Finset.mem_filter.2 ⟨Finset.mem_offDiag.2 ⟨hW0A hsxW0, hW0A hxW0, hne.symm⟩, hL2, ?_⟩
      rintro ⟨c0, hc0, a0, ha0, hca, d, hd, b, hb, hdb, hbc, _⟩
      have hdi1 := diff_inj_of_valid hodd hv (hsA (s x) hsxW0) (hsA x hxW0) hc0 ha0 hne1.symm
        (by dsimp [s] at hca ⊢; linear_combination hca)
      have hdi2 := diff_inj_of_valid hodd hv (hsA (s (s x)) hssxW0) (hsA (s x) hsxW0) hd hb hne2.symm
        (by rw [← hdi1.1, ← hdi1.2] at hdb; dsimp [s] at hdb ⊢; linear_combination hdb)
      exact hbc (hdi2.2.symm.trans hdi1.1)
  -- Helper: given S ⊆ W0 with all x ∈ S satisfying s x ∈ W0 ∧ s (s x) ∈ W0,
  -- D1 ∪ D2 has size ≥ 2 * #S - 2 and lies in Dead!
  have dead_union_card : ∀ (S : Finset (ZMod N)), S ⊆ W0 →
      (∀ x ∈ S, s x ∈ W0 ∧ s (s x) ∈ W0) →
      2 * #S - 2 ≤ #((S.image fun x => (x, s x)) ∪ (S.image fun x => (s x, x))) ∧
      ((S.image fun x => (x, s x)) ∪ (S.image fun x => (s x, x))) ⊆ Dead := by
    intro S hSW0 hSstep
    let D1 := S.image fun x => (x, s x)
    let D2 := S.image fun x => (s x, x)
    have hD1c : #D1 = #S := Finset.card_image_of_injective S (fun _ _ h => (Prod.mk.inj h).1)
    have hD2c : #D2 = #S := Finset.card_image_of_injective S (fun _ _ h => (Prod.mk.inj h).2)
    have hinter_le2 : #(D1 ∩ D2) ≤ 2 := by
      have hinj_fst : Set.InjOn Prod.fst ((D1 ∩ D2 : Finset (ZMod N × ZMod N)) : Set (ZMod N × ZMod N)) := by
        intro p hp q hq hfst
        rw [Finset.mem_coe] at hp hq
        have hp1 := (Finset.mem_inter.1 hp).1
        have hq1 := (Finset.mem_inter.1 hq).1
        rcases Finset.mem_image.1 hp1 with ⟨x, _, rfl⟩
        rcases Finset.mem_image.1 hq1 with ⟨y, _, rfl⟩
        dsimp at hfst; subst hfst; rfl
      have hsub : (D1 ∩ D2).image Prod.fst ⊆ W0.filter fun x => s (s x) = x := by
        intro x hx
        rcases Finset.mem_image.1 hx with ⟨p, hp, rfl⟩
        rcases Finset.mem_inter.1 hp with ⟨hp1, hp2⟩
        rcases Finset.mem_image.1 hp1 with ⟨a, haS, rfl⟩
        rcases Finset.mem_image.1 hp2 with ⟨b, _, hbeq⟩
        have h1 : b = s a := (Prod.mk.inj hbeq).2
        have h2 : s b = a := (Prod.mk.inj hbeq).1
        exact Finset.mem_filter.2 ⟨hSW0 haS, h1 ▸ h2⟩
      rw [← Finset.card_image_of_injOn hinj_fst]
      exact le_trans (Finset.card_le_card hsub) h2cyc_le2
    have hunion := Finset.card_union_add_card_inter D1 D2
    refine ⟨by change 2 * #S - 2 ≤ #(D1 ∪ D2); omega, Finset.union_subset ?_ ?_⟩
    · intro p hp; rcases Finset.mem_image.1 hp with ⟨x, hx, rfl⟩
      exact (dead_step x (hSW0 hx) (hSstep x hx).1 (hSstep x hx).2).1
    · intro p hp; rcases Finset.mem_image.1 hp with ⟨x, hx, rfl⟩
      exact (dead_step x (hSW0 hx) (hSstep x hx).1 (hSstep x hx).2).2
  -- Split on whether v ∈ s(W0)!
  by_cases hv_im : ∃ xv ∈ W0, s xv = v
  · rcases hv_im with ⟨xv, hxvW0, hsxv⟩
    let W1 := W0.erase xv
    have hW1c : #W1 = 6 := by rw [Finset.card_erase_of_mem hxvW0, hW0c]
    have hW1s : ∀ x ∈ W1, s x ∈ W0 := fun x hx =>
      Finset.mem_erase.2 ⟨fun h => (Finset.mem_erase.1 hx).1 (hs_inj (h.trans hsxv.symm)),
        hsA x (Finset.mem_of_mem_erase hx)⟩
    let W2 := W1.filter fun x => s x ≠ xv
    have hW2c : 5 ≤ #W2 := by
      have hout_le1 : #(W1 \ W2) ≤ 1 := by
        rw [Finset.card_le_one]
        intro a ha b hb
        rcases Finset.mem_sdiff.1 ha with ⟨ha1, ha2⟩
        rcases Finset.mem_sdiff.1 hb with ⟨hb1, hb2⟩
        have hsa : s a = xv := by by_contra h; exact ha2 (Finset.mem_filter.2 ⟨ha1, h⟩)
        have hsb : s b = xv := by by_contra h; exact hb2 (Finset.mem_filter.2 ⟨hb1, h⟩)
        exact hs_inj (hsa.trans hsb.symm)
      have hsub : W2 ⊆ W1 := Finset.filter_subset _ _
      have hsumc : #W2 + #(W1 \ W2) = #W1 := by
        rw [Finset.card_sdiff, Finset.inter_eq_left.2 hsub]
        have := Finset.card_le_card hsub; omega
      omega
    have hW2step : ∀ x ∈ W2, s x ∈ W0 ∧ s (s x) ∈ W0 := fun x hx => by
      have hx1 : x ∈ W1 := (Finset.mem_filter.1 hx).1
      have hne : s x ≠ xv := (Finset.mem_filter.1 hx).2
      have hsxW0 : s x ∈ W0 := hW1s x hx1
      exact ⟨hsxW0, Finset.mem_erase.2 ⟨fun h => hne (hs_inj (h.trans hsxv.symm)), hsA (s x) hsxW0⟩⟩
    obtain ⟨hD12c, hD12sub⟩ := dead_union_card W2
      ((Finset.filter_subset _ _).trans (Finset.erase_subset _ _)) hW2step
    have hDead8 : 8 ≤ #Dead := le_trans (by omega) (Finset.card_le_card hD12sub)
    by_cases hU10 : 10 ≤ #Uset
    · exact bound_n8_of_sum4 hodd hv hn (by change 43 ≤ 4 * #Uset + #Dead; omega)
    · -- U_ord = 8: add the 6 fresh dead pairs {(xv, w), (w, xv) | w ∈ W1, s w ∈ Uv}!
      have hUeq8 : #Uset = 8 := by
        rcases U_ord_even hodd A with ⟨U, hUe⟩
        change #Uset = U + U at hUe
        change 8 ≤ #Uset at hU8
        omega
      let Uv := W0.filter fun u => ¬ isL v u
      have hUset_eq : Uset = (Uv.image fun u => (v, u)) ∪ (Uv.image fun u => (u, v)) := by
        ext ⟨a, b⟩
        simp only [Uset, Uv, Finset.mem_filter, Finset.mem_offDiag, Finset.mem_union,
          Finset.mem_image, Prod.mk.injEq]
        constructor
        · rintro ⟨⟨haA, hbA, hab⟩, hUab⟩
          by_cases hav : a = v
          · subst hav
            left; exact ⟨b, ⟨Finset.mem_erase.2 ⟨hab.symm, hbA⟩, hUab⟩, rfl, rfl⟩
          · by_cases hbv : b = v
            · subst hbv
              right; exact ⟨a, ⟨Finset.mem_erase.2 ⟨hab, haA⟩, fun h => hUab (isLEdge_symm h)⟩, rfl, rfl⟩
            · exact absurd (hW0L a (Finset.mem_erase.2 ⟨hav, haA⟩)
                b (Finset.mem_erase.2 ⟨hbv, hbA⟩) hab) hUab
        · rintro (⟨u, ⟨huW0, hUvu⟩, rfl, rfl⟩ | ⟨u, ⟨huW0, hUvu⟩, rfl, rfl⟩)
          · exact ⟨⟨hvA, hW0A huW0, (Finset.mem_erase.1 huW0).1.symm⟩, hUvu⟩
          · exact ⟨⟨hW0A huW0, hvA, (Finset.mem_erase.1 huW0).1⟩, fun h => hUvu (isLEdge_symm h)⟩
      have hdj_uv : Disjoint (Uv.image fun u => (v, u)) (Uv.image fun u => (u, v)) := by
        rw [Finset.disjoint_left]; intro p hp1 hp2
        rcases Finset.mem_image.1 hp1 with ⟨u1, hu1, rfl⟩
        rcases Finset.mem_image.1 hp2 with ⟨u2, hu2, heq⟩
        exact (Finset.mem_erase.1 (Finset.mem_filter.1 hu2).1).1 (Prod.mk.inj heq).1
      have hUvc : #Uv = 4 := by
        have h1 : #Uset = #Uv + #Uv := by
          rw [hUset_eq, Finset.card_union_of_disjoint hdj_uv,
            Finset.card_image_of_injective _ (fun _ _ h => (Prod.mk.inj h).2),
            Finset.card_image_of_injective _ (fun _ _ h => (Prod.mk.inj h).1)]
        omega
      let W3 := W1.filter fun w => s w ∈ Uv
      have hW3c : 3 ≤ #W3 := by
        have himg_eq : W3.image s = Uv ∩ W1.image s := by
          ext u; simp only [W3, Finset.mem_image, Finset.mem_filter, Finset.mem_inter]
          constructor
          · rintro ⟨w, ⟨hw1, hswU⟩, rfl⟩; exact ⟨hswU, w, hw1, rfl⟩
          · rintro ⟨huU, w, hw1, rfl⟩; exact ⟨w, ⟨hw1, huU⟩, rfl⟩
        have hsubW0 : Uv ∪ W1.image s ⊆ W0 := Finset.union_subset (Finset.filter_subset _ _)
          (fun u hu => by rcases Finset.mem_image.1 hu with ⟨w, hw1, rfl⟩; exact hW1s w hw1)
        have hle7 : #(Uv ∪ W1.image s) ≤ 7 := by rw [← hW0c]; exact Finset.card_le_card hsubW0
        have hu1 := Finset.card_union_add_card_inter Uv (W1.image s)
        have hW1s_c : #(W1.image s) = 6 := by rw [Finset.card_image_of_injective W1 hs_inj, hW1c]
        have hW3s_c : #(W3.image s) = #W3 := Finset.card_image_of_injective W3 hs_inj
        rw [← himg_eq, hW3s_c] at hu1
        omega
      let D12 := (W2.image fun x => (x, s x)) ∪ (W2.image fun x => (s x, x))
      let D3 := W3.image fun w => (xv, w)
      let D4 := W3.image fun w => (w, xv)
      have hD34sub : D3 ∪ D4 ⊆ Dead := by
        refine Finset.union_subset ?_ ?_
        · intro p hp; rcases Finset.mem_image.1 hp with ⟨w, hw3, rfl⟩
          have hw1 : w ∈ W1 := (Finset.mem_filter.1 hw3).1
          have hwW0 : w ∈ W0 := Finset.mem_of_mem_erase hw1
          have hne : xv ≠ w := (Finset.mem_erase.1 hw1).1.symm
          have hswU : ¬ isL v (s w) := (Finset.mem_filter.1 (Finset.mem_filter.1 hw3).2).2
          have hL : isL xv w := ⟨v, hvA, s w, hsA w hwW0, by rw [← hsxv]; dsimp [s]; ring⟩
          refine Finset.mem_filter.2 ⟨Finset.mem_offDiag.2 ⟨hW0A hxvW0, hW0A hwW0, hne⟩, hL, ?_⟩
          rintro ⟨c0, hc0, a0, ha0, hca, d, hd, b, hb, hdb, _, _⟩
          have hvs : v ≠ s w := fun h => hne (hs_inj (hsxv.trans h))
          have hdi := diff_inj_of_valid hodd hv hvA (hsA w hwW0) hc0 ha0 hvs
            (by rw [← hsxv] at *; dsimp [s] at hca ⊢; linear_combination hca)
          exact hswU ⟨d, hd, b, hb, by rw [← hdi.1, ← hdi.2] at hdb; exact hdb⟩
        · intro p hp; rcases Finset.mem_image.1 hp with ⟨w, hw3, rfl⟩
          have hw1 : w ∈ W1 := (Finset.mem_filter.1 hw3).1
          have hwW0 : w ∈ W0 := Finset.mem_of_mem_erase hw1
          have hne : w ≠ xv := (Finset.mem_erase.1 hw1).1
          have hswU : ¬ isL v (s w) := (Finset.mem_filter.1 (Finset.mem_filter.1 hw3).2).2
          have hL : isL w xv := ⟨s w, hsA w hwW0, v, hvA, by rw [← hsxv]; dsimp [s]; ring⟩
          refine Finset.mem_filter.2 ⟨Finset.mem_offDiag.2 ⟨hW0A hwW0, hW0A hxvW0, hne⟩, hL, ?_⟩
          rintro ⟨c0, hc0, a0, ha0, hca, d, hd, b, hb, hdb, _, _⟩
          have hvs : s w ≠ v := fun h => hne (hs_inj (h.trans hsxv.symm))
          have hdi := diff_inj_of_valid hodd hv (hsA w hwW0) hvA hc0 ha0 hvs
            (by rw [← hsxv] at *; dsimp [s] at hca ⊢; linear_combination hca)
          exact hswU (isLEdge_symm ⟨d, hd, b, hb, by rw [← hdi.1, ← hdi.2] at hdb; exact hdb⟩)
      have hdj34 : Disjoint D3 D4 := by
        rw [Finset.disjoint_left]; intro p hp3 hp4
        rcases Finset.mem_image.1 hp3 with ⟨w1, _, rfl⟩
        rcases Finset.mem_image.1 hp4 with ⟨w2, hw2, heq⟩
        exact (Finset.mem_erase.1 (Finset.mem_filter.1 hw2).1).1 (Prod.mk.inj heq).1
      have hdj12_34 : Disjoint D12 (D3 ∪ D4) := by
        rw [Finset.disjoint_left]; intro p hp12 hp34
        have hp_no_xv : p.1 ≠ xv ∧ p.2 ≠ xv := by
          rcases Finset.mem_union.1 hp12 with hp1 | hp2
          · rcases Finset.mem_image.1 hp1 with ⟨x, hx2, rfl⟩
            exact ⟨(Finset.mem_erase.1 (Finset.mem_filter.1 hx2).1).1, (Finset.mem_filter.1 hx2).2⟩
          · rcases Finset.mem_image.1 hp2 with ⟨x, hx2, rfl⟩
            exact ⟨(Finset.mem_filter.1 hx2).2, (Finset.mem_erase.1 (Finset.mem_filter.1 hx2).1).1⟩
        rcases Finset.mem_union.1 hp34 with hp3 | hp4
        · rcases Finset.mem_image.1 hp3 with ⟨w, _, rfl⟩; exact hp_no_xv.1 rfl
        · rcases Finset.mem_image.1 hp4 with ⟨w, _, rfl⟩; exact hp_no_xv.2 rfl
      have hDead14 : 14 ≤ #Dead := by
        have hle := Finset.card_le_card (Finset.union_subset hD12sub hD34sub)
        rw [Finset.card_union_of_disjoint hdj12_34, Finset.card_union_of_disjoint hdj34,
          Finset.card_image_of_injective _ (fun _ _ h => (Prod.mk.inj h).2),
          Finset.card_image_of_injective _ (fun _ _ h => (Prod.mk.inj h).1)] at hle
        change 2 * #W2 - 2 ≤ #D12 at hD12c
        omega
      exact bound_n8_of_sum4 hodd hv hn (by change 43 ≤ 4 * #Uset + #Dead; omega)
  · -- Case v ∉ s(W0): s maps W0 into W0, giving ≥ 12 dead pairs directly!
    push Not at hv_im
    have hW0s : ∀ x ∈ W0, s x ∈ W0 := fun x hx =>
      Finset.mem_erase.2 ⟨hv_im x hx, hsA x hx⟩
    obtain ⟨hD12c, hD12sub⟩ := dead_union_card W0 (Finset.Subset.refl W0)
      (fun x hx => ⟨hW0s x hx, hW0s (s x) (hW0s x hx)⟩)
    have hDead12 : 12 ≤ #Dead := le_trans (by omega) (Finset.card_le_card hD12sub)
    exact bound_n8_of_sum4 hodd hv hn (by change 43 ≤ 4 * #Uset + #Dead; change 8 ≤ #Uset at hU8; omega)

/-- Case `(P2)` for `n = 8`: a `U`-edge `{p, q}` with a common `L`-clique `W'` of size `≥ 4` is impossible. -/
private lemma bound_n8_P2 {N : ℕ} (hodd : N % 2 = 1) {A W' : Finset (ZMod N)}
    (hv : IsValidMod A) (hn : #A = 8) (hW'A : W' ⊆ A) (hW'4 : 4 ≤ #W')
    {p q : ZMod N} (hpA : p ∈ A) (hqA : q ∈ A) (hpq : p ≠ q) (hpW : p ∉ W') (hqW : q ∉ W')
    (hpqU : ¬ ∃ u ∈ A, ∃ v ∈ A, 2 * (p - q) = u - v)
    (hW'L : ∀ x ∈ W', ∀ y ∈ W', x ≠ y → ∃ u ∈ A, ∃ v ∈ A, 2 * (x - y) = u - v)
    (hW'pq : ∀ x ∈ W', (∃ u ∈ A, ∃ v ∈ A, 2 * (x - p) = u - v) ∧
                       (∃ u ∈ A, ∃ v ∈ A, 2 * (x - q) = u - v)) : False := by
  classical
  obtain ⟨p', q', hsw, ε, hε, C, hV, hT⟩ :=
    clique_dichotomy_of_U_edge hodd hv hW'A (by omega) hpA hqA hpq hpW hqW hpqU hW'L hW'pq
  have hp'A : p' ∈ A := by rcases hsw with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption
  have hq'A : q' ∈ A := by rcases hsw with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption
  have hp'q' : p' ≠ q' := by rcases hsw with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exact hpq; exact hpq.symm
  have hp'W : p' ∉ W' := by rcases hsw with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption
  have hq'W : q' ∉ W' := by rcases hsw with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption
  let S := (insert q' W').image fun x => 2 * ε * x + C
  let T := W'.image fun y => 4 * ε * y + C - 2 * ε * p'
  have hdj := outlier_disjoint_S_T (C := C) hodd hv (Finset.insert_subset hq'A hW'A) hW'A hp'A
    (fun h => by rcases Finset.mem_insert.1 h with rfl | h; exact hp'q' rfl; exact hp'W h) hε
  have hSA : S ⊆ A := fun g hg => by rcases Finset.mem_image.1 hg with ⟨x, hx, rfl⟩; exact hV x hx
  have hTA : T ⊆ A := fun g hg => by rcases Finset.mem_image.1 hg with ⟨x, hx, rfl⟩; exact hT x hx
  have hSc : #S = #W' + 1 := by
    rw [Finset.card_image_of_injective _ (fun a b h => mul_two_eps_cancel hodd hε (by linear_combination h)),
      Finset.card_insert_of_notMem hq'W]
  have hTc : #T = #W' := Finset.card_image_of_injective _ (fun a b h =>
    mul_two_cancel hodd (mul_two_eps_cancel hodd hε (by linear_combination h)))
  have hle : #S + #T ≤ #A := by
    rw [← Finset.card_union_of_disjoint hdj]
    exact Finset.card_le_card (Finset.union_subset hSA hTA)
  omega

/-- Case `(P3)` for `n = 8`: six distinct vertices `{u, v, p1, q1, p2, q2} ⊆ A` whose only `U`-edges
among them are `{p1, q1}` and `{p2, q2}` are impossible! -/
private lemma bound_n8_P3 {N : ℕ} (hodd : N % 2 = 1) {A : Finset (ZMod N)}
    (hv : IsValidMod A) {u v p1 q1 p2 q2 : ZMod N}
    (hu : u ∈ A) (hvA : v ∈ A) (hp1 : p1 ∈ A) (hq1 : q1 ∈ A) (hp2 : p2 ∈ A) (hq2 : q2 ∈ A)
    (huv : u ≠ v) (hup1 : u ≠ p1) (huq1 : u ≠ q1) (hup2 : u ≠ p2) (huq2 : u ≠ q2)
    (hvp1 : v ≠ p1) (hvq1 : v ≠ q1) (hvp2 : v ≠ p2) (hvq2 : v ≠ q2)
    (hp1q1 : p1 ≠ q1) (hp1p2 : p1 ≠ p2) (hp1q2 : p1 ≠ q2) (hq1p2 : q1 ≠ p2) (hq1q2 : q1 ≠ q2) (hp2q2 : p2 ≠ q2)
    (hU1 : ¬ ∃ a ∈ A, ∃ b ∈ A, 2 * (p1 - q1) = a - b)
    (hU2 : ¬ ∃ a ∈ A, ∃ b ∈ A, 2 * (p2 - q2) = a - b)
    (hL_other : ∀ x ∈ ({u, v, p1, q1, p2, q2} : Finset (ZMod N)),
      ∀ y ∈ ({u, v, p1, q1, p2, q2} : Finset (ZMod N)), x ≠ y →
      ¬ ((x = p1 ∧ y = q1) ∨ (x = q1 ∧ y = p1) ∨ (x = p2 ∧ y = q2) ∨ (x = q2 ∧ y = p2)) →
      ∃ a ∈ A, ∃ b ∈ A, 2 * (x - y) = a - b) : False := by
  classical
  let W1 : Finset (ZMod N) := {u, v, p2}
  have hW1A : W1 ⊆ A := by
    intro x hx; simp only [W1, Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl <;> assumption
  have hW1c : #W1 = 3 := by
    simp [W1, Finset.card_insert_of_notMem, huv, hup2, hvp2]
  have hp1W1 : p1 ∉ W1 := by simp [W1, hup1.symm, hvp1.symm, hp1p2]
  have hq1W1 : q1 ∉ W1 := by simp [W1, huq1.symm, hvq1.symm, hq1p2]
  have hS6 : ∀ z, z ∈ ({u, v, p1, q1, p2, q2} : Finset (ZMod N)) ↔
      z = u ∨ z = v ∨ z = p1 ∨ z = q1 ∨ z = p2 ∨ z = q2 := by
    intro z; simp only [Finset.mem_insert, Finset.mem_singleton]
  have hW1L : ∀ x ∈ W1, ∀ y ∈ W1, x ≠ y → ∃ a ∈ A, ∃ b ∈ A, 2 * (x - y) = a - b := by
    intro x hx y hy hxy
    simp only [W1, Finset.mem_insert, Finset.mem_singleton] at hx hy
    have hx6 : x ∈ ({u, v, p1, q1, p2, q2} : Finset (ZMod N)) := (hS6 x).2 (by
      rcases hx with rfl | rfl | rfl
      · exact Or.inl rfl
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))
    have hy6 : y ∈ ({u, v, p1, q1, p2, q2} : Finset (ZMod N)) := (hS6 y).2 (by
      rcases hy with rfl | rfl | rfl
      · exact Or.inl rfl
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))
    apply hL_other x hx6 y hy6 hxy
    rintro (⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩) <;>
    rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl
    all_goals first
      | exact hup1 h1 | exact huq1 h1 | exact hup2 h1 | exact huq2 h1
      | exact hvp1 h1 | exact hvq1 h1 | exact hvp2 h1 | exact hvq2 h1
      | exact hp1p2.symm h1 | exact hq1p2.symm h1 | exact hp2q2 h1
      | exact hup1 h2 | exact huq1 h2 | exact hup2 h2 | exact huq2 h2
      | exact hvp1 h2 | exact hvq1 h2 | exact hvp2 h2 | exact hvq2 h2
      | exact hp1p2.symm h2 | exact hq1p2.symm h2 | exact hp2q2 h2
  have hW1pq : ∀ x ∈ W1, (∃ a ∈ A, ∃ b ∈ A, 2 * (x - p1) = a - b) ∧
      (∃ a ∈ A, ∃ b ∈ A, 2 * (x - q1) = a - b) := by
    intro x hx
    simp only [W1, Finset.mem_insert, Finset.mem_singleton] at hx
    have hx6 : x ∈ ({u, v, p1, q1, p2, q2} : Finset (ZMod N)) := (hS6 x).2 (by
      rcases hx with rfl | rfl | rfl
      · exact Or.inl rfl
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))
    have hp16 : p1 ∈ ({u, v, p1, q1, p2, q2} : Finset (ZMod N)) := (hS6 p1).2 (Or.inr (Or.inr (Or.inl rfl)))
    have hq16 : q1 ∈ ({u, v, p1, q1, p2, q2} : Finset (ZMod N)) := (hS6 q1).2 (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
    constructor
    · apply hL_other x hx6 p1 hp16
        (by rcases hx with rfl | rfl | rfl <;> [exact hup1; exact hvp1; exact hp1p2.symm])
      rintro (⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩) <;>
      rcases hx with rfl | rfl | rfl
      all_goals first
        | exact hup1 h1 | exact huq1 h1 | exact hup2 h1 | exact huq2 h1
        | exact hvp1 h1 | exact hvq1 h1 | exact hvp2 h1 | exact hvq2 h1
        | exact hp1p2.symm h1 | exact hq1p2.symm h1 | exact hp2q2 h1
        | exact hp1q1 h2 | exact hp1p2 h2 | exact hp1q2 h2
    · apply hL_other x hx6 q1 hq16
        (by rcases hx with rfl | rfl | rfl <;> [exact huq1; exact hvq1; exact hq1p2.symm])
      rintro (⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩) <;>
      rcases hx with rfl | rfl | rfl
      all_goals first
        | exact hup1 h1 | exact huq1 h1 | exact hup2 h1 | exact huq2 h1
        | exact hvp1 h1 | exact hvq1 h1 | exact hvp2 h1 | exact hvq2 h1
        | exact hp1p2.symm h1 | exact hq1p2.symm h1 | exact hp2q2 h1
        | exact hp1q1.symm h2 | exact hq1p2 h2 | exact hq1q2 h2
  obtain ⟨p', q', hsw, ε, hε, C, hV, hT⟩ :=
    clique_dichotomy_of_U_edge hodd hv hW1A (by omega) hp1 hq1 hp1q1 hp1W1 hq1W1 hU1 hW1L hW1pq
  have hq'A : q' ∈ A := by rcases hsw with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption
  have huq' : u ≠ q' := by rcases hsw with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption
  have hvq' : v ≠ q' := by rcases hsw with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption
  have hq'q2 : q' ≠ q2 := by rcases hsw with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption
  have hp'q2 : p' ≠ q2 := by rcases hsw with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption
  let W2 : Finset (ZMod N) := {u, v, q'}
  have hW2A : W2 ⊆ A := by
    intro x hx; simp only [W2, Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl <;> assumption
  have hW2c : #W2 = 3 := by simp [W2, Finset.card_insert_of_notMem, huv, huq', hvq']
  have hq2W2 : q2 ∉ W2 := by simp [W2, huq2.symm, hvq2.symm, hq'q2.symm]
  have hW2V : ∀ x ∈ W2, 2 * ε * x + C ∈ A := by
    intro x hx; simp only [W2, Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with hx | hx | hx
    · rw [hx]; exact hV u (Finset.mem_insert_of_mem (by simp [W1]))
    · rw [hx]; exact hV v (Finset.mem_insert_of_mem (by simp [W1]))
    · rw [hx]; exact hV q' (Finset.mem_insert_self q' W1)
  have hq2W2L : ∀ x ∈ W2, ∃ a ∈ A, ∃ b ∈ A, 2 * (q2 - x) = a - b := by
    have hq26 : q2 ∈ ({u, v, p1, q1, p2, q2} : Finset (ZMod N)) := (hS6 q2).2 (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl)))))
    have hu6 : u ∈ ({u, v, p1, q1, p2, q2} : Finset (ZMod N)) := (hS6 u).2 (Or.inl rfl)
    have hv6 : v ∈ ({u, v, p1, q1, p2, q2} : Finset (ZMod N)) := (hS6 v).2 (Or.inr (Or.inl rfl))
    have hp16 : p1 ∈ ({u, v, p1, q1, p2, q2} : Finset (ZMod N)) := (hS6 p1).2 (Or.inr (Or.inr (Or.inl rfl)))
    have hq16 : q1 ∈ ({u, v, p1, q1, p2, q2} : Finset (ZMod N)) := (hS6 q1).2 (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
    intro x hx; simp only [W2, Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with hx | hx | hx
    · rw [hx]
      apply hL_other q2 hq26 u hu6 huq2.symm
      rintro (⟨h1, _⟩ | ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨_, h2⟩)
      · exact hp1q2.symm h1
      · exact hq1q2.symm h1
      · exact hp2q2.symm h1
      · exact hup2 h2
    · rw [hx]
      apply hL_other q2 hq26 v hv6 hvq2.symm
      rintro (⟨h1, _⟩ | ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨_, h2⟩)
      · exact hp1q2.symm h1
      · exact hq1q2.symm h1
      · exact hp2q2.symm h1
      · exact hvp2 h2
    · rw [hx]
      rcases hsw with ⟨_, hq'⟩ | ⟨_, hq'⟩
      · rw [hq']
        apply hL_other q2 hq26 q1 hq16 hq1q2.symm
        rintro (⟨h1, _⟩ | ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨_, h2⟩)
        · exact hp1q2.symm h1
        · exact hq1q2.symm h1
        · exact hp2q2.symm h1
        · exact hq1p2 h2
      · rw [hq']
        apply hL_other q2 hq26 p1 hp16 hp1q2.symm
        rintro (⟨h1, _⟩ | ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨_, h2⟩)
        · exact hp1q2.symm h1
        · exact hq1q2.symm h1
        · exact hp2q2.symm h1
        · exact hp1p2 h2
  rcases L_clique_extend_vertex hodd hv hW2A (by omega) hε hW2V hq2 hq2W2 hq2W2L with hq2V | hq2T
  · have hp2V : 2 * ε * p2 + C ∈ A := hV p2 (Finset.mem_insert_of_mem (by simp [W1]))
    rcases hε with rfl | rfl
    · exact hU2 ⟨2 * 1 * p2 + C, hp2V, 2 * 1 * q2 + C, hq2V, by ring⟩
    · exact hU2 ⟨2 * (-1) * q2 + C, hq2V, 2 * (-1) * p2 + C, hp2V, by ring⟩
  · have htu1 : 4 * ε * u + C - 2 * ε * p' ∈ A := hT u (by simp [W1])
    have htv1 : 4 * ε * v + C - 2 * ε * p' ∈ A := hT v (by simp [W1])
    have htu2 : 4 * ε * u + C - 2 * ε * q2 ∈ A := hq2T u (by simp [W2])
    have htv2 : 4 * ε * v + C - 2 * ε * q2 ∈ A := hq2T v (by simp [W2])
    have hdiff : (4 * ε * u + C - 2 * ε * p') - (4 * ε * u + C - 2 * ε * q2) =
        (4 * ε * v + C - 2 * ε * p') - (4 * ε * v + C - 2 * ε * q2) := by ring
    have hne : 4 * ε * u + C - 2 * ε * p' ≠ 4 * ε * u + C - 2 * ε * q2 := fun h =>
      hp'q2 (mul_two_eps_cancel hodd hε (by linear_combination -h))
    have hdi := diff_inj_of_valid hodd hv htu1 htu2 htv1 htv2 hne hdiff
    exact huv (mul_two_cancel hodd (mul_two_eps_cancel hodd hε (by linear_combination hdi.1)))

/-- Pure graph dichotomy on 8 vertices with `U_ord ∈ {8, 10}` (`4` or `5` undirected `U`-edges):
every such graph satisfies `(P1)` (star), `(P2)` (a `U`-edge with an `L`-clique of size 4 in its common
`L`-neighborhood), or `(P3)` (a 6-vertex induced `2 K_2 ⊔ 2 K_1`). -/
private lemma graph8_P1_P2_P3 {α : Type} [DecidableEq α] (A : Finset α)
    (isL : α → α → Prop) [DecidableRel isL]
    (hL_symm : ∀ x y, isL x y → isL y x)
    (hn : #A = 8)
    (hU810 : #(A.offDiag.filter fun p => ¬ isL p.1 p.2) = 8 ∨
             #(A.offDiag.filter fun p => ¬ isL p.1 p.2) = 10) :
    (∃ v ∈ A, ∀ x ∈ A.erase v, ∀ y ∈ A.erase v, x ≠ y → isL x y) ∨
    (∃ p ∈ A, ∃ q ∈ A, p ≠ q ∧ ¬ isL p q ∧
      ∃ W' : Finset α, W' ⊆ A ∧ p ∉ W' ∧ q ∉ W' ∧ 4 ≤ #W' ∧
        (∀ x ∈ W', ∀ y ∈ W', x ≠ y → isL x y) ∧
        (∀ x ∈ W', isL x p ∧ isL x q)) ∨
    (∃ u ∈ A, ∃ v ∈ A, ∃ p1 ∈ A, ∃ q1 ∈ A, ∃ p2 ∈ A, ∃ q2 ∈ A,
      u ≠ v ∧ u ≠ p1 ∧ u ≠ q1 ∧ u ≠ p2 ∧ u ≠ q2 ∧
      v ≠ p1 ∧ v ≠ q1 ∧ v ≠ p2 ∧ v ≠ q2 ∧
      p1 ≠ q1 ∧ p1 ≠ p2 ∧ p1 ≠ q2 ∧ q1 ≠ p2 ∧ q1 ≠ q2 ∧ p2 ≠ q2 ∧
      ¬ isL p1 q1 ∧ ¬ isL p2 q2 ∧
      ∀ x ∈ ({u, v, p1, q1, p2, q2} : Finset α),
        ∀ y ∈ ({u, v, p1, q1, p2, q2} : Finset α), x ≠ y →
        ¬ ((x = p1 ∧ y = q1) ∨ (x = q1 ∧ y = p1) ∨ (x = p2 ∧ y = q2) ∨ (x = q2 ∧ y = p2)) →
        isL x y) := by
  let isU : α → α → Prop := fun x y => ¬ isL x y
  have hU_symm : ∀ x y, isU x y → isU y x := fun x y h h' => h (hL_symm y x h')
  let Uedges (S : Finset α) := S.offDiag.filter fun p => isU p.1 p.2
  let N_U (S : Finset α) (x : α) := S.filter fun y => y ≠ x ∧ isU x y
  change #(Uedges A) = 8 ∨ #(Uedges A) = 10 at hU810
  -- Helper: removing one vertex z ∈ S reduces #Uedges(S) by exactly 2 * #(N_U S z)!
  have card_Uedges_erase : ∀ (S : Finset α) (z : α), z ∈ S →
      #(Uedges (S.erase z)) + 2 * #(N_U S z) = #(Uedges S) := by
    intro S z hzS
    let E1 := (N_U S z).image fun y => (z, y)
    let E2 := (N_U S z).image fun y => (y, z)
    have hsplit : Uedges S = Uedges (S.erase z) ∪ (E1 ∪ E2) := by
      ext ⟨a, b⟩
      simp only [Uedges, N_U, E1, E2, Finset.mem_filter, Finset.mem_offDiag, Finset.mem_union,
        Finset.mem_image, Finset.mem_erase, Prod.mk.injEq]
      constructor
      · rintro ⟨⟨haS, hbS, hab⟩, hUab⟩
        by_cases haz : a = z
        · subst a; right; left; exact ⟨b, ⟨hbS, hab.symm, hUab⟩, rfl, rfl⟩
        · by_cases hbz : b = z
          · subst b; right; right; exact ⟨a, ⟨haS, hab, hU_symm a z hUab⟩, rfl, rfl⟩
          · left; exact ⟨⟨⟨haz, haS⟩, ⟨hbz, hbS⟩, hab⟩, hUab⟩
      · rintro (⟨⟨⟨_, haS⟩, ⟨_, hbS⟩, hab⟩, hUab⟩ | ⟨y, ⟨hyS, hyz, hUzy⟩, rfl, rfl⟩ |
          ⟨y, ⟨hyS, hyz, hUzy⟩, rfl, rfl⟩)
        · exact ⟨⟨haS, hbS, hab⟩, hUab⟩
        · exact ⟨⟨hzS, hyS, hyz.symm⟩, hUzy⟩
        · exact ⟨⟨hyS, hzS, hyz⟩, hU_symm z y hUzy⟩
    have hdj12 : Disjoint E1 E2 := by
      rw [Finset.disjoint_left]; intro p hp1 hp2
      rcases Finset.mem_image.1 hp1 with ⟨y1, _, rfl⟩
      rcases Finset.mem_image.1 hp2 with ⟨y2, hy2, heq⟩
      exact (Finset.mem_filter.1 hy2).2.1 (Prod.mk.inj heq).1
    have hdj_er : Disjoint (Uedges (S.erase z)) (E1 ∪ E2) := by
      rw [Finset.disjoint_left]; intro p hp1 hp2
      rcases Finset.mem_offDiag.1 (Finset.mem_filter.1 hp1).1 with ⟨h1, h2, _⟩
      rcases Finset.mem_union.1 hp2 with h | h
      · rcases Finset.mem_image.1 h with ⟨_, _, rfl⟩; exact (Finset.mem_erase.1 h1).1 rfl
      · rcases Finset.mem_image.1 h with ⟨_, _, rfl⟩; exact (Finset.mem_erase.1 h2).1 rfl
    rw [hsplit, Finset.card_union_of_disjoint hdj_er, Finset.card_union_of_disjoint hdj12,
      Finset.card_image_of_injective _ (fun _ _ h => (Prod.mk.inj h).2),
      Finset.card_image_of_injective _ (fun _ _ h => (Prod.mk.inj h).1)]
    omega
  -- Helper: Uedges S = ∅ iff S is an L-clique!
  have isL_of_Uedges_zero : ∀ (S : Finset α), #(Uedges S) = 0 →
      ∀ x ∈ S, ∀ y ∈ S, x ≠ y → isL x y := by
    intro S h0 x hx y hy hxy
    by_contra hU
    have : 0 < #(Uedges S) := Finset.card_pos.2 ⟨(x, y),
      Finset.mem_filter.2 ⟨Finset.mem_offDiag.2 ⟨hx, hy, hxy⟩, hU⟩⟩
    omega
  -- Helper: #Uedges S ≤ 2 ⇒ ∃ W' ⊆ S, #S - 1 ≤ #W' ∧ L-clique(W')!
  have clique_of_le_two : ∀ (S : Finset α), #(Uedges S) ≤ 2 →
      ∃ W' : Finset α, W' ⊆ S ∧ #S - 1 ≤ #W' ∧ ∀ x ∈ W', ∀ y ∈ W', x ≠ y → isL x y := by
    intro S h2
    by_cases h0 : #(Uedges S) = 0
    · exact ⟨S, Finset.Subset.refl S, by omega, isL_of_Uedges_zero S h0⟩
    · obtain ⟨⟨x, y⟩, hxy⟩ := Finset.card_pos.1 (by omega : 0 < #(Uedges S))
      rcases Finset.mem_filter.1 hxy with ⟨hxyO, hUxy⟩
      rcases Finset.mem_offDiag.1 hxyO with ⟨hxS, hyS, hxyne⟩
      have hdeg1 : 1 ≤ #(N_U S x) := Finset.card_pos.2 ⟨y, Finset.mem_filter.2 ⟨hyS, hxyne.symm, hUxy⟩⟩
      have her := card_Uedges_erase S x hxS
      refine ⟨S.erase x, Finset.erase_subset x S, by rw [Finset.card_erase_of_mem hxS],
        isL_of_Uedges_zero (S.erase x) (by omega)⟩
  -- Helper: #Uedges S ≤ 4 ∧ (∃ z ∈ S, 2 ≤ #(N_U S z)) ⇒ ∃ W' ⊆ S, #S - 1 ≤ #W' ∧ L-clique(W')!
  have clique_of_le_four_deg2 : ∀ (S : Finset α), #(Uedges S) ≤ 4 →
      (∃ z ∈ S, 2 ≤ #(N_U S z)) →
      ∃ W' : Finset α, W' ⊆ S ∧ #S - 1 ≤ #W' ∧ ∀ x ∈ W', ∀ y ∈ W', x ≠ y → isL x y := by
    intro S h4 ⟨z, hzS, hdz⟩
    have her := card_Uedges_erase S z hzS
    refine ⟨S.erase z, Finset.erase_subset z S, by rw [Finset.card_erase_of_mem hzS],
      isL_of_Uedges_zero (S.erase z) (by omega)⟩
  -- Helper: given a U-edge (p, q) and an L-clique W' ⊆ A \ {p, q} of size ≥ 4 with all x ∈ W' L-adjacent to p, q, conclude P2!
  let P2Prop : Prop :=
    ∃ p ∈ A, ∃ q ∈ A, p ≠ q ∧ ¬ isL p q ∧
      ∃ W' : Finset α, W' ⊆ A ∧ p ∉ W' ∧ q ∉ W' ∧ 4 ≤ #W' ∧
        (∀ x ∈ W', ∀ y ∈ W', x ≠ y → isL x y) ∧ (∀ x ∈ W', isL x p ∧ isL x q)
  have mk_P2 : ∀ (p q : α), p ∈ A → q ∈ A → p ≠ q → isU p q →
      ∀ W' : Finset α, W' ⊆ A → p ∉ W' → q ∉ W' → 4 ≤ #W' →
      (∀ x ∈ W', ∀ y ∈ W', x ≠ y → isL x y) → (∀ x ∈ W', isL x p ∧ isL x q) → P2Prop :=
    fun p q hp hq hpq hUpq W' hW'A hpW hqW h4 hL hLpq => ⟨p, hp, q, hq, hpq, hUpq, W', hW'A, hpW, hqW, h4, hL, hLpq⟩
  -- Helper: #Uedges S is always even (by induction via card_Uedges_erase)!
  have card_Uedges_even : ∀ (S : Finset α), Even #(Uedges S) := fun S => by
    induction S using Finset.induction with
    | empty => simp [Uedges]
    | @insert z T hzT ih =>
      have her := card_Uedges_erase (insert z T) z (Finset.mem_insert_self z T)
      rw [Finset.erase_insert hzT] at her
      rcases ih with ⟨k, hk⟩
      exact ⟨k + #(N_U (insert z T) z), by omega⟩
  -- Helper: ∑_{x ∈ S} #(N_U S x) = #(Uedges S)!
  have sum_deg_eq : ∀ (S : Finset α), ∑ x ∈ S, #(N_U S x) = #(Uedges S) := fun S => by
    have h1 : Uedges S = S.biUnion (fun x => (N_U S x).image fun y => (x, y)) := by
      ext ⟨a, b⟩
      simp only [Uedges, N_U, Finset.mem_filter, Finset.mem_offDiag, Finset.mem_biUnion,
        Finset.mem_image, Prod.mk.injEq]
      constructor
      · rintro ⟨⟨haS, hbS, hab⟩, hUab⟩; exact ⟨a, haS, b, ⟨hbS, hab.symm, hUab⟩, rfl, rfl⟩
      · rintro ⟨x, hxS, y, ⟨hyS, hyx, hUxy⟩, rfl, rfl⟩; exact ⟨⟨hxS, hyS, hyx.symm⟩, hUxy⟩
    rw [h1, Finset.card_biUnion]
    · refine Finset.sum_congr rfl fun x _ => (Finset.card_image_of_injective _ (fun _ _ h => (Prod.mk.inj h).2)).symm
    · intro x _ y _ hxy
      change Disjoint _ _
      rw [Finset.disjoint_left]; intro p hp1 hp2
      rcases Finset.mem_image.1 hp1 with ⟨_, _, rfl⟩
      rcases Finset.mem_image.1 hp2 with ⟨_, _, heq⟩
      exact hxy (Prod.mk.inj heq).1.symm
  -- Step 1: Check max U-degree!
  obtain ⟨v, hvA, hvmax⟩ := Finset.exists_max_image A (fun x => #(N_U A x)) (Finset.card_pos.1 (by omega))
  have her_v := card_Uedges_erase A v hvA
  -- Case 1a: all U-edges are incident to v => (P1)!
  by_cases hstar : #(Uedges (A.erase v)) = 0
  · exact Or.inl ⟨v, hvA, isL_of_Uedges_zero (A.erase v) hstar⟩
  -- Case 1b: 1 or 2 undirected U-edges inside A.erase v (#Uedges ∈ {2, 4}) => (P2)!
  by_cases hrem4 : #(Uedges (A.erase v)) ≤ 4
  · right; left
    let R := A.erase v
    change #(Uedges R) ≠ 0 at hstar
    change #(Uedges R) ≤ 4 at hrem4
    have hRc : #R = 7 := by rw [Finset.card_erase_of_mem hvA, hn]
    obtain ⟨⟨p, q⟩, hpq_mem⟩ := Finset.card_pos.1 (by omega : 0 < #(Uedges R))
    rcases Finset.mem_filter.1 hpq_mem with ⟨hpqO, hUpq⟩
    rcases Finset.mem_offDiag.1 hpqO with ⟨hpR, hqR, hpq⟩
    have hpA : p ∈ A := Finset.mem_of_mem_erase hpR
    have hqA : q ∈ A := Finset.mem_of_mem_erase hqR
    let R' := (R.erase p).erase q
    have hR'c : #R' = 5 := by
      rw [Finset.card_erase_of_mem (Finset.mem_erase.2 ⟨hpq.symm, hqR⟩),
        Finset.card_erase_of_mem hpR, hRc]
    -- All U-edges in R other than (p,q), (q,p): at most 1 undirected edge!
    let Rest := ((Uedges R).erase (p, q)).erase (q, p)
    have hqp_mem : (q, p) ∈ Uedges R :=
      Finset.mem_filter.2 ⟨Finset.mem_offDiag.2 ⟨hqR, hpR, hpq.symm⟩, hU_symm p q hUpq⟩
    have hRest_le2 : #Rest ≤ 2 := by
      have hne : (q, p) ≠ (p, q) := fun h => hpq (Prod.mk.inj h).1.symm
      rw [Finset.card_erase_of_mem (Finset.mem_erase.2 ⟨hne, hqp_mem⟩),
        Finset.card_erase_of_mem hpq_mem]
      omega
    have mk_from_W' : ∀ W' : Finset α, W' ⊆ R' → 4 ≤ #W' →
        (∀ e ∈ Rest, e.1 ∉ W' ∨ e.2 ∉ W') →
        (∀ e ∈ Rest, (e.1 = p ∨ e.1 = q) → e.2 ∉ W') →
        (∀ e ∈ Rest, (e.2 = p ∨ e.2 = q) → e.1 ∉ W') → P2Prop := by
      intro W' hW'R' hW'4 hno_in hno_pq1 hno_pq2
      have hW'subR : W' ⊆ R := hW'R'.trans ((Finset.erase_subset _ _).trans (Finset.erase_subset _ _))
      have hpW' : p ∉ W' := fun h => (Finset.mem_erase.1 (Finset.mem_erase.1 (hW'R' h)).2).1 rfl
      have hqW' : q ∉ W' := fun h => (Finset.mem_erase.1 (hW'R' h)).1 rfl
      refine mk_P2 p q hpA hqA hpq hUpq W' (hW'subR.trans (Finset.erase_subset _ _)) hpW' hqW' hW'4 ?_ ?_
      · intro x hx y hy hxy
        by_contra hUxy
        have hmem : (x, y) ∈ Rest := Finset.mem_erase.2 ⟨fun h => hqW' ((Prod.mk.inj h).1 ▸ hx),
          Finset.mem_erase.2 ⟨fun h => hpW' ((Prod.mk.inj h).1 ▸ hx),
            Finset.mem_filter.2 ⟨Finset.mem_offDiag.2 ⟨hW'subR hx, hW'subR hy, hxy⟩, hUxy⟩⟩⟩
        rcases hno_in (x, y) hmem with h1 | h2
        · exact h1 hx
        · exact h2 hy
      · intro x hx
        constructor
        · by_contra hUxp
          have hmem : (x, p) ∈ Rest := Finset.mem_erase.2 ⟨fun h => hqW' ((Prod.mk.inj h).1 ▸ hx),
            Finset.mem_erase.2 ⟨fun h => hpW' ((Prod.mk.inj h).1 ▸ hx),
              Finset.mem_filter.2 ⟨Finset.mem_offDiag.2 ⟨hW'subR hx, hpR, fun h => hpW' (by dsimp at h; exact h ▸ hx)⟩, hUxp⟩⟩⟩
          exact hno_pq2 (x, p) hmem (Or.inl rfl) hx
        · by_contra hUxq
          have hmem : (x, q) ∈ Rest := Finset.mem_erase.2 ⟨fun h => hqW' ((Prod.mk.inj h).1 ▸ hx),
            Finset.mem_erase.2 ⟨fun h => hpW' ((Prod.mk.inj h).1 ▸ hx),
              Finset.mem_filter.2 ⟨Finset.mem_offDiag.2 ⟨hW'subR hx, hqR, fun h => hqW' (by dsimp at h; exact h ▸ hx)⟩, hUxq⟩⟩⟩
          exact hno_pq2 (x, q) hmem (Or.inr rfl) hx
    by_cases hRest0 : #Rest = 0
    · exact mk_from_W' R' (Finset.Subset.refl R') (by omega)
        (fun e he => by have := Finset.card_pos.2 ⟨e, he⟩; omega)
        (fun e he => by have := Finset.card_pos.2 ⟨e, he⟩; omega)
        (fun e he => by have := Finset.card_pos.2 ⟨e, he⟩; omega)
    · obtain ⟨⟨r, s⟩, hrs_mem⟩ := Finset.card_pos.1 (by omega : 0 < #Rest)
      have hrs_in_U : (r, s) ∈ Uedges R := Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hrs_mem)
      rcases Finset.mem_filter.1 hrs_in_U with ⟨hrsO, hUrs⟩
      rcases Finset.mem_offDiag.1 hrsO with ⟨hrR, hsR, hrs⟩
      have hsr_mem : (s, r) ∈ Rest := by
        have h1 : (r, s) ≠ (q, p) := (Finset.mem_erase.1 hrs_mem).1
        have h2 : (r, s) ≠ (p, q) := (Finset.mem_erase.1 (Finset.mem_erase.1 hrs_mem).2).1
        refine Finset.mem_erase.2 ⟨fun h => h2 (by rw [Prod.mk.inj h |>.1, Prod.mk.inj h |>.2]),
          Finset.mem_erase.2 ⟨fun h => h1 (by rw [Prod.mk.inj h |>.1, Prod.mk.inj h |>.2]),
            Finset.mem_filter.2 ⟨Finset.mem_offDiag.2 ⟨hsR, hrR, hrs.symm⟩, hU_symm r s hUrs⟩⟩⟩
      have hRest_eq : Rest = {(r, s), (s, r)} := by
        symm; apply Finset.eq_of_subset_of_card_le
        · intro e he; simp only [Finset.mem_insert, Finset.mem_singleton] at he
          rcases he with rfl | rfl <;> assumption
        · rw [Finset.card_pair (fun h => hrs (Prod.mk.inj h).1)]; exact hRest_le2
      -- At least one of r, s lies in R' (since (r, s) ≠ (p, q) and (r, s) ≠ (q, p))!
      have hex_z : ∃ z ∈ R', z = r ∨ z = s := by
        by_cases hr' : r ∈ R'
        · exact ⟨r, hr', Or.inl rfl⟩
        · by_cases hs' : s ∈ R'
          · exact ⟨s, hs', Or.inr rfl⟩
          · exfalso
            have hrpq : r = p ∨ r = q := by
              by_contra h; push Not at h
              exact hr' (Finset.mem_erase.2 ⟨h.2, Finset.mem_erase.2 ⟨h.1, hrR⟩⟩)
            have hspq : s = p ∨ s = q := by
              by_contra h; push Not at h
              exact hs' (Finset.mem_erase.2 ⟨h.2, Finset.mem_erase.2 ⟨h.1, hsR⟩⟩)
            have h1 : (r, s) ≠ (q, p) := (Finset.mem_erase.1 hrs_mem).1
            have h2 : (r, s) ≠ (p, q) := (Finset.mem_erase.1 (Finset.mem_erase.1 hrs_mem).2).1
            rcases hrpq with rfl | rfl <;> rcases hspq with rfl | rfl
            · exact hrs rfl
            · exact h2 rfl
            · exact h1 rfl
            · exact hrs rfl
      rcases hex_z with ⟨z, hzR', hzr | hzs⟩
      · refine mk_from_W' (R'.erase z) (Finset.erase_subset z R') (by rw [Finset.card_erase_of_mem hzR', hR'c]) ?_ ?_ ?_
        · intro e he; rw [hRest_eq] at he; simp only [Finset.mem_insert, Finset.mem_singleton] at he
          rcases he with rfl | rfl
          · left; exact hzr ▸ Finset.notMem_erase z R'
          · right; exact hzr ▸ Finset.notMem_erase z R'
        · intro e he hpq1; rw [hRest_eq] at he; simp only [Finset.mem_insert, Finset.mem_singleton] at he
          rcases he with rfl | rfl
          · exfalso; rcases hpq1 with rfl | rfl
            · exact (Finset.mem_erase.1 (Finset.mem_erase.1 (hzr ▸ hzR')).2).1 rfl
            · exact (Finset.mem_erase.1 (hzr ▸ hzR')).1 rfl
          · exact hzr ▸ Finset.notMem_erase z R'
        · intro e he hpq2; rw [hRest_eq] at he; simp only [Finset.mem_insert, Finset.mem_singleton] at he
          rcases he with rfl | rfl
          · exact hzr ▸ Finset.notMem_erase z R'
          · exfalso; rcases hpq2 with rfl | rfl
            · exact (Finset.mem_erase.1 (Finset.mem_erase.1 (hzr ▸ hzR')).2).1 rfl
            · exact (Finset.mem_erase.1 (hzr ▸ hzR')).1 rfl
      · refine mk_from_W' (R'.erase z) (Finset.erase_subset z R') (by rw [Finset.card_erase_of_mem hzR', hR'c]) ?_ ?_ ?_
        · intro e he; rw [hRest_eq] at he; simp only [Finset.mem_insert, Finset.mem_singleton] at he
          rcases he with rfl | rfl
          · right; exact hzs ▸ Finset.notMem_erase z R'
          · left; exact hzs ▸ Finset.notMem_erase z R'
        · intro e he hpq1; rw [hRest_eq] at he; simp only [Finset.mem_insert, Finset.mem_singleton] at he
          rcases he with rfl | rfl
          · exact hzs ▸ Finset.notMem_erase z R'
          · exfalso; rcases hpq1 with rfl | rfl
            · exact (Finset.mem_erase.1 (Finset.mem_erase.1 (hzs ▸ hzR')).2).1 rfl
            · exact (Finset.mem_erase.1 (hzs ▸ hzR')).1 rfl
        · intro e he hpq2; rw [hRest_eq] at he; simp only [Finset.mem_insert, Finset.mem_singleton] at he
          rcases he with rfl | rfl
          · exfalso; rcases hpq2 with rfl | rfl
            · exact (Finset.mem_erase.1 (Finset.mem_erase.1 (hzs ▸ hzR')).2).1 rfl
            · exact (Finset.mem_erase.1 (hzs ▸ hzR')).1 rfl
          · exact hzs ▸ Finset.notMem_erase z R'
  -- Step 2: Now #(Uedges (A.erase v)) ≥ 6 and #(Uedges A) ≤ 10 ⇒ max U-degree ≤ 2!
  have hmax2 : ∀ x ∈ A, #(N_U A x) ≤ 2 := by
    intro x hx
    have hle := hvmax x hx
    rcases card_Uedges_even (A.erase v) with ⟨k, hk⟩
    rcases hU810 with h8 | h10 <;> omega
  -- Helper: isolated K_2 predicate: p, q ∈ A, p ≠ q, isU p q, deg(p) = 1, deg(q) = 1
  let isIsoK2 : α → α → Prop := fun p q =>
    p ∈ A ∧ q ∈ A ∧ p ≠ q ∧ isU p q ∧ #(N_U A p) = 1 ∧ #(N_U A q) = 1
  have iso_only_nbr : ∀ {p q y : α}, isIsoK2 p q → y ∈ A → y ≠ p → y ≠ q → isL p y ∧ isL q y := by
    rintro p q y ⟨hpA, hqA, hpq, hUpq, hdp, hdq⟩ hyA hyp hyq
    constructor
    · by_contra hUpy
      have hsub : ({q, y} : Finset α) ⊆ N_U A p := by
        intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
        rcases hz with rfl | rfl
        · exact Finset.mem_filter.2 ⟨hqA, hpq.symm, hUpq⟩
        · exact Finset.mem_filter.2 ⟨hyA, hyp, hUpy⟩
      have := Finset.card_le_card hsub; rw [Finset.card_pair hyq.symm] at this; omega
    · by_contra hUqy
      have hsub : ({p, y} : Finset α) ⊆ N_U A q := by
        intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
        rcases hz with hz | hz
        · rw [hz]; exact Finset.mem_filter.2 ⟨hpA, hpq, hU_symm p q hUpq⟩
        · rw [hz]; exact Finset.mem_filter.2 ⟨hyA, hyq, hUqy⟩
      have := Finset.card_le_card hsub; rw [Finset.card_pair hyp.symm] at this; omega
  -- Case 2a: Two disjoint isolated K_2s ⇒ (P3)!
  by_cases h2iso : ∃ p1 q1 p2 q2, isIsoK2 p1 q1 ∧ isIsoK2 p2 q2 ∧
      p1 ≠ p2 ∧ p1 ≠ q2 ∧ q1 ≠ p2 ∧ q1 ≠ q2
  · right; right
    rcases h2iso with ⟨p1, q1, p2, q2, hi1, hi2, hp1p2, hp1q2, hq1p2, hq1q2⟩
    rcases hi1 with ⟨hp1A, hq1A, hp1q1, hU1, hdp1, hdq1⟩
    rcases hi2 with ⟨hp2A, hq2A, hp2q2, hU2, hdp2, hdq2⟩
    let R4 := (((A.erase p1).erase q1).erase p2).erase q2
    have hR4c : #R4 = 4 := by
      rw [Finset.card_erase_of_mem (Finset.mem_erase.2 ⟨hp2q2.symm, Finset.mem_erase.2 ⟨hq1q2.symm,
            Finset.mem_erase.2 ⟨hp1q2.symm, hq2A⟩⟩⟩),
          Finset.card_erase_of_mem (Finset.mem_erase.2 ⟨hq1p2.symm, Finset.mem_erase.2 ⟨hp1p2.symm, hp2A⟩⟩),
          Finset.card_erase_of_mem (Finset.mem_erase.2 ⟨hp1q1.symm, hq1A⟩),
          Finset.card_erase_of_mem hp1A, hn]
    have hR4_sub : R4 ⊆ A := (Finset.erase_subset _ _).trans ((Finset.erase_subset _ _).trans
      ((Finset.erase_subset _ _).trans (Finset.erase_subset _ _)))
    have hR4_Ule : #(Uedges R4) ≤ 10 := by
      have hsub : Uedges R4 ⊆ Uedges A := fun e he => by
        rcases Finset.mem_filter.1 he with ⟨hO, hU⟩
        rcases Finset.mem_offDiag.1 hO with ⟨h1, h2, hne⟩
        exact Finset.mem_filter.2 ⟨Finset.mem_offDiag.2 ⟨hR4_sub h1, hR4_sub h2, hne⟩, hU⟩
      have := Finset.card_le_card hsub; rcases hU810 with h | h <;> omega
    -- R4.offDiag has 12 elements, Uedges R4 ≤ 10, so ∃ (u, v) ∈ R4.offDiag with isL u v!
    have hL_ex : ∃ u ∈ R4, ∃ v ∈ R4, u ≠ v ∧ isL u v := by
      by_contra hno
      push Not at hno
      have heq : Uedges R4 = R4.offDiag := by
        ext ⟨a, b⟩; simp only [Uedges, Finset.mem_filter, Finset.mem_offDiag]
        exact ⟨fun h => h.1, fun h => ⟨h, hno a h.1 b h.2.1 h.2.2⟩⟩
      have h12 : #R4.offDiag = 12 := by rw [Finset.offDiag_card, hR4c]
      rw [heq, h12] at hR4_Ule; omega
    rcases hL_ex with ⟨u, huR4, w, hwR4, huw, hLuw⟩
    have huA : u ∈ A := hR4_sub huR4
    have hwA : w ∈ A := hR4_sub hwR4
    have huq2 : u ≠ q2 := (Finset.mem_erase.1 huR4).1
    have hup2 : u ≠ p2 := (Finset.mem_erase.1 (Finset.mem_erase.1 huR4).2).1
    have huq1 : u ≠ q1 := (Finset.mem_erase.1 (Finset.mem_erase.1 (Finset.mem_erase.1 huR4).2).2).1
    have hup1 : u ≠ p1 := (Finset.mem_erase.1 (Finset.mem_erase.1 (Finset.mem_erase.1 (Finset.mem_erase.1 huR4).2).2).2).1
    have hwq2 : w ≠ q2 := (Finset.mem_erase.1 hwR4).1
    have hwp2 : w ≠ p2 := (Finset.mem_erase.1 (Finset.mem_erase.1 hwR4).2).1
    have hwq1 : w ≠ q1 := (Finset.mem_erase.1 (Finset.mem_erase.1 (Finset.mem_erase.1 hwR4).2).2).1
    have hwp1 : w ≠ p1 := (Finset.mem_erase.1 (Finset.mem_erase.1 (Finset.mem_erase.1 (Finset.mem_erase.1 hwR4).2).2).2).1
    refine ⟨u, huA, w, hwA, p1, hp1A, q1, hq1A, p2, hp2A, q2, hq2A,
      huw, hup1, huq1, hup2, huq2, hwp1, hwq1, hwp2, hwq2,
      hp1q1, hp1p2, hp1q2, hq1p2, hq1q2, hp2q2, hU1, hU2, ?_⟩
    have hi1' : isIsoK2 p1 q1 := ⟨hp1A, hq1A, hp1q1, hU1, hdp1, hdq1⟩
    have hi2' : isIsoK2 p2 q2 := ⟨hp2A, hq2A, hp2q2, hU2, hdp2, hdq2⟩
    intro x hx y hy hxy hnot
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx hy
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl <;>
    rcases hy with rfl | rfl | rfl | rfl | rfl | rfl
    all_goals first
      | exact absurd rfl hxy
      | exact hLuw
      | exact hL_symm _ _ hLuw
      | exact absurd (Or.inl ⟨rfl, rfl⟩) hnot
      | exact absurd (Or.inr (Or.inl ⟨rfl, rfl⟩)) hnot
      | exact absurd (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))) hnot
      | exact absurd (Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩))) hnot
      | exact (iso_only_nbr hi1' huA hup1 huq1).1
      | exact (iso_only_nbr hi1' huA hup1 huq1).2
      | exact hL_symm _ _ (iso_only_nbr hi1' huA hup1 huq1).1
      | exact hL_symm _ _ (iso_only_nbr hi1' huA hup1 huq1).2
      | exact (iso_only_nbr hi1' hwA hwp1 hwq1).1
      | exact (iso_only_nbr hi1' hwA hwp1 hwq1).2
      | exact hL_symm _ _ (iso_only_nbr hi1' hwA hwp1 hwq1).1
      | exact hL_symm _ _ (iso_only_nbr hi1' hwA hwp1 hwq1).2
      | exact (iso_only_nbr hi2' huA hup2 huq2).1
      | exact (iso_only_nbr hi2' huA hup2 huq2).2
      | exact hL_symm _ _ (iso_only_nbr hi2' huA hup2 huq2).1
      | exact hL_symm _ _ (iso_only_nbr hi2' huA hup2 huq2).2
      | exact (iso_only_nbr hi2' hwA hwp2 hwq2).1
      | exact (iso_only_nbr hi2' hwA hwp2 hwq2).2
      | exact hL_symm _ _ (iso_only_nbr hi2' hwA hwp2 hwq2).1
      | exact hL_symm _ _ (iso_only_nbr hi2' hwA hwp2 hwq2).2
      | exact (iso_only_nbr hi1' hp2A hp1p2.symm hq1p2.symm).1
      | exact (iso_only_nbr hi1' hp2A hp1p2.symm hq1p2.symm).2
      | exact hL_symm _ _ (iso_only_nbr hi1' hp2A hp1p2.symm hq1p2.symm).1
      | exact hL_symm _ _ (iso_only_nbr hi1' hp2A hp1p2.symm hq1p2.symm).2
      | exact (iso_only_nbr hi1' hq2A hp1q2.symm hq1q2.symm).1
      | exact (iso_only_nbr hi1' hq2A hp1q2.symm hq1q2.symm).2
      | exact hL_symm _ _ (iso_only_nbr hi1' hq2A hp1q2.symm hq1q2.symm).1
      | exact hL_symm _ _ (iso_only_nbr hi1' hq2A hp1q2.symm hq1q2.symm).2
  -- Case 2b: At most 1 isolated K_2! Always satisfies (P2)!
  right; left
  -- Helper: if S ⊆ A has #S = 5, #Uedges S ≤ 4, and for every U-edge (a,b) in S,
  -- if #Uedges S = 4 then they share a vertex (no 2 disjoint edges in S both isolated in A, wait:
  -- specifically, if at most 1 vertex of S has a U-edge to A \ S, and no isolated K_2 in S in A, then ∃ W' ⊆ S, 4 ≤ #W' ∧ L-clique)!
  -- First, Subcase 2b-1: ∃ ONE isolated K_2 {p, q}!
  by_cases h1iso : ∃ p q, isIsoK2 p q
  · rcases h1iso with ⟨p, q, hpA, hqA, hpq, hUpq, hdp, hdq⟩
    have hipq : isIsoK2 p q := ⟨hpA, hqA, hpq, hUpq, hdp, hdq⟩
    let H := (A.erase p).erase q
    have hHc : #H = 6 := by rw [Finset.card_erase_of_mem (Finset.mem_erase.2 ⟨hpq.symm, hqA⟩), Finset.card_erase_of_mem hpA, hn]
    have hHA : H ⊆ A := (Finset.erase_subset _ _).trans (Finset.erase_subset _ _)
    have hH_U : #(Uedges H) ≤ 8 := by
      have h1 := card_Uedges_erase A p hpA
      have h2 := card_Uedges_erase (A.erase p) q (Finset.mem_erase.2 ⟨hpq.symm, hqA⟩)
      have hq_in_Ap : #(N_U (A.erase p) q) = 0 := by
        rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
        intro y hy
        rcases Finset.mem_filter.1 hy with ⟨hyAp, hyq, hUqy⟩
        rcases Finset.mem_erase.1 hyAp with ⟨hyp, hyA⟩
        exact hUqy (iso_only_nbr hipq hyA hyp hyq).2
      change #(Uedges H) + 2 * #(N_U (A.erase p) q) = #(Uedges (A.erase p)) at h2
      rcases hU810 with h | h <;> omega
    have hH_deg_eq : ∀ x ∈ H, N_U H x = N_U A x := fun x hx => by
      have hxq : x ≠ q := (Finset.mem_erase.1 hx).1
      have hxp : x ≠ p := (Finset.mem_erase.1 (Finset.mem_erase.1 hx).2).1
      have hxA : x ∈ A := hHA hx
      ext y; simp only [N_U, H, Finset.mem_filter, Finset.mem_erase]
      constructor
      · rintro ⟨⟨_, _, hyA⟩, hyx, hUxy⟩; exact ⟨hyA, hyx, hUxy⟩
      · rintro ⟨hyA, hyx, hUxy⟩
        have hyp : y ≠ p := fun h => hU_symm x p (h ▸ hUxy) (iso_only_nbr hipq hxA hxp hxq).1
        have hyq : y ≠ q := fun h => hU_symm x q (h ▸ hUxy) (iso_only_nbr hipq hxA hxp hxq).2
        exact ⟨⟨hyq, hyp, hyA⟩, hyx, hUxy⟩
    -- H has NO isolated K_2 (else contradicts h2iso)!
    have hH_no_iso : ∀ a ∈ H, ∀ b ∈ H, a ≠ b → isU a b → #(N_U H a) = 2 ∨ #(N_U H b) = 2 := by
      intro a ha b hb hab hUab
      have hda_pos : 1 ≤ #(N_U H a) := Finset.card_pos.2 ⟨b, Finset.mem_filter.2 ⟨hb, hab.symm, hUab⟩⟩
      have hdb_pos : 1 ≤ #(N_U H b) := Finset.card_pos.2 ⟨a, Finset.mem_filter.2 ⟨ha, hab, hU_symm a b hUab⟩⟩
      have hda2 : #(N_U H a) ≤ 2 := by rw [hH_deg_eq a ha]; exact hmax2 a (hHA ha)
      have hdb2 : #(N_U H b) ≤ 2 := by rw [hH_deg_eq b hb]; exact hmax2 b (hHA hb)
      by_contra hnot; push Not at hnot
      have hda1 : #(N_U A a) = 1 := by rw [← hH_deg_eq a ha]; omega
      have hdb1 : #(N_U A b) = 1 := by rw [← hH_deg_eq b hb]; omega
      have haq : a ≠ q := (Finset.mem_erase.1 ha).1
      have hap : a ≠ p := (Finset.mem_erase.1 (Finset.mem_erase.1 ha).2).1
      have hbq : b ≠ q := (Finset.mem_erase.1 hb).1
      have hbp : b ≠ p := (Finset.mem_erase.1 (Finset.mem_erase.1 hb).2).1
      exact h2iso ⟨p, q, a, b, hipq, ⟨hHA ha, hHA hb, hab, hUab, hda1, hdb1⟩,
        hap.symm, hbp.symm, haq.symm, hbq.symm⟩
    -- Build L-clique W' ⊆ H of size ≥ 4!
    have hW'_ex : ∃ W' : Finset α, W' ⊆ H ∧ 4 ≤ #W' ∧ ∀ x ∈ W', ∀ y ∈ W', x ≠ y → isL x y := by
      by_cases hH0 : #(Uedges H) = 0
      · exact ⟨H, Finset.Subset.refl H, by omega, isL_of_Uedges_zero H hH0⟩
      obtain ⟨⟨x0, y0⟩, hxy0⟩ := Finset.card_pos.1 (by omega : 0 < #(Uedges H))
      rcases Finset.mem_filter.1 hxy0 with ⟨hxyO, hUxy⟩
      rcases Finset.mem_offDiag.1 hxyO with ⟨hx0, hy0, hxyne⟩
      have hex_deg2 : ∃ z ∈ H, #(N_U H z) = 2 := by
        rcases hH_no_iso x0 hx0 y0 hy0 hxyne hUxy with h | h
        · exact ⟨x0, hx0, h⟩
        · exact ⟨y0, hy0, h⟩
      rcases hex_deg2 with ⟨z, hzH, hdz⟩
      let H' := H.erase z
      have hH'c : #H' = 5 := by rw [Finset.card_erase_of_mem hzH, hHc]
      have hH'U : #(Uedges H') ≤ 4 := by
        have h1 := card_Uedges_erase H z hzH
        change #(Uedges H') + 2 * #(N_U H z) = #(Uedges H) at h1
        omega
      by_cases hH'2 : #(Uedges H') ≤ 2
      · obtain ⟨W', hW'H', hW'c, hW'L⟩ := clique_of_le_two H' hH'2
        exact ⟨W', hW'H'.trans (Finset.erase_subset z H), by omega, hW'L⟩
      by_cases hH'deg2 : ∃ w ∈ H', 2 ≤ #(N_U H' w)
      · obtain ⟨W', hW'H', hW'c, hW'L⟩ := clique_of_le_four_deg2 H' hH'U hH'deg2
        exact ⟨W', hW'H'.trans (Finset.erase_subset z H), by omega, hW'L⟩
      -- H' has exactly 4 ordered U-edges and max deg ≤ 1, i.e., 2 disjoint edges {a,b}, {c,d}!
      push Not at hH'deg2
      have hH'U4 : #(Uedges H') = 4 := by
        rcases card_Uedges_even H' with ⟨k, hk⟩; omega
      obtain ⟨⟨a, b⟩, hab_mem⟩ := Finset.card_pos.1 (by omega : 0 < #(Uedges H'))
      rcases Finset.mem_filter.1 hab_mem with ⟨habO, hUab⟩
      rcases Finset.mem_offDiag.1 habO with ⟨haH', hbH', hab⟩
      have hba_mem : (b, a) ∈ Uedges H' :=
        Finset.mem_filter.2 ⟨Finset.mem_offDiag.2 ⟨hbH', haH', hab.symm⟩, hU_symm a b hUab⟩
      let E' := ((Uedges H').erase (a, b)).erase (b, a)
      have hE'2 : #E' = 2 := by
        rw [Finset.card_erase_of_mem (Finset.mem_erase.2 ⟨fun h => hab (Prod.mk.inj h).1.symm, hba_mem⟩),
          Finset.card_erase_of_mem hab_mem, hH'U4]
      obtain ⟨⟨c, d⟩, hcd_mem⟩ := Finset.card_pos.1 (by omega : 0 < #E')
      have hcd_U : (c, d) ∈ Uedges H' := Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hcd_mem)
      rcases Finset.mem_filter.1 hcd_U with ⟨hcdO, hUcd⟩
      rcases Finset.mem_offDiag.1 hcdO with ⟨hcH', hdH', hcd⟩
      have hdc_mem : (d, c) ∈ E' := by
        have h1 : (c, d) ≠ (b, a) := (Finset.mem_erase.1 hcd_mem).1
        have h2 : (c, d) ≠ (a, b) := (Finset.mem_erase.1 (Finset.mem_erase.1 hcd_mem).2).1
        refine Finset.mem_erase.2 ⟨fun h => h2 (by rw [Prod.mk.inj h |>.1, Prod.mk.inj h |>.2]),
          Finset.mem_erase.2 ⟨fun h => h1 (by rw [Prod.mk.inj h |>.1, Prod.mk.inj h |>.2]),
            Finset.mem_filter.2 ⟨Finset.mem_offDiag.2 ⟨hdH', hcH', hcd.symm⟩, hU_symm c d hUcd⟩⟩⟩
      have hU_H'_eq : Uedges H' = {(a, b), (b, a), (c, d), (d, c)} := by
        have hE'eq : E' = {(c, d), (d, c)} := by
          symm; apply Finset.eq_of_subset_of_card_le
          · intro e he; simp only [Finset.mem_insert, Finset.mem_singleton] at he
            rcases he with rfl | rfl <;> assumption
          · rw [Finset.card_pair (fun h => hcd (Prod.mk.inj h).1)]; omega
        ext e; constructor
        · intro he
          by_cases h1 : e = (a, b); · simp [h1]
          by_cases h2 : e = (b, a); · simp [h2]
          have : e ∈ E' := Finset.mem_erase.2 ⟨h2, Finset.mem_erase.2 ⟨h1, he⟩⟩
          rw [hE'eq] at this; simp only [Finset.mem_insert, Finset.mem_singleton] at this ⊢
          rcases this with rfl | rfl <;> simp
        · intro he; simp only [Finset.mem_insert, Finset.mem_singleton] at he
          rcases he with rfl | rfl | rfl | rfl
          · exact hab_mem
          · exact hba_mem
          · exact hcd_U
          · exact Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hdc_mem)
      -- {a, b} and {c, d} are disjoint (since max deg_{H'} ≤ 1)!
      have hdisj_abcd : a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d := by
        have hne_of_deg1 : ∀ (x y1 y2 : α), x ∈ H' → y1 ∈ H' → y2 ∈ H' →
            y1 ≠ x → y2 ≠ x → isU x y1 → isU x y2 → y1 = y2 := fun x y1 y2 hx hy1 hy2 h1 h2 hu1 hu2 => by
          by_contra h12
          have hsub : ({y1, y2} : Finset α) ⊆ N_U H' x := by
            intro w hw; simp only [Finset.mem_insert, Finset.mem_singleton] at hw
            rcases hw with hw | hw
            · rw [hw]; exact Finset.mem_filter.2 ⟨hy1, h1, hu1⟩
            · rw [hw]; exact Finset.mem_filter.2 ⟨hy2, h2, hu2⟩
          have := Finset.card_le_card hsub; rw [Finset.card_pair h12] at this
          have := hH'deg2 x hx; omega
        have h1 : (c, d) ≠ (b, a) := (Finset.mem_erase.1 hcd_mem).1
        have h2 : (c, d) ≠ (a, b) := (Finset.mem_erase.1 (Finset.mem_erase.1 hcd_mem).2).1
        refine ⟨fun h => h2 (by
            have hdb : d = b := hne_of_deg1 c d b hcH' hdH' hbH' hcd.symm (h ▸ hab.symm) hUcd (h ▸ hUab)
            rw [h, hdb]),
          fun h => h1 (by
            have hcb : c = b := hne_of_deg1 d c b hdH' hcH' hbH' hcd (h ▸ hab.symm) (hU_symm c d hUcd) (h ▸ hUab)
            rw [h, hcb]),
          fun h => h1 (by
            have hda : d = a := hne_of_deg1 c d a hcH' hdH' haH' hcd.symm (h ▸ hab) hUcd (h ▸ hU_symm a b hUab)
            rw [h, hda]),
          fun h => h2 (by
            have hca : c = a := hne_of_deg1 d c a hdH' hcH' haH' hcd (h ▸ hab) (hU_symm c d hUcd) (h ▸ hU_symm a b hUab)
            rw [h, hca])⟩
      -- By hH_no_iso, z must have a neighbor a' ∈ {a, b} AND a neighbor c' ∈ {c, d}!
      have hdeg_lift : ∀ x ∈ H', #(N_U H x) = #(N_U H' x) + (if isU x z then 1 else 0) := fun x hx => by
        have hxz : x ≠ z := (Finset.mem_erase.1 hx).1
        by_cases hUxz : isU x z
        · rw [if_pos hUxz]
          have heq : N_U H x = insert z (N_U H' x) := by
            ext y; simp only [N_U, H', Finset.mem_filter, Finset.mem_insert, Finset.mem_erase]
            constructor
            · rintro ⟨hyH, hyx, hUxy⟩
              by_cases hyz : y = z; exact Or.inl hyz; exact Or.inr ⟨⟨hyz, hyH⟩, hyx, hUxy⟩
            · rintro (rfl | ⟨⟨_, hyH⟩, hyx, hUxy⟩)
              · exact ⟨hzH, hxz.symm, hUxz⟩
              · exact ⟨hyH, hyx, hUxy⟩
          rw [heq, Finset.card_insert_of_notMem (fun h => (Finset.mem_erase.1 (Finset.mem_filter.1 h).1).1 rfl)]
        · rw [if_neg hUxz, add_zero]; congr 1
          ext y; simp only [N_U, H', Finset.mem_filter, Finset.mem_erase]
          constructor
          · rintro ⟨hyH, hyx, hUxy⟩; exact ⟨⟨fun h => hUxz (h ▸ hUxy), hyH⟩, hyx, hUxy⟩
          · rintro ⟨⟨_, hyH⟩, hyx, hUxy⟩; exact ⟨hyH, hyx, hUxy⟩
      have hz_ab : isU z a ∨ isU z b := by
        rcases hH_no_iso a (Finset.mem_of_mem_erase haH') b (Finset.mem_of_mem_erase hbH') hab hUab with h | h
        · left; have hdl := hdeg_lift a haH'; have hlt := hH'deg2 a haH'; by_contra hno
          rw [if_neg (fun h' => hU_symm a z h' hno)] at hdl; omega
        · right; have hdl := hdeg_lift b hbH'; have hlt := hH'deg2 b hbH'; by_contra hno
          rw [if_neg (fun h' => hU_symm b z h' hno)] at hdl; omega
      have hz_cd : isU z c ∨ isU z d := by
        rcases hH_no_iso c (Finset.mem_of_mem_erase hcH') d (Finset.mem_of_mem_erase hdH') hcd hUcd with h | h
        · left; have hdl := hdeg_lift c hcH'; have hlt := hH'deg2 c hcH'; by_contra hno
          rw [if_neg (fun h' => hU_symm c z h' hno)] at hdl; omega
        · right; have hdl := hdeg_lift d hdH'; have hlt := hH'deg2 d hdH'; by_contra hno
          rw [if_neg (fun h' => hU_symm d z h' hno)] at hdl; omega
      -- Let a' ∈ {a, b} and c' ∈ {c, d} be the 2 neighbors of z; deleting a' and c' from H kills ALL edges of H!
      have kill_pair : ∀ a' c', (a' = a ∨ a' = b) → (c' = c ∨ c' = d) →
          isU z a' → isU z c' →
          ∃ W' : Finset α, W' ⊆ H ∧ 4 ≤ #W' ∧ ∀ x ∈ W', ∀ y ∈ W', x ≠ y → isL x y := by
        intro a' c' ha' hc' hza' hzc'
        have ha'H' : a' ∈ H' := by rcases ha' with rfl | rfl <;> assumption
        have hc'H' : c' ∈ H' := by rcases hc' with rfl | rfl <;> assumption
        have ha'c' : a' ≠ c' := by
          rcases ha' with rfl | rfl <;> rcases hc' with rfl | rfl
          · exact hdisj_abcd.1
          · exact hdisj_abcd.2.1
          · exact hdisj_abcd.2.2.1
          · exact hdisj_abcd.2.2.2
        have ha'z : a' ≠ z := (Finset.mem_erase.1 ha'H').1
        have hc'z : c' ≠ z := (Finset.mem_erase.1 hc'H').1
        have hNz_eq : N_U H z = {a', c'} := by
          symm; apply Finset.eq_of_subset_of_card_le
          · intro w hw; simp only [Finset.mem_insert, Finset.mem_singleton] at hw
            rcases hw with rfl | rfl
            · exact Finset.mem_filter.2 ⟨Finset.mem_of_mem_erase ha'H', ha'z, hza'⟩
            · exact Finset.mem_filter.2 ⟨Finset.mem_of_mem_erase hc'H', hc'z, hzc'⟩
          · rw [Finset.card_pair ha'c', hdz]
        let W' := (H.erase a').erase c'
        refine ⟨W', (Finset.erase_subset _ _).trans (Finset.erase_subset _ _), ?_, ?_⟩
        · rw [Finset.card_erase_of_mem (Finset.mem_erase.2 ⟨ha'c'.symm, Finset.mem_of_mem_erase hc'H'⟩),
            Finset.card_erase_of_mem (Finset.mem_of_mem_erase ha'H'), hHc]
        · intro x hx y hy hxy
          by_contra hUxy
          have hxc' : x ≠ c' := (Finset.mem_erase.1 hx).1
          have hxa' : x ≠ a' := (Finset.mem_erase.1 (Finset.mem_erase.1 hx).2).1
          have hxH : x ∈ H := (Finset.mem_erase.1 (Finset.mem_erase.1 hx).2).2
          have hyc' : y ≠ c' := (Finset.mem_erase.1 hy).1
          have hya' : y ≠ a' := (Finset.mem_erase.1 (Finset.mem_erase.1 hy).2).1
          have hyH : y ∈ H := (Finset.mem_erase.1 (Finset.mem_erase.1 hy).2).2
          by_cases hxz : x = z
          · subst hxz
            have hyNz : y ∈ N_U H x := Finset.mem_filter.2 ⟨hyH, hxy.symm, hUxy⟩
            rw [hNz_eq] at hyNz; simp at hyNz; rcases hyNz with rfl | rfl; exact hya' rfl; exact hyc' rfl
          by_cases hyz : y = z
          · subst hyz
            have hxNz : x ∈ N_U H y := Finset.mem_filter.2 ⟨hxH, hxy, hU_symm x y hUxy⟩
            rw [hNz_eq] at hxNz; simp at hxNz; rcases hxNz with rfl | rfl; exact hxa' rfl; exact hxc' rfl
          have hmem : (x, y) ∈ Uedges H' := Finset.mem_filter.2
            ⟨Finset.mem_offDiag.2 ⟨Finset.mem_erase.2 ⟨hxz, hxH⟩, Finset.mem_erase.2 ⟨hyz, hyH⟩, hxy⟩, hUxy⟩
          rw [hU_H'_eq] at hmem; simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at hmem
          rcases hmem with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · rcases ha' with rfl | rfl; exact hxa' rfl; exact hya' rfl
          · rcases ha' with rfl | rfl; exact hya' rfl; exact hxa' rfl
          · rcases hc' with rfl | rfl; exact hxc' rfl; exact hyc' rfl
          · rcases hc' with rfl | rfl; exact hyc' rfl; exact hxc' rfl
      rcases hz_ab with h1 | h1 <;> rcases hz_cd with h2 | h2
      · exact kill_pair a c (Or.inl rfl) (Or.inl rfl) h1 h2
      · exact kill_pair a d (Or.inl rfl) (Or.inr rfl) h1 h2
      · exact kill_pair b c (Or.inr rfl) (Or.inl rfl) h1 h2
      · exact kill_pair b d (Or.inr rfl) (Or.inr rfl) h1 h2
    rcases hW'_ex with ⟨W', hW'H, hW'4, hW'L⟩
    refine mk_P2 p q hpA hqA hpq hUpq W' (hW'H.trans hHA)
      (fun h => (Finset.mem_erase.1 (Finset.mem_erase.1 (hW'H h)).2).1 rfl)
      (fun h => (Finset.mem_erase.1 (hW'H h)).1 rfl) hW'4 hW'L ?_
    intro x hx
    have hxH := hW'H hx
    have hxq : x ≠ q := (Finset.mem_erase.1 hxH).1
    have hxp : x ≠ p := (Finset.mem_erase.1 (Finset.mem_erase.1 hxH).2).1
    have h := iso_only_nbr hipq (hHA hxH) hxp hxq
    exact ⟨hL_symm _ _ h.1, hL_symm _ _ h.2⟩
  -- Subcase 2b-2: ZERO isolated K_2s in A!
  have hno_iso : ∀ a ∈ A, ∀ b ∈ A, a ≠ b → isU a b → #(N_U A a) = 2 ∨ #(N_U A b) = 2 := by
    intro a ha b hb hab hUab
    have hda1 : 1 ≤ #(N_U A a) := Finset.card_pos.2 ⟨b, Finset.mem_filter.2 ⟨hb, hab.symm, hUab⟩⟩
    have hdb1 : 1 ≤ #(N_U A b) := Finset.card_pos.2 ⟨a, Finset.mem_filter.2 ⟨ha, hab, hU_symm a b hUab⟩⟩
    have hda2 := hmax2 a ha; have hdb2 := hmax2 b hb
    by_contra hnot; push Not at hnot
    exact h1iso ⟨a, b, ha, hb, hab, hUab, by omega, by omega⟩
  -- Helper for Subcase 2b-2: given a degree-1 vertex p with neighbor q (deg 2) and q's other neighbor r
  -- ALSO having deg(r) = 2: Npq = A \ {p, q, r} (# = 5) has ≤ 4 ordered U-edges and at most 1 edge to {p, q, r},
  -- so it ALWAYS has an L-clique of size 4 ⇒ (P2)!
  have p2_of_deg1_path : ∀ p q r, p ∈ A → q ∈ A → r ∈ A →
      p ≠ q → q ≠ r → p ≠ r → isU p q → isU q r →
      #(N_U A p) = 1 → #(N_U A q) = 2 → #(N_U A r) = 2 → P2Prop := by
    intro p q r hpA hqA hrA hpq hqr hpr hUpq hUqr hdp hdq hdr
    let Npq := ((A.erase p).erase q).erase r
    have hNpqA : Npq ⊆ A := (Finset.erase_subset _ _).trans ((Finset.erase_subset _ _).trans (Finset.erase_subset _ _))
    have hNpqc : #Npq = 5 := by
      rw [Finset.card_erase_of_mem (Finset.mem_erase.2 ⟨hqr.symm, Finset.mem_erase.2 ⟨hpr.symm, hrA⟩⟩),
        Finset.card_erase_of_mem (Finset.mem_erase.2 ⟨hpq.symm, hqA⟩),
        Finset.card_erase_of_mem hpA, hn]
    have hNp_eq : N_U A p = {q} := by
      symm; apply Finset.eq_of_subset_of_card_le
      · intro y hy; rw [Finset.mem_singleton.1 hy]; exact Finset.mem_filter.2 ⟨hqA, hpq.symm, hUpq⟩
      · rw [Finset.card_singleton, hdp]
    have hNq_eq : N_U A q = {p, r} := by
      symm; apply Finset.eq_of_subset_of_card_le
      · intro y hy; simp only [Finset.mem_insert, Finset.mem_singleton] at hy
        rcases hy with hy | hy
        · rw [hy]; exact Finset.mem_filter.2 ⟨hpA, hpq, hU_symm p q hUpq⟩
        · rw [hy]; exact Finset.mem_filter.2 ⟨hrA, hqr.symm, hUqr⟩
      · rw [Finset.card_pair hpr, hdq]
    have hNpq_L : ∀ x ∈ Npq, isL x p ∧ isL x q := fun x hx => by
      have hxr : x ≠ r := (Finset.mem_erase.1 hx).1
      have hxq : x ≠ q := (Finset.mem_erase.1 (Finset.mem_erase.1 hx).2).1
      have hxp : x ≠ p := (Finset.mem_erase.1 (Finset.mem_erase.1 (Finset.mem_erase.1 hx).2).2).1
      have hxA : x ∈ A := hNpqA hx
      constructor
      · by_contra hUxp
        have : x ∈ N_U A p := Finset.mem_filter.2 ⟨hxA, hxp, hU_symm x p hUxp⟩
        rw [hNp_eq, Finset.mem_singleton] at this; exact hxq this
      · by_contra hUxq
        have : x ∈ N_U A q := Finset.mem_filter.2 ⟨hxA, hxq, hU_symm x q hUxq⟩
        rw [hNq_eq] at this; simp at this; rcases this with rfl | rfl; exact hxp rfl; exact hxr rfl
    -- r has a unique other neighbor s ∈ Npq (since deg(r) = 2 and q ∈ N_U A r, p ∉ N_U A r)!
    have hprL : isL p r := by
      by_contra hUpr
      have : r ∈ N_U A p := Finset.mem_filter.2 ⟨hrA, hpr.symm, hUpr⟩
      rw [hNp_eq, Finset.mem_singleton] at this; exact hqr this.symm
    obtain ⟨s, hsNr, hsq⟩ := Finset.exists_mem_ne (by omega : 1 < #(N_U A r)) q
    rcases Finset.mem_filter.1 hsNr with ⟨hsA, hsr, hUrs⟩
    have hsp : s ≠ p := fun h => (hU_symm r p (h ▸ hUrs)) hprL
    have hsNpq : s ∈ Npq := Finset.mem_erase.2 ⟨hsr, Finset.mem_erase.2 ⟨hsq, Finset.mem_erase.2 ⟨hsp, hsA⟩⟩⟩
    have hNr_eq : N_U A r = {q, s} := by
      symm; apply Finset.eq_of_subset_of_card_le
      · intro y hy; simp only [Finset.mem_insert, Finset.mem_singleton] at hy
        rcases hy with hy | hy
        · rw [hy]; exact Finset.mem_filter.2 ⟨hqA, hqr, hU_symm q r hUqr⟩
        · rw [hy]; exact hsNr
      · rw [Finset.card_pair hsq.symm, hdr]
    -- Count Uedges Npq: removing p (1), q (1 in A\p), r (1 in (A\p)\q) removes 6 ordered U-edges!
    have hNpqU_le4 : #(Uedges Npq) ≤ 4 := by
      have h1 := card_Uedges_erase A p hpA
      have h2 := card_Uedges_erase (A.erase p) q (Finset.mem_erase.2 ⟨hpq.symm, hqA⟩)
      have h3 := card_Uedges_erase ((A.erase p).erase q) r
        (Finset.mem_erase.2 ⟨hqr.symm, Finset.mem_erase.2 ⟨hpr.symm, hrA⟩⟩)
      change #(Uedges Npq) + 2 * #(N_U ((A.erase p).erase q) r) = #(Uedges ((A.erase p).erase q)) at h3
      have hq1 : 1 ≤ #(N_U (A.erase p) q) := Finset.card_pos.2
        ⟨r, Finset.mem_filter.2 ⟨Finset.mem_erase.2 ⟨hpr.symm, hrA⟩, hqr.symm, hUqr⟩⟩
      have hr1 : 1 ≤ #(N_U ((A.erase p).erase q) r) := Finset.card_pos.2
        ⟨s, Finset.mem_filter.2 ⟨Finset.mem_erase.2 ⟨hsq, Finset.mem_erase.2 ⟨hsp, hsA⟩⟩, hsr, hUrs⟩⟩
      rcases hU810 with h | h <;> omega
    have hW'_ex : ∃ W' : Finset α, W' ⊆ Npq ∧ 4 ≤ #W' ∧ ∀ x ∈ W', ∀ y ∈ W', x ≠ y → isL x y := by
      by_cases h2 : #(Uedges Npq) ≤ 2
      · obtain ⟨W', hW'N, hW'c, hW'L⟩ := clique_of_le_two Npq h2; exact ⟨W', hW'N, by omega, hW'L⟩
      by_cases hd2 : ∃ w ∈ Npq, 2 ≤ #(N_U Npq w)
      · obtain ⟨W', hW'N, hW'c, hW'L⟩ := clique_of_le_four_deg2 Npq hNpqU_le4 hd2
        exact ⟨W', hW'N, by omega, hW'L⟩
      -- Else #Uedges Npq = 4 and max deg_{Npq} ≤ 1 => 2 disjoint edges in Npq; at least one avoids s ⇒ isolated K_2 in A!
      exfalso; push Not at hd2
      have hU4 : #(Uedges Npq) = 4 := by rcases card_Uedges_even Npq with ⟨k, hk⟩; omega
      obtain ⟨⟨a, b⟩, hab_mem⟩ := Finset.card_pos.1 (by omega : 0 < #(Uedges Npq))
      rcases Finset.mem_filter.1 hab_mem with ⟨habO, hUab⟩
      rcases Finset.mem_offDiag.1 habO with ⟨haN, hbN, hab⟩
      have hba_mem : (b, a) ∈ Uedges Npq :=
        Finset.mem_filter.2 ⟨Finset.mem_offDiag.2 ⟨hbN, haN, hab.symm⟩, hU_symm a b hUab⟩
      let E' := ((Uedges Npq).erase (a, b)).erase (b, a)
      have hE'2 : #E' = 2 := by
        rw [Finset.card_erase_of_mem (Finset.mem_erase.2 ⟨fun h => hab (Prod.mk.inj h).1.symm, hba_mem⟩),
          Finset.card_erase_of_mem hab_mem, hU4]
      obtain ⟨⟨c, d⟩, hcd_mem⟩ := Finset.card_pos.1 (by omega : 0 < #E')
      have hcd_U : (c, d) ∈ Uedges Npq := Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hcd_mem)
      rcases Finset.mem_filter.1 hcd_U with ⟨hcdO, hUcd⟩
      rcases Finset.mem_offDiag.1 hcdO with ⟨hcN, hdN, hcd⟩
      -- Any x ∈ Npq with x ≠ s has N_U A x = N_U Npq x (since x has no U-edge to p, q, or r)!
      have hdeg_eq_if_nes : ∀ x ∈ Npq, x ≠ s → #(N_U A x) = #(N_U Npq x) := fun x hx hxs => by
        congr 1; ext y; simp only [N_U, Finset.mem_filter]
        constructor
        · rintro ⟨hyA, hyx, hUxy⟩
          have hyp : y ≠ p := fun h => (h ▸ hUxy) (hNpq_L x hx).1
          have hyq : y ≠ q := fun h => (h ▸ hUxy) (hNpq_L x hx).2
          have hyr : y ≠ r := fun h => by
            have : x ∈ N_U A r := Finset.mem_filter.2 ⟨hNpqA hx, (Finset.mem_erase.1 hx).1, hU_symm x r (h ▸ hUxy)⟩
            rw [hNr_eq] at this; simp at this
            rcases this with rfl | rfl
            · exact (Finset.mem_erase.1 (Finset.mem_erase.1 hx).2).1 rfl
            · exact hxs rfl
          exact ⟨Finset.mem_erase.2 ⟨hyr, Finset.mem_erase.2 ⟨hyq, Finset.mem_erase.2 ⟨hyp, hyA⟩⟩⟩, hyx, hUxy⟩
        · rintro ⟨hyN, hyx, hUxy⟩; exact ⟨hNpqA hyN, hyx, hUxy⟩
      -- Check if s ∉ {a, b}: then {a, b} is an isolated K_2!
      by_cases hsab : s ≠ a ∧ s ≠ b
      · rcases hno_iso a (hNpqA haN) b (hNpqA hbN) hab hUab with h | h
        · rw [hdeg_eq_if_nes a haN hsab.1.symm] at h; have := hd2 a haN; omega
        · rw [hdeg_eq_if_nes b hbN hsab.2.symm] at h; have := hd2 b hbN; omega
      · -- s ∈ {a, b}: since max deg_{Npq} ≤ 1, s cannot ALSO be in {c, d} (else deg_{Npq}(s) ≥ 2)!
        have hscd : s ≠ c ∧ s ≠ d := by
          have h1 : (c, d) ≠ (b, a) := (Finset.mem_erase.1 hcd_mem).1
          have h2 : (c, d) ≠ (a, b) := (Finset.mem_erase.1 (Finset.mem_erase.1 hcd_mem).2).1
          have hne_deg1 : ∀ (x y1 y2 : α), x ∈ Npq → y1 ∈ Npq → y2 ∈ Npq →
              y1 ≠ x → y2 ≠ x → isU x y1 → isU x y2 → y1 = y2 := fun x y1 y2 hx hy1 hy2 hu1 hu2 hU1 hU2 => by
            by_contra h12
            have hsub : ({y1, y2} : Finset α) ⊆ N_U Npq x := by
              intro w hw; simp only [Finset.mem_insert, Finset.mem_singleton] at hw
              rcases hw with hw | hw
              · rw [hw]; exact Finset.mem_filter.2 ⟨hy1, hu1, hU1⟩
              · rw [hw]; exact Finset.mem_filter.2 ⟨hy2, hu2, hU2⟩
            have := Finset.card_le_card hsub; rw [Finset.card_pair h12] at this; have := hd2 x hx; omega
          have hs_or : s = a ∨ s = b := by
            by_cases hsa : s = a
            · exact Or.inl hsa
            · right; by_contra hsb; exact hsab ⟨hsa, hsb⟩
          rcases hs_or with hsa | hsb
          · exact ⟨fun h => h2 (by
                have hca : c = a := h.symm.trans hsa
                have hdb : d = b := hne_deg1 c d b hcN hdN hbN hcd.symm (hca ▸ hab.symm) hUcd (hca ▸ hUab)
                rw [hca, hdb]),
              fun h => h1 (by
                have hda : d = a := h.symm.trans hsa
                have hcb : c = b := hne_deg1 d c b hdN hcN hbN hcd (hda ▸ hab.symm) (hU_symm c d hUcd) (hda ▸ hUab)
                rw [hcb, hda])⟩
          · exact ⟨fun h => h1 (by
                have hcb : c = b := h.symm.trans hsb
                have hda : d = a := hne_deg1 c d a hcN hdN haN hcd.symm (hcb ▸ hab) hUcd (hcb ▸ hU_symm a b hUab)
                rw [hcb, hda]),
              fun h => h2 (by
                have hdb : d = b := h.symm.trans hsb
                have hca : c = a := hne_deg1 d c a hdN hcN haN hcd (hdb ▸ hab) (hU_symm c d hUcd) (hdb ▸ hU_symm a b hUab)
                rw [hca, hdb])⟩
        rcases hno_iso c (hNpqA hcN) d (hNpqA hdN) hcd hUcd with h | h
        · rw [hdeg_eq_if_nes c hcN hscd.1.symm] at h; have := hd2 c hcN; omega
        · rw [hdeg_eq_if_nes d hdN hscd.2.symm] at h; have := hd2 d hdN; omega
    rcases hW'_ex with ⟨W', hW'N, hW'4, hW'L⟩
    exact mk_P2 p q hpA hqA hpq hUpq W' (hW'N.trans hNpqA)
      (fun h => (Finset.mem_erase.1 (Finset.mem_erase.1 (Finset.mem_erase.1 (hW'N h)).2).2).1 rfl)
      (fun h => (Finset.mem_erase.1 (Finset.mem_erase.1 (hW'N h)).2).1 rfl)
      hW'4 hW'L (fun x hx => hNpq_L x (hW'N hx))
  -- Now split Subcase 2b-2 on whether ANY vertex in A has U-degree 1!
  by_cases hdeg1 : ∃ p ∈ A, #(N_U A p) = 1
  · rcases hdeg1 with ⟨p, hpA, hdp⟩
    obtain ⟨q, hqNp⟩ := Finset.card_pos.1 (by omega : 0 < #(N_U A p))
    rcases Finset.mem_filter.1 hqNp with ⟨hqA, hqp, hUpq⟩
    have hdq : #(N_U A q) = 2 := (hno_iso p hpA q hqA hqp.symm hUpq).resolve_left (by omega)
    obtain ⟨r, hrNq, hrp⟩ := Finset.exists_mem_ne (by omega : 1 < #(N_U A q)) p
    rcases Finset.mem_filter.1 hrNq with ⟨hrA, hrq, hUqr⟩
    by_cases hdr2 : #(N_U A r) = 2
    · exact p2_of_deg1_path p q r hpA hqA hrA hqp.symm hrq.symm hrp.symm hUpq hUqr hdp hdq hdr2
    · -- deg(r) = 1, so {p, q, r} is an isolated P_3!
      have hdr1 : #(N_U A r) = 1 := by
        have h1 : 1 ≤ #(N_U A r) := Finset.card_pos.2 ⟨q, Finset.mem_filter.2 ⟨hqA, hrq.symm, hU_symm q r hUqr⟩⟩
        have h2 := hmax2 r hrA; omega
      let Npq := ((A.erase p).erase q).erase r
      have hNpqA : Npq ⊆ A := (Finset.erase_subset _ _).trans ((Finset.erase_subset _ _).trans (Finset.erase_subset _ _))
      have hNpqc : #Npq = 5 := by
        rw [Finset.card_erase_of_mem (Finset.mem_erase.2 ⟨hrq, Finset.mem_erase.2 ⟨hrp, hrA⟩⟩),
          Finset.card_erase_of_mem (Finset.mem_erase.2 ⟨hqp, hqA⟩), Finset.card_erase_of_mem hpA, hn]
      have hNp_eq : N_U A p = {q} := by
        symm; apply Finset.eq_of_subset_of_card_le
        · intro y hy; rw [Finset.mem_singleton.1 hy]; exact hqNp
        · rw [Finset.card_singleton, hdp]
      have hNr_eq : N_U A r = {q} := by
        symm; apply Finset.eq_of_subset_of_card_le
        · intro y hy; rw [Finset.mem_singleton.1 hy]
          exact Finset.mem_filter.2 ⟨hqA, hrq.symm, hU_symm q r hUqr⟩
        · rw [Finset.card_singleton, hdr1]
      have hNq_eq : N_U A q = {p, r} := by
        symm; apply Finset.eq_of_subset_of_card_le
        · intro y hy; simp only [Finset.mem_insert, Finset.mem_singleton] at hy
          rcases hy with hy | hy
          · rw [hy]; exact Finset.mem_filter.2 ⟨hpA, hqp.symm, hU_symm p q hUpq⟩
          · rw [hy]; exact hrNq
        · rw [Finset.card_pair hrp.symm, hdq]
      have hNpq_iso : ∀ x ∈ Npq, N_U Npq x = N_U A x := fun x hx => by
        have hxr : x ≠ r := (Finset.mem_erase.1 hx).1
        have hxq : x ≠ q := (Finset.mem_erase.1 (Finset.mem_erase.1 hx).2).1
        have hxp : x ≠ p := (Finset.mem_erase.1 (Finset.mem_erase.1 (Finset.mem_erase.1 hx).2).2).1
        have hxA : x ∈ A := hNpqA hx
        ext y; simp only [N_U, Finset.mem_filter]
        constructor
        · rintro ⟨hyN, hyx, hUxy⟩; exact ⟨hNpqA hyN, hyx, hUxy⟩
        · rintro ⟨hyA, hyx, hUxy⟩
          have hyp : y ≠ p := fun h => by
            have : x ∈ N_U A p := Finset.mem_filter.2 ⟨hxA, hxp, hU_symm x p (h ▸ hUxy)⟩
            rw [hNp_eq, Finset.mem_singleton] at this; exact hxq this
          have hyr : y ≠ r := fun h => by
            have : x ∈ N_U A r := Finset.mem_filter.2 ⟨hxA, hxr, hU_symm x r (h ▸ hUxy)⟩
            rw [hNr_eq, Finset.mem_singleton] at this; exact hxq this
          have hyq : y ≠ q := fun h => by
            have : x ∈ N_U A q := Finset.mem_filter.2 ⟨hxA, hxq, hU_symm x q (h ▸ hUxy)⟩
            rw [hNq_eq] at this; simp at this; rcases this with rfl | rfl; exact hxp rfl; exact hxr rfl
          exact ⟨Finset.mem_erase.2 ⟨hyr, Finset.mem_erase.2 ⟨hyq, Finset.mem_erase.2 ⟨hyp, hyA⟩⟩⟩, hyx, hUxy⟩
      have hNpqU_eq : #(Uedges Npq) + 4 = #(Uedges A) := by
        have h1 := card_Uedges_erase A p hpA
        have h2 := card_Uedges_erase (A.erase p) q (Finset.mem_erase.2 ⟨hqp, hqA⟩)
        have h3 := card_Uedges_erase ((A.erase p).erase q) r
          (Finset.mem_erase.2 ⟨hrq, Finset.mem_erase.2 ⟨hrp, hrA⟩⟩)
        change #(Uedges Npq) + 2 * #(N_U ((A.erase p).erase q) r) = #(Uedges ((A.erase p).erase q)) at h3
        have hq_Ap : #(N_U (A.erase p) q) = 1 := by
          have heq : N_U (A.erase p) q = {r} := by
            ext y; simp only [N_U, Finset.mem_filter, Finset.mem_erase, Finset.mem_singleton]
            constructor
            · rintro ⟨⟨hyp, hyA⟩, hyq, hUqy⟩
              have : y ∈ N_U A q := Finset.mem_filter.2 ⟨hyA, hyq, hUqy⟩
              rw [hNq_eq] at this; simp at this; exact this.resolve_left hyp
            · rintro rfl; exact ⟨⟨hrp, hrA⟩, hrq, hUqr⟩
          rw [heq, Finset.card_singleton]
        have hr_Apq : #(N_U ((A.erase p).erase q) r) = 0 := by
          rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]; intro y hy
          rcases Finset.mem_filter.1 hy with ⟨hyApq, hyr, hUry⟩
          have hyq : y ≠ q := (Finset.mem_erase.1 hyApq).1
          have hyA : y ∈ A := (Finset.mem_erase.1 (Finset.mem_erase.1 hyApq).2).2
          have : y ∈ N_U A r := Finset.mem_filter.2 ⟨hyA, hyr, hUry⟩
          rw [hNr_eq, Finset.mem_singleton] at this; exact hyq this
        omega
      -- Split on #Uedges Npq = 4 (m = 4) vs #Uedges Npq = 6 (m = 5)!
      by_cases hN4 : #(Uedges Npq) = 4
      · -- Npq has 2 edges and no isolated K_2 ⇒ ∃ w ∈ Npq with deg 2 ⇒ deleting w leaves 4!
        obtain ⟨⟨a, b⟩, hab_mem⟩ := Finset.card_pos.1 (by omega : 0 < #(Uedges Npq))
        rcases Finset.mem_filter.1 hab_mem with ⟨habO, hUab⟩
        rcases Finset.mem_offDiag.1 habO with ⟨haN, hbN, hab⟩
        have hex_d2 : ∃ w ∈ Npq, 2 ≤ #(N_U Npq w) := by
          rcases hno_iso a (hNpqA haN) b (hNpqA hbN) hab hUab with h | h
          · exact ⟨a, haN, by rw [hNpq_iso a haN, h]⟩
          · exact ⟨b, hbN, by rw [hNpq_iso b hbN, h]⟩
        obtain ⟨W', hW'N, hW'c, hW'L⟩ := clique_of_le_four_deg2 Npq (by omega) hex_d2
        refine mk_P2 p q hpA hqA hqp.symm hUpq W' (hW'N.trans hNpqA)
          (fun h => (Finset.mem_erase.1 (Finset.mem_erase.1 (Finset.mem_erase.1 (hW'N h)).2).2).1 rfl)
          (fun h => (Finset.mem_erase.1 (Finset.mem_erase.1 (hW'N h)).2).1 rfl)
          (by omega) hW'L (fun x hx => ?_)
        have hxN := hW'N hx
        have hxr : x ≠ r := (Finset.mem_erase.1 hxN).1
        have hxq : x ≠ q := (Finset.mem_erase.1 (Finset.mem_erase.1 hxN).2).1
        have hxp : x ≠ p := (Finset.mem_erase.1 (Finset.mem_erase.1 (Finset.mem_erase.1 hxN).2).2).1
        constructor
        · by_contra hUxp
          have : x ∈ N_U A p := Finset.mem_filter.2 ⟨hNpqA hxN, hxp, hU_symm x p hUxp⟩
          rw [hNp_eq, Finset.mem_singleton] at this; exact hxq this
        · by_contra hUxq
          have : x ∈ N_U A q := Finset.mem_filter.2 ⟨hNpqA hxN, hxq, hU_symm x q hUxq⟩
          rw [hNq_eq] at this; simp at this; rcases this with rfl | rfl; exact hxp rfl; exact hxr rfl
      · -- #Uedges Npq = 6 (m = 5): Npq (# = 5, 3 edges, no iso K_2) is either P_4 ⊔ K_1 or C_3 ⊔ 2 K_1!
        have hN6 : #(Uedges Npq) = 6 := by rcases hU810 with h | h <;> omega
        by_cases hNdeg1 : ∃ p' ∈ Npq, #(N_U A p') = 1
        · rcases hNdeg1 with ⟨p', hp'N, hdp'⟩
          obtain ⟨q', hq'Np'⟩ := Finset.card_pos.1 (by rw [hNpq_iso p' hp'N, hdp']; omega : 0 < #(N_U Npq p'))
          rcases Finset.mem_filter.1 hq'Np' with ⟨hq'N, hq'p', hUp'q'⟩
          have hdq' : #(N_U A q') = 2 := (hno_iso p' (hNpqA hp'N) q' (hNpqA hq'N) hq'p'.symm hUp'q').resolve_left (by omega)
          obtain ⟨r', hr'Nq', hr'p'⟩ := Finset.exists_mem_ne (by rw [hNpq_iso q' hq'N, hdq']; omega : 1 < #(N_U Npq q')) p'
          rcases Finset.mem_filter.1 hr'Nq' with ⟨hr'N, hr'q', hUq'r'⟩
          have hdr'2 : #(N_U A r') = 2 := by
            by_contra hnot
            have hdr'1 : #(N_U A r') = 1 := by
              have h1 : 1 ≤ #(N_U A r') := Finset.card_pos.2 ⟨q', Finset.mem_filter.2 ⟨hNpqA hq'N, hr'q'.symm, hU_symm q' r' hUq'r'⟩⟩
              have h2 := hmax2 r' (hNpqA hr'N); omega
            -- If deg(r') = 1, Npq \ {p', q', r'} has 2 vertices and 6 - 4 = 2 ordered U-edges ⇒ isolated K_2!
            let R2 := ((Npq.erase p').erase q').erase r'
            have hR2U : #(Uedges R2) = 2 := by
              have h1 := card_Uedges_erase Npq p' hp'N
              have h2 := card_Uedges_erase (Npq.erase p') q' (Finset.mem_erase.2 ⟨hq'p', hq'N⟩)
              have h3 := card_Uedges_erase ((Npq.erase p').erase q') r'
                (Finset.mem_erase.2 ⟨hr'q', Finset.mem_erase.2 ⟨hr'p', hr'N⟩⟩)
              change #(Uedges R2) + 2 * #(N_U ((Npq.erase p').erase q') r') = #(Uedges ((Npq.erase p').erase q')) at h3
              have hdp'N : #(N_U Npq p') = 1 := by rw [hNpq_iso p' hp'N, hdp']
              have hdq'N : #(N_U (Npq.erase p') q') = 1 := by
                have hNq' : N_U Npq q' = {p', r'} := by
                  symm; apply Finset.eq_of_subset_of_card_le
                  · intro y hy; simp only [Finset.mem_insert, Finset.mem_singleton] at hy
                    rcases hy with hy | hy
                    · rw [hy]; exact Finset.mem_filter.2 ⟨hp'N, hq'p'.symm, hU_symm p' q' hUp'q'⟩
                    · rw [hy]; exact hr'Nq'
                  · rw [Finset.card_pair hr'p'.symm, hNpq_iso q' hq'N, hdq']
                have heq : N_U (Npq.erase p') q' = {r'} := by
                  ext y; simp only [N_U, Finset.mem_filter, Finset.mem_erase, Finset.mem_singleton]
                  constructor
                  · rintro ⟨⟨hyp, hyN⟩, hyq, hUqy⟩
                    have : y ∈ N_U Npq q' := Finset.mem_filter.2 ⟨hyN, hyq, hUqy⟩
                    rw [hNq'] at this; simp at this; exact this.resolve_left hyp
                  · rintro rfl; exact ⟨⟨hr'p', hr'N⟩, hr'q', hUq'r'⟩
                rw [heq, Finset.card_singleton]
              have hdr'N : #(N_U ((Npq.erase p').erase q') r') = 0 := by
                have hNr' : N_U Npq r' = {q'} := by
                  symm; apply Finset.eq_of_subset_of_card_le
                  · intro y hy; rw [Finset.mem_singleton.1 hy]
                    exact Finset.mem_filter.2 ⟨hq'N, hr'q'.symm, hU_symm q' r' hUq'r'⟩
                  · rw [Finset.card_singleton, hNpq_iso r' hr'N, hdr'1]
                rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]; intro y hy
                rcases Finset.mem_filter.1 hy with ⟨hy1, hyr, hUry⟩
                have hyq : y ≠ q' := (Finset.mem_erase.1 hy1).1
                have hyN : y ∈ Npq := (Finset.mem_erase.1 (Finset.mem_erase.1 hy1).2).2
                have : y ∈ N_U Npq r' := Finset.mem_filter.2 ⟨hyN, hyr, hUry⟩
                rw [hNr', Finset.mem_singleton] at this; exact hyq this
              omega
            obtain ⟨⟨x, y⟩, hxy_mem⟩ := Finset.card_pos.1 (by omega : 0 < #(Uedges R2))
            rcases Finset.mem_filter.1 hxy_mem with ⟨hxyO, hUxy⟩
            rcases Finset.mem_offDiag.1 hxyO with ⟨hxR2, hyR2, hxy⟩
            have hR2c : #R2 = 2 := by
              rw [Finset.card_erase_of_mem (Finset.mem_erase.2 ⟨hr'q', Finset.mem_erase.2 ⟨hr'p', hr'N⟩⟩),
                Finset.card_erase_of_mem (Finset.mem_erase.2 ⟨hq'p', hq'N⟩), Finset.card_erase_of_mem hp'N, hNpqc]
            have hR2N : R2 ⊆ Npq := (Finset.erase_subset _ _).trans ((Finset.erase_subset _ _).trans (Finset.erase_subset _ _))
            have hR2_deg1 : ∀ z ∈ R2, #(N_U A z) ≤ 1 := fun z hz => by
              have hzN : z ∈ Npq := hR2N hz
              rw [← hNpq_iso z hzN]
              have hsub : N_U Npq z ⊆ R2.erase z := by
                intro w hw; rcases Finset.mem_filter.1 hw with ⟨hwN, hwz, hUzw⟩
                have hwp' : w ≠ p' := fun h => by
                  have : z ∈ N_U Npq p' := Finset.mem_filter.2 ⟨hzN, (Finset.mem_erase.1 (Finset.mem_erase.1 (Finset.mem_erase.1 hz).2).2).1, hU_symm z p' (h ▸ hUzw)⟩
                  have hNp' : N_U Npq p' = {q'} := by
                    symm; apply Finset.eq_of_subset_of_card_le
                    · intro u hu; rw [Finset.mem_singleton.1 hu]; exact hq'Np'
                    · rw [Finset.card_singleton, hNpq_iso p' hp'N, hdp']
                  rw [hNp', Finset.mem_singleton] at this
                  exact (Finset.mem_erase.1 (Finset.mem_erase.1 hz).2).1 this
                have hwr' : w ≠ r' := fun h => by
                  have : z ∈ N_U Npq r' := Finset.mem_filter.2 ⟨hzN, (Finset.mem_erase.1 hz).1, hU_symm z r' (h ▸ hUzw)⟩
                  have hNr' : N_U Npq r' = {q'} := by
                    symm; apply Finset.eq_of_subset_of_card_le
                    · intro u hu; rw [Finset.mem_singleton.1 hu]
                      exact Finset.mem_filter.2 ⟨hq'N, hr'q'.symm, hU_symm q' r' hUq'r'⟩
                    · rw [Finset.card_singleton, hNpq_iso r' hr'N, hdr'1]
                  rw [hNr', Finset.mem_singleton] at this
                  exact (Finset.mem_erase.1 (Finset.mem_erase.1 hz).2).1 this
                have hwq' : w ≠ q' := fun h => by
                  have : z ∈ N_U Npq q' := Finset.mem_filter.2 ⟨hzN, (Finset.mem_erase.1 (Finset.mem_erase.1 hz).2).1, hU_symm z q' (h ▸ hUzw)⟩
                  have hNq' : N_U Npq q' = {p', r'} := by
                    symm; apply Finset.eq_of_subset_of_card_le
                    · intro u hu; simp only [Finset.mem_insert, Finset.mem_singleton] at hu
                      rcases hu with hu | hu
                      · rw [hu]; exact Finset.mem_filter.2 ⟨hp'N, hq'p'.symm, hU_symm p' q' hUp'q'⟩
                      · rw [hu]; exact hr'Nq'
                    · rw [Finset.card_pair hr'p'.symm, hNpq_iso q' hq'N, hdq']
                  rw [hNq'] at this; simp at this
                  rcases this with rfl | rfl
                  · exact (Finset.mem_erase.1 (Finset.mem_erase.1 (Finset.mem_erase.1 hz).2).2).1 rfl
                  · exact (Finset.mem_erase.1 hz).1 rfl
                exact Finset.mem_erase.2 ⟨hwz, Finset.mem_erase.2 ⟨hwr', Finset.mem_erase.2 ⟨hwq', Finset.mem_erase.2 ⟨hwp', hwN⟩⟩⟩⟩
              have := Finset.card_le_card hsub; rw [Finset.card_erase_of_mem hz, hR2c] at this; exact this
            rcases hno_iso x (hNpqA (hR2N hxR2)) y (hNpqA (hR2N hyR2)) hxy hUxy with h | h
            · have := hR2_deg1 x hxR2; omega
            · have := hR2_deg1 y hyR2; omega
          exact p2_of_deg1_path p' q' r' (hNpqA hp'N) (hNpqA hq'N) (hNpqA hr'N)
            hq'p'.symm hr'q'.symm hr'p'.symm hUp'q' hUq'r' hdp' hdq' hdr'2
        · -- Every vertex in Npq has deg 0 or 2, and #Uedges Npq = 6 ⇒ triangle {p', q', r'} ⊆ Npq!
          push Not at hNdeg1
          obtain ⟨⟨p', q'⟩, hp'q'⟩ := Finset.card_pos.1 (by omega : 0 < #(Uedges Npq))
          rcases Finset.mem_filter.1 hp'q' with ⟨hp'q'O, hUp'q'⟩
          rcases Finset.mem_offDiag.1 hp'q'O with ⟨hp'N, hq'N, hp'q'ne⟩
          have hdeg02 : ∀ x ∈ Npq, #(N_U Npq x) = 0 ∨ #(N_U Npq x) = 2 := fun x hx => by
            have h2 : #(N_U Npq x) ≤ 2 := by rw [hNpq_iso x hx]; exact hmax2 x (hNpqA hx)
            have hne1 : #(N_U Npq x) ≠ 1 := by rw [hNpq_iso x hx]; exact hNdeg1 x hx
            omega
          have hdp'2 : #(N_U Npq p') = 2 := (hdeg02 p' hp'N).resolve_left (by
            have : 0 < #(N_U Npq p') := Finset.card_pos.2 ⟨q', Finset.mem_filter.2 ⟨hq'N, hp'q'ne.symm, hUp'q'⟩⟩; omega)
          have hdq'2 : #(N_U Npq q') = 2 := (hdeg02 q' hq'N).resolve_left (by
            have : 0 < #(N_U Npq q') := Finset.card_pos.2 ⟨p', Finset.mem_filter.2 ⟨hp'N, hp'q'ne, hU_symm p' q' hUp'q'⟩⟩; omega)
          obtain ⟨r', hr'Np', hr'q'⟩ := Finset.exists_mem_ne (by omega : 1 < #(N_U Npq p')) q'
          rcases Finset.mem_filter.1 hr'Np' with ⟨hr'N, hr'p', hUp'r'⟩
          have hdr'2 : #(N_U Npq r') = 2 := (hdeg02 r' hr'N).resolve_left (by
            have : 0 < #(N_U Npq r') := Finset.card_pos.2 ⟨p', Finset.mem_filter.2 ⟨hp'N, hr'p'.symm, hU_symm p' r' hUp'r'⟩⟩; omega)
          -- Since #Uedges Npq = 6 = ∑ deg_{Npq} and p', q', r' already sum to 6, ALL other vertices of Npq have deg 0!
          have hother0 : ∀ x ∈ Npq, x ≠ p' → x ≠ q' → x ≠ r' → #(N_U Npq x) = 0 := by
            intro x hx hxp' hxq' hxr'
            have hsum := sum_deg_eq Npq
            have hsub : ({p', q', r', x} : Finset α) ⊆ Npq := by
              intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
              rcases hz with rfl | rfl | rfl | rfl <;> assumption
            have hle := Finset.sum_le_sum_of_subset hsub (f := fun z => #(N_U Npq z))
            rw [Finset.sum_insert (by simp [hp'q'ne, hr'p'.symm, hxp'.symm]),
              Finset.sum_insert (by simp [hr'q'.symm, hxq'.symm]),
              Finset.sum_pair hxr'.symm, hdp'2, hdq'2, hdr'2] at hle
            omega
          -- Therefore N_U A p' = {q', r'} and N_U A q' = {p', r'}, so W' = (((A.erase p').erase q').erase r').erase q has size 4 and 0 edges!
          have hp'q'r'_closed : ∀ x ∈ A, x ≠ p' → x ≠ q' → x ≠ r' → isL x p' ∧ isL x q' := by
            intro x hxA hxp' hxq' hxr'
            have hx_not_nbr : ∀ z ∈ Npq, z = p' ∨ z = q' → ¬ isU z x := fun z hzN hz hUzx => by
              have hxN : x ∈ Npq := by
                have : x ∈ N_U A z := Finset.mem_filter.2 ⟨hxA, by rcases hz with rfl | rfl <;> [exact hxp'; exact hxq'], hUzx⟩
                rw [← hNpq_iso z hzN] at this
                exact (Finset.mem_filter.1 this).1
              have hdx0 := hother0 x hxN hxp' hxq' hxr'
              have : 0 < #(N_U Npq x) := Finset.card_pos.2 ⟨z, Finset.mem_filter.2
                ⟨hzN, by rcases hz with rfl | rfl <;> [exact hxp'.symm; exact hxq'.symm], hU_symm z x hUzx⟩⟩
              omega
            exact ⟨by by_contra h; exact hx_not_nbr p' hp'N (Or.inl rfl) (hU_symm x p' h),
              by by_contra h; exact hx_not_nbr q' hq'N (Or.inr rfl) (hU_symm x q' h)⟩
          let W' := (((A.erase p').erase q').erase r').erase q
          have hq_not_pqr : q ≠ p' ∧ q ≠ q' ∧ q ≠ r' := by
            refine ⟨fun h => (Finset.mem_erase.1 (Finset.mem_erase.1 hp'N).2).1 h.symm,
              fun h => (Finset.mem_erase.1 (Finset.mem_erase.1 hq'N).2).1 h.symm,
              fun h => (Finset.mem_erase.1 (Finset.mem_erase.1 hr'N).2).1 h.symm⟩
          have hW'c : #W' = 4 := by
            rw [Finset.card_erase_of_mem (Finset.mem_erase.2 ⟨hq_not_pqr.2.2, Finset.mem_erase.2 ⟨hq_not_pqr.2.1,
                  Finset.mem_erase.2 ⟨hq_not_pqr.1, hqA⟩⟩⟩),
                Finset.card_erase_of_mem (Finset.mem_erase.2 ⟨hr'q', Finset.mem_erase.2 ⟨hr'p', hNpqA hr'N⟩⟩),
                Finset.card_erase_of_mem (Finset.mem_erase.2 ⟨hp'q'ne.symm, hNpqA hq'N⟩),
                Finset.card_erase_of_mem (hNpqA hp'N), hn]
          refine mk_P2 p' q' (hNpqA hp'N) (hNpqA hq'N) hp'q'ne hUp'q' W'
            ((Finset.erase_subset _ _).trans ((Finset.erase_subset _ _).trans ((Finset.erase_subset _ _).trans (Finset.erase_subset _ _))))
            (fun h => (Finset.mem_erase.1 (Finset.mem_erase.1 (Finset.mem_erase.1 (Finset.mem_erase.1 h).2).2).2).1 rfl)
            (fun h => (Finset.mem_erase.1 (Finset.mem_erase.1 (Finset.mem_erase.1 h).2).2).1 rfl)
            (by omega) ?_ ?_
          · intro x hx y hy hxy
            have hxq : x ≠ q := (Finset.mem_erase.1 hx).1
            have hxr' : x ≠ r' := (Finset.mem_erase.1 (Finset.mem_erase.1 hx).2).1
            have hxq' : x ≠ q' := (Finset.mem_erase.1 (Finset.mem_erase.1 (Finset.mem_erase.1 hx).2).2).1
            have hxp' : x ≠ p' := (Finset.mem_erase.1 (Finset.mem_erase.1 (Finset.mem_erase.1 (Finset.mem_erase.1 hx).2).2).2).1
            have hxA : x ∈ A := (Finset.mem_erase.1 (Finset.mem_erase.1 (Finset.mem_erase.1 (Finset.mem_erase.1 hx).2).2).2).2
            have hyq : y ≠ q := (Finset.mem_erase.1 hy).1
            have hyA : y ∈ A := (Finset.mem_erase.1 (Finset.mem_erase.1 (Finset.mem_erase.1 (Finset.mem_erase.1 hy).2).2).2).2
            by_contra hUxy
            by_cases hxp : x = p
            · subst hxp; have : y ∈ N_U A x := Finset.mem_filter.2 ⟨hyA, hxy.symm, hUxy⟩
              rw [hNp_eq, Finset.mem_singleton] at this; exact hyq this
            by_cases hxr : x = r
            · subst hxr; have : y ∈ N_U A x := Finset.mem_filter.2 ⟨hyA, hxy.symm, hUxy⟩
              rw [hNr_eq, Finset.mem_singleton] at this; exact hyq this
            have hxN : x ∈ Npq := Finset.mem_erase.2 ⟨hxr, Finset.mem_erase.2 ⟨hxq, Finset.mem_erase.2 ⟨hxp, hxA⟩⟩⟩
            have hdx0 := hother0 x hxN hxp' hxq' hxr'
            have : 0 < #(N_U Npq x) := by
              rw [hNpq_iso x hxN]
              exact Finset.card_pos.2 ⟨y, Finset.mem_filter.2 ⟨hyA, hxy.symm, hUxy⟩⟩
            omega
          · intro x hx
            have hxr' : x ≠ r' := (Finset.mem_erase.1 (Finset.mem_erase.1 hx).2).1
            have hxq' : x ≠ q' := (Finset.mem_erase.1 (Finset.mem_erase.1 (Finset.mem_erase.1 hx).2).2).1
            have hxp' : x ≠ p' := (Finset.mem_erase.1 (Finset.mem_erase.1 (Finset.mem_erase.1 (Finset.mem_erase.1 hx).2).2).2).1
            have hxA : x ∈ A := (Finset.mem_erase.1 (Finset.mem_erase.1 (Finset.mem_erase.1 (Finset.mem_erase.1 hx).2).2).2).2
            exact hp'q'r'_closed x hxA hxp' hxq' hxr'
  · -- Subcase 2b-ii: NO vertex in A has deg 1 (every vertex has deg 0 or 2)!
    push Not at hdeg1
    have hdeg02 : ∀ x ∈ A, #(N_U A x) = 0 ∨ #(N_U A x) = 2 := fun x hx => by
      have h2 := hmax2 x hx; have h1 := hdeg1 x hx; omega
    obtain ⟨⟨p, q⟩, hpq_mem⟩ := Finset.card_pos.1 (by rcases hU810 with h | h <;> omega : 0 < #(Uedges A))
    rcases Finset.mem_filter.1 hpq_mem with ⟨hpqO, hUpq⟩
    rcases Finset.mem_offDiag.1 hpqO with ⟨hpA, hqA, hpq⟩
    have hdp2 : #(N_U A p) = 2 := (hdeg02 p hpA).resolve_left (by
      have : 0 < #(N_U A p) := Finset.card_pos.2 ⟨q, Finset.mem_filter.2 ⟨hqA, hpq.symm, hUpq⟩⟩; omega)
    have hdq2 : #(N_U A q) = 2 := (hdeg02 q hqA).resolve_left (by
      have : 0 < #(N_U A q) := Finset.card_pos.2 ⟨p, Finset.mem_filter.2 ⟨hpA, hpq, hU_symm p q hUpq⟩⟩; omega)
    obtain ⟨a, haNp, haq⟩ := Finset.exists_mem_ne (by omega : 1 < #(N_U A p)) q
    rcases Finset.mem_filter.1 haNp with ⟨haA, hap, hUpa⟩
    obtain ⟨b, hbNq, hbp⟩ := Finset.exists_mem_ne (by omega : 1 < #(N_U A q)) p
    rcases Finset.mem_filter.1 hbNq with ⟨hbA, hbq, hUqb⟩
    have hda2 : #(N_U A a) = 2 := (hdeg02 a haA).resolve_left (by
      have : 0 < #(N_U A a) := Finset.card_pos.2 ⟨p, Finset.mem_filter.2 ⟨hpA, hap.symm, hU_symm p a hUpa⟩⟩; omega)
    have hdb2 : #(N_U A b) = 2 := (hdeg02 b hbA).resolve_left (by
      have : 0 < #(N_U A b) := Finset.card_pos.2 ⟨q, Finset.mem_filter.2 ⟨hqA, hbq.symm, hU_symm q b hUqb⟩⟩; omega)
    by_cases hab : a = b
    · -- Triangle {p, q, a} (deg 2 each) leaves ∑_{x ∉ {p,q,a}} deg(x) ∈ {2, 4}: impossible since every nonzero deg is 2 and a cycle has ≥ 3 vertices!
      exfalso; subst hab
      have hNp_eq : N_U A p = {q, a} := by
        symm; apply Finset.eq_of_subset_of_card_le
        · intro y hy; simp only [Finset.mem_insert, Finset.mem_singleton] at hy
          rcases hy with rfl | rfl
          · exact Finset.mem_filter.2 ⟨hqA, hpq.symm, hUpq⟩
          · exact haNp
        · rw [Finset.card_pair haq.symm, hdp2]
      have hNq_eq : N_U A q = {p, a} := by
        symm; apply Finset.eq_of_subset_of_card_le
        · intro y hy; simp only [Finset.mem_insert, Finset.mem_singleton] at hy
          rcases hy with hy | hy
          · rw [hy]; exact Finset.mem_filter.2 ⟨hpA, hpq, hU_symm p q hUpq⟩
          · rw [hy]; exact hbNq
        · rw [Finset.card_pair hap.symm, hdq2]
      have hNa_eq : N_U A a = {p, q} := by
        symm; apply Finset.eq_of_subset_of_card_le
        · intro y hy; simp only [Finset.mem_insert, Finset.mem_singleton] at hy
          rcases hy with hy | hy
          · rw [hy]; exact Finset.mem_filter.2 ⟨hpA, hap.symm, hU_symm p a hUpa⟩
          · rw [hy]; exact Finset.mem_filter.2 ⟨hqA, haq.symm, hU_symm q a hUqb⟩
        · rw [Finset.card_pair hpq, hda2]
      let R5 := ((A.erase p).erase q).erase a
      have hR5A : R5 ⊆ A := (Finset.erase_subset _ _).trans ((Finset.erase_subset _ _).trans (Finset.erase_subset _ _))
      have hsumA := sum_deg_eq A
      have hsplit : ∑ x ∈ A, #(N_U A x) = #(N_U A p) + #(N_U A q) + #(N_U A a) + ∑ x ∈ R5, #(N_U A x) := by
        rw [← Finset.add_sum_erase A (fun z => #(N_U A z)) hpA,
          ← Finset.add_sum_erase (A.erase p) (fun z => #(N_U A z)) (Finset.mem_erase.2 ⟨hpq.symm, hqA⟩),
          ← Finset.add_sum_erase ((A.erase p).erase q) (fun z => #(N_U A z)) (Finset.mem_erase.2 ⟨haq, Finset.mem_erase.2 ⟨hap, haA⟩⟩)]
        ring
      have hsumR5_pos : 0 < ∑ x ∈ R5, #(N_U A x) := by rcases hU810 with h | h <;> omega
      have hsumR5_le4 : ∑ x ∈ R5, #(N_U A x) ≤ 4 := by rcases hU810 with h | h <;> omega
      obtain ⟨x, hxR5, hdx_pos⟩ := Finset.exists_ne_zero_of_sum_ne_zero (by omega : ∑ x ∈ R5, #(N_U A x) ≠ 0)
      have hdx2 : #(N_U A x) = 2 := (hdeg02 x (hR5A hxR5)).resolve_left hdx_pos
      have hNx_sub : N_U A x ⊆ R5 := fun y hy => by
        rcases Finset.mem_filter.1 hy with ⟨hyA, hyx, hUxy⟩
        have hyp : y ≠ p := fun h => by
          have : x ∈ N_U A p := Finset.mem_filter.2 ⟨hR5A hxR5, (Finset.mem_erase.1 (Finset.mem_erase.1 (Finset.mem_erase.1 hxR5).2).2).1, hU_symm x p (h ▸ hUxy)⟩
          rw [hNp_eq] at this; simp at this
          rcases this with rfl | rfl
          · exact (Finset.mem_erase.1 (Finset.mem_erase.1 hxR5).2).1 rfl
          · exact (Finset.mem_erase.1 hxR5).1 rfl
        have hyq : y ≠ q := fun h => by
          have : x ∈ N_U A q := Finset.mem_filter.2 ⟨hR5A hxR5, (Finset.mem_erase.1 (Finset.mem_erase.1 hxR5).2).1, hU_symm x q (h ▸ hUxy)⟩
          rw [hNq_eq] at this; simp at this
          rcases this with rfl | rfl
          · exact (Finset.mem_erase.1 (Finset.mem_erase.1 (Finset.mem_erase.1 hxR5).2).2).1 rfl
          · exact (Finset.mem_erase.1 hxR5).1 rfl
        have hya : y ≠ a := fun h => by
          have : x ∈ N_U A a := Finset.mem_filter.2 ⟨hR5A hxR5, (Finset.mem_erase.1 hxR5).1, hU_symm x a (h ▸ hUxy)⟩
          rw [hNa_eq] at this; simp at this
          rcases this with rfl | rfl
          · exact (Finset.mem_erase.1 (Finset.mem_erase.1 (Finset.mem_erase.1 hxR5).2).2).1 rfl
          · exact (Finset.mem_erase.1 (Finset.mem_erase.1 hxR5).2).1 rfl
        exact Finset.mem_erase.2 ⟨hya, Finset.mem_erase.2 ⟨hyq, Finset.mem_erase.2 ⟨hyp, hyA⟩⟩⟩
      obtain ⟨y1, hy1, y2, hy2, hy12⟩ := Finset.one_lt_card.1 (by omega : 1 < #(N_U A x))
      have hy1R5 := hNx_sub hy1; have hy2R5 := hNx_sub hy2
      have hy1x : y1 ≠ x := (Finset.mem_filter.1 hy1).2.1
      have hy2x : y2 ≠ x := (Finset.mem_filter.1 hy2).2.1
      have hdy1 : #(N_U A y1) = 2 := (hdeg02 y1 (hR5A hy1R5)).resolve_left (by
        have : 0 < #(N_U A y1) := Finset.card_pos.2 ⟨x, Finset.mem_filter.2 ⟨hR5A hxR5, hy1x.symm, hU_symm x y1 (Finset.mem_filter.1 hy1).2.2⟩⟩; omega)
      have hdy2 : #(N_U A y2) = 2 := (hdeg02 y2 (hR5A hy2R5)).resolve_left (by
        have : 0 < #(N_U A y2) := Finset.card_pos.2 ⟨x, Finset.mem_filter.2 ⟨hR5A hxR5, hy2x.symm, hU_symm x y2 (Finset.mem_filter.1 hy2).2.2⟩⟩; omega)
      have hsub3 : ({x, y1, y2} : Finset α) ⊆ R5 := by
        intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
        rcases hz with rfl | rfl | rfl <;> assumption
      have hle := Finset.sum_le_sum_of_subset hsub3 (f := fun z => #(N_U A z))
      rw [Finset.sum_insert (by simp [hy1x.symm, hy2x.symm]), Finset.sum_pair hy12, hdx2, hdy1, hdy2] at hle
      omega
    · -- a ≠ b: Npq = A \ {p, q, a, b} (# = 4) has ZERO U-edges!
      have hNp_eq : N_U A p = {q, a} := by
        symm; apply Finset.eq_of_subset_of_card_le
        · intro y hy; simp only [Finset.mem_insert, Finset.mem_singleton] at hy
          rcases hy with rfl | rfl
          · exact Finset.mem_filter.2 ⟨hqA, hpq.symm, hUpq⟩
          · exact haNp
        · rw [Finset.card_pair haq.symm, hdp2]
      have hNq_eq : N_U A q = {p, b} := by
        symm; apply Finset.eq_of_subset_of_card_le
        · intro y hy; simp only [Finset.mem_insert, Finset.mem_singleton] at hy
          rcases hy with hy | hy
          · rw [hy]; exact Finset.mem_filter.2 ⟨hpA, hpq, hU_symm p q hUpq⟩
          · rw [hy]; exact hbNq
        · rw [Finset.card_pair hbp.symm, hdq2]
      let W' := (((A.erase p).erase q).erase a).erase b
      have hW'A : W' ⊆ A := (Finset.erase_subset _ _).trans ((Finset.erase_subset _ _).trans
        ((Finset.erase_subset _ _).trans (Finset.erase_subset _ _)))
      have hW'c : #W' = 4 := by
        rw [Finset.card_erase_of_mem (Finset.mem_erase.2 ⟨Ne.symm hab, Finset.mem_erase.2 ⟨hbq, Finset.mem_erase.2 ⟨hbp, hbA⟩⟩⟩),
          Finset.card_erase_of_mem (Finset.mem_erase.2 ⟨haq, Finset.mem_erase.2 ⟨hap, haA⟩⟩),
          Finset.card_erase_of_mem (Finset.mem_erase.2 ⟨hpq.symm, hqA⟩),
          Finset.card_erase_of_mem hpA, hn]
      have hW'Lpq : ∀ x ∈ W', isL x p ∧ isL x q := fun x hx => by
        have hxb : x ≠ b := (Finset.mem_erase.1 hx).1
        have hxa : x ≠ a := (Finset.mem_erase.1 (Finset.mem_erase.1 hx).2).1
        have hxq : x ≠ q := (Finset.mem_erase.1 (Finset.mem_erase.1 (Finset.mem_erase.1 hx).2).2).1
        have hxp : x ≠ p := (Finset.mem_erase.1 (Finset.mem_erase.1 (Finset.mem_erase.1 (Finset.mem_erase.1 hx).2).2).2).1
        constructor
        · by_contra hUxp
          have : x ∈ N_U A p := Finset.mem_filter.2 ⟨hW'A hx, hxp, hU_symm x p hUxp⟩
          rw [hNp_eq] at this; simp at this; rcases this with rfl | rfl; exact hxq rfl; exact hxa rfl
        · by_contra hUxq
          have : x ∈ N_U A q := Finset.mem_filter.2 ⟨hW'A hx, hxq, hU_symm x q hUxq⟩
          rw [hNq_eq] at this; simp at this; rcases this with rfl | rfl; exact hxp rfl; exact hxb rfl
      -- Prove Uedges W' = ∅!
      have hW'0 : #(Uedges W') = 0 := by
        -- Sum of degrees on {p, q, a, b} is 8, so ∑_{x ∈ W'} deg(x) = #Uedges A - 8 ∈ {0, 2}!
        -- Any edge (x, y) inside W' gives deg(x) = 2 and deg(y) = 2 ⇒ ∑_{z ∈ W'} deg(z) ≥ 4, impossible!
        have hsumA := sum_deg_eq A
        have hsplit : ∑ x ∈ A, #(N_U A x) =
            #(N_U A p) + #(N_U A q) + #(N_U A a) + #(N_U A b) + ∑ x ∈ W', #(N_U A x) := by
          rw [← Finset.add_sum_erase A (fun z => #(N_U A z)) hpA,
            ← Finset.add_sum_erase (A.erase p) (fun z => #(N_U A z)) (Finset.mem_erase.2 ⟨hpq.symm, hqA⟩),
            ← Finset.add_sum_erase ((A.erase p).erase q) (fun z => #(N_U A z)) (Finset.mem_erase.2 ⟨haq, Finset.mem_erase.2 ⟨hap, haA⟩⟩),
            ← Finset.add_sum_erase (((A.erase p).erase q).erase a) (fun z => #(N_U A z))
              (Finset.mem_erase.2 ⟨Ne.symm hab, Finset.mem_erase.2 ⟨hbq, Finset.mem_erase.2 ⟨hbp, hbA⟩⟩⟩)]
          ring
        have hsumW'_le2 : ∑ x ∈ W', #(N_U A x) ≤ 2 := by rcases hU810 with h | h <;> omega
        by_contra hpos
        obtain ⟨⟨x, y⟩, hxy_mem⟩ := Finset.card_pos.1 (by omega : 0 < #(Uedges W'))
        rcases Finset.mem_filter.1 hxy_mem with ⟨hxyO, hUxy⟩
        rcases Finset.mem_offDiag.1 hxyO with ⟨hxW', hyW', hxy⟩
        have hdx2 : #(N_U A x) = 2 := (hdeg02 x (hW'A hxW')).resolve_left (by
          have : 0 < #(N_U A x) := Finset.card_pos.2 ⟨y, Finset.mem_filter.2 ⟨hW'A hyW', hxy.symm, hUxy⟩⟩; omega)
        have hdy2 : #(N_U A y) = 2 := (hdeg02 y (hW'A hyW')).resolve_left (by
          have : 0 < #(N_U A y) := Finset.card_pos.2 ⟨x, Finset.mem_filter.2 ⟨hW'A hxW', hxy, hU_symm x y hUxy⟩⟩; omega)
        have hsub2 : ({x, y} : Finset α) ⊆ W' := by
          intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
          rcases hz with rfl | rfl <;> assumption
        have hle := Finset.sum_le_sum_of_subset hsub2 (f := fun z => #(N_U A z))
        rw [Finset.sum_pair hxy, hdx2, hdy2] at hle
        omega
      exact mk_P2 p q hpA hqA hpq hUpq W' hW'A
        (fun h => (Finset.mem_erase.1 (Finset.mem_erase.1 (Finset.mem_erase.1 (Finset.mem_erase.1 h).2).2).2).1 rfl)
        (fun h => (Finset.mem_erase.1 (Finset.mem_erase.1 (Finset.mem_erase.1 h).2).2).1 rfl)
        (by omega) (isL_of_Uedges_zero W' hW'0) hW'Lpq

/-- Closing `n = 8` unconditionally for all odd moduli `N`. -/
private lemma bound_n8 {N : ℕ} (hodd : N % 2 = 1) {A : Finset (ZMod N)}
    (hv : IsValidMod A) (hn : #A = 8) : 2 ^ 8 ≤ N + 1 := by
  classical
  rcases u_gap_theorem hodd hv (by omega) with hU0 | hU8
  · have := bound_U_eq_zero hodd hv (by omega) hU0
    rwa [hn] at this
  · set Uo := #(A.offDiag.filter fun p => ¬ ∃ u ∈ A, ∃ v ∈ A, 2 * (p.1 - p.2) = u - v)
    by_cases h12 : 12 ≤ Uo
    · exact bound_n8_of_sum4 hodd hv hn (by omega)
    · have hU810 : Uo = 8 ∨ Uo = 10 := by
        rcases U_ord_even hodd A with ⟨U, hUe⟩
        change Uo = U + U at hUe
        rw [hn] at hU8
        omega
      let isL : ZMod N → ZMod N → Prop := fun x y => ∃ u ∈ A, ∃ v ∈ A, 2 * (x - y) = u - v
      rcases graph8_P1_P2_P3 A isL (fun _ _ h => isLEdge_symm h) hn hU810 with
        ⟨v, hvA, hW0L⟩ |
        ⟨p, hpA, q, hqA, hpq, hpqU, W', hW'A, hpW, hqW, hW'4, hW'L, hW'pq⟩ |
        ⟨u, hu, v, hvA, p1, hp1, q1, hq1, p2, hp2, q2, hq2,
         huv, hup1, huq1, hup2, huq2, hvp1, hvq1, hvp2, hvq2,
         hp1q1, hp1p2, hp1q2, hq1p2, hq1q2, hp2q2, hU1, hU2, hL_other⟩
      · exact bound_n8_star hodd hv hn (by rw [hn] at hU8; exact hU8) hvA hW0L
      · exact absurd (bound_n8_P2 hodd hv hn hW'A hW'4 hpA hqA hpq hpW hqW hpqU hW'L hW'pq) id
      · exact absurd (bound_n8_P3 hodd hv hu hvA hp1 hq1 hp2 hq2
          huv hup1 huq1 hup2 huq2 hvp1 hvq1 hvp2 hvq2
          hp1q1 hp1p2 hp1q2 hq1p2 hq1q2 hp2q2 hU1 hU2 hL_other) id


/-! ### Descent lemmas copied from the merged reductions R1 and R1.H2.R1 -/

/-- Validity passes to subsets: a multiplicity vector on `B` is extended by ones on `A \ B`. -/
private lemma isValidMod_subset {N : ℕ} {A B : Finset (ZMod N)} (hBA : B ⊆ A) (hA : IsValidMod A) :
    IsValidMod B := by
  classical
  intro m hsize hsum b hb
  have h1 : ∑ a ∈ A, (if a ∈ B then m a else 1) = #A := by
    rw [← Finset.sum_sdiff hBA]
    have e1 : ∑ a ∈ A \ B, (if a ∈ B then m a else 1) = #(A \ B) := by
      rw [Finset.card_eq_sum_ones]
      refine Finset.sum_congr rfl fun a ha => ?_
      rw [if_neg (Finset.mem_sdiff.1 ha).2]
    have e2 : ∑ a ∈ B, (if a ∈ B then m a else 1) = #B := by
      rw [← hsize]
      refine Finset.sum_congr rfl fun a ha => ?_
      rw [if_pos ha]
    rw [e1, e2, Finset.card_sdiff_add_card_eq_card hBA]
  have h2 : ∑ a ∈ A, (((if a ∈ B then m a else 1 : ℕ) : ZMod N)) * a = ∑ a ∈ A, a := by
    rw [← Finset.sum_sdiff hBA, ← Finset.sum_sdiff hBA (f := fun a => a)]
    have e1 : ∑ a ∈ A \ B, (((if a ∈ B then m a else 1 : ℕ) : ZMod N)) * a = ∑ a ∈ A \ B, a := by
      refine Finset.sum_congr rfl fun a ha => ?_
      rw [if_neg (Finset.mem_sdiff.1 ha).2, Nat.cast_one, one_mul]
    have e2 : ∑ a ∈ B, (((if a ∈ B then m a else 1 : ℕ) : ZMod N)) * a = ∑ a ∈ B, a := by
      rw [← hsum]
      refine Finset.sum_congr rfl fun a ha => ?_
      rw [if_pos ha]
    rw [e1, e2]
  have key := hA (fun a => if a ∈ B then m a else 1) h1 h2 b (hBA hb)
  simpa [hb] using key

/-- A valid set all of whose elements have the same parity modulo `2 * M` gives a valid set of the
same size modulo `M`: translate by the parity and divide by two. -/
private lemma halve_explicit {M : ℕ} (hM : 0 < M) (C : Finset (ZMod (2 * M))) (p : ℕ)
    (hp : ∀ a ∈ C, a.val % 2 = p) (hC : IsValidMod C) :
    #(C.image fun a => ((a.val / 2 : ℕ) : ZMod M)) = #C ∧
      IsValidMod (C.image fun a => ((a.val / 2 : ℕ) : ZMod M)) := by
  classical
  have : NeZero (2 * M) := ⟨by omega⟩
  have : NeZero M := ⟨by omega⟩
  have hinj : Set.InjOn (fun a : ZMod (2 * M) => ((a.val / 2 : ℕ) : ZMod M)) (C : Set (ZMod (2 * M))) := by
    intro a ha b hb hab
    have ha : a ∈ C := ha
    have hb : b ∈ C := hb
    have hab : ((a.val / 2 : ℕ) : ZMod M) = ((b.val / 2 : ℕ) : ZMod M) := hab
    have ha2 : a.val / 2 < M := by have := ZMod.val_lt a; omega
    have hb2 : b.val / 2 < M := by have := ZMod.val_lt b; omega
    have hq : a.val / 2 = b.val / 2 := by
      have h := (ZMod.natCast_eq_natCast_iff' _ _ _).1 hab
      rwa [Nat.mod_eq_of_lt ha2, Nat.mod_eq_of_lt hb2] at h
    apply ZMod.val_injective
    have h1 := hp a ha
    have h2 := hp b hb
    omega
  refine ⟨Finset.card_image_of_injOn hinj, ?_⟩
  intro m' hsize hsum c' hc'
  obtain ⟨a₀, ha₀, rfl⟩ := Finset.mem_image.1 hc'
  rw [Finset.sum_image hinj, Finset.card_image_of_injOn hinj] at hsize
  rw [Finset.sum_image hinj, Finset.sum_image hinj] at hsum
  -- the hypothesis on sums, as a congruence between natural numbers modulo `M`
  have hS : (∑ a ∈ C, m' ((a.val / 2 : ℕ) : ZMod M) * (a.val / 2)) ≡ (∑ a ∈ C, a.val / 2) [MOD M] := by
    rw [← ZMod.natCast_eq_natCast_iff]
    push_cast
    exact hsum
  -- every element of `C` is `2 * (a.val / 2) + p`
  have hval : ∀ a ∈ C, a = ((2 * (a.val / 2) + p : ℕ) : ZMod (2 * M)) := by
    intro a ha
    have h1 := hp a ha
    have h2 : 2 * (a.val / 2) + p = a.val := by omega
    rw [h2, ZMod.natCast_zmod_val]
  have key := hC (fun a => m' ((a.val / 2 : ℕ) : ZMod M)) hsize ?_ a₀ ha₀
  · exact key
  · have hL : ∑ a ∈ C, ((m' ((a.val / 2 : ℕ) : ZMod M) : ℕ) : ZMod (2 * M)) * a
        = ((∑ a ∈ C, m' ((a.val / 2 : ℕ) : ZMod M) * (2 * (a.val / 2) + p) : ℕ) : ZMod (2 * M)) := by
      rw [Nat.cast_sum]
      refine Finset.sum_congr rfl fun a ha => ?_
      rw [Nat.cast_mul]
      congr 1
      exact hval a ha
    have hR : ∑ a ∈ C, a = ((∑ a ∈ C, (2 * (a.val / 2) + p) : ℕ) : ZMod (2 * M)) := by
      rw [Nat.cast_sum]
      exact Finset.sum_congr rfl fun a ha => hval a ha
    rw [hL, hR, ZMod.natCast_eq_natCast_iff]
    have e1 : ∑ a ∈ C, m' ((a.val / 2 : ℕ) : ZMod M) * (2 * (a.val / 2) + p)
        = 2 * (∑ a ∈ C, m' ((a.val / 2 : ℕ) : ZMod M) * (a.val / 2)) + p * #C := by
      rw [← hsize, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun a _ => ?_
      ring
    have e2 : ∑ a ∈ C, (2 * (a.val / 2) + p) = 2 * (∑ a ∈ C, a.val / 2) + p * #C := by
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, smul_eq_mul, mul_comm p]
    rw [e1, e2]
    exact (Nat.ModEq.mul_left' 2 hS).add_right _

-- Anchored subset-sum injection from @kyka776, project note 56429.
private lemma anchored_subset_sums {N : ℕ} {A : Finset (ZMod N)} {z : ZMod N}
    (hz : z ∈ A) (hA : IsValidMod A) :
    Set.InjOn (fun B : Finset (ZMod N) => ∑ a ∈ B, (a - z))
      (↑(A.erase z).powerset : Set (Finset (ZMod N))) := by
  classical
  intro B hB C hC heq
  wlog hcard : #B ≤ #C generalizing B C
  · exact (this hC hB heq.symm (by omega)).symm
  have hB : B ⊆ A.erase z := mem_powerset.mp hB
  have hC : C ⊆ A.erase z := mem_powerset.mp hC
  change ∑ a ∈ B, (a - z) = ∑ a ∈ C, (a - z) at heq
  let q (T : Finset (ZMod N)) (a : ZMod N) : ℕ := if a ∈ T then 1 else 0
  let e (a : ZMod N) : ℕ := if a = z then #C - #B else 0
  let m (a : ZMod N) : ℕ := (1 - q C a) + q B a + e a
  have hp (a) : m a + q C a = 1 + q B a + e a := by
    by_cases ha : a ∈ C <;> simp [m, q, ha, add_left_comm, add_comm]
  have hq (T : Finset (ZMod N)) (hTA : T ⊆ A) : ∑ a ∈ A, q T a = #T := by
    calc
      _ = ∑ a ∈ T, q T a := (sum_subset hTA (fun a _ h => by simp [q, h])).symm
      _ = #T := by simp [q]
  have he : ∑ a ∈ A, e a = #C - #B := by
    rw [sum_eq_single_of_mem z hz (fun a _ h => by simp [e, h])]
    simp [e]
  have hn : ∑ a ∈ A, m a = #A := by
    have h := sum_congr (s₁ := A) rfl (fun a _ => hp a)
    simp only [sum_add_distrib, sum_const, smul_eq_mul, mul_one] at h
    rw [hq C (hC.trans (erase_subset _ _)), hq B (hB.trans (erase_subset _ _)), he] at h
    omega
  have hweight (T : Finset (ZMod N)) (hTA : T ⊆ A) :
      ∑ a ∈ A, (q T a : ZMod N) * (a - z) = ∑ a ∈ T, (a - z) := by
    calc
      _ = ∑ a ∈ T, (q T a : ZMod N) * (a - z) :=
        (sum_subset hTA (fun a _ h => by simp [q, h])).symm
      _ = _ := sum_congr rfl (fun a h => by simp [q, h])
  have hew : ∑ a ∈ A, (e a : ZMod N) * (a - z) = 0 := by
    apply sum_eq_zero
    intro a _
    by_cases h : a = z <;> simp [e, h]
  have hshift : ∑ a ∈ A, (m a : ZMod N) * (a - z) = ∑ a ∈ A, (a - z) := by
    have h := sum_congr (s₁ := A) rfl
      (fun a _ => congrArg (fun k : ℕ => (k : ZMod N) * (a - z)) (hp a))
    push_cast at h
    simp only [add_mul, sum_add_distrib, one_mul] at h
    rw [hweight C (hC.trans (erase_subset _ _)), hweight B (hB.trans (erase_subset _ _)),
      hew, add_zero, heq] at h
    exact add_right_cancel h
  have hw : ∑ a ∈ A, (m a : ZMod N) * a = ∑ a ∈ A, a := by
    simp only [mul_sub, sum_sub_distrib, ← sum_mul, ← Nat.cast_sum, hn, sum_const,
      nsmul_eq_mul] at hshift
    exact sub_left_inj.mp hshift
  have hall := hA m hn hw
  ext a
  by_cases hb : a ∈ B <;> by_cases hc : a ∈ C
  · simp [hb, hc]
  · have hA' := mem_of_mem_erase (hB hb)
    have hne := ne_of_mem_erase (hB hb)
    have hh := hall a hA'
    simp [m, q, e, hb, hc, hne] at hh
  · have hA' := mem_of_mem_erase (hC hc)
    have hne := ne_of_mem_erase (hC hc)
    have hh := hall a hA'
    simp [m, q, e, hb, hc, hne] at hh
  · simp [hb, hc]



private theorem halves (M : ℕ) (hM : 0<M) (x : ZMod (2*M)) :
    2*x=0 ↔ x=0 ∨ x=(M : ZMod (2*M)) := by
  letI : NeZero (2*M) := ⟨by omega⟩
  have hh : (M : ZMod (2*M)).val = M := ZMod.val_cast_of_lt (by omega)
  rw [show 2*x=0 ↔ -x=x by rw [neg_eq_iff_add_eq_zero,two_mul x],ZMod.neg_eq_self_iff]
  constructor
  · rintro (e|e)
    · exact Or.inl e
    · right; apply ZMod.val_injective (n := 2*M); omega
  · rintro (rfl|rfl)
    · exact Or.inl rfl
    · exact Or.inr (by omega)


private def halfMap (M : ℕ) : ZMod (2*M) →+* ZMod M := ZMod.castHom (dvd_mul_left M 2) _
private theorem project_kernel (M : ℕ) (hM : 0 < M) (x : ZMod (2*M)) :
    ZMod.castHom (show M ∣ 2*M by exact dvd_mul_left _ _) (ZMod M) x = 0 →
      x=0 ∨ x=(M : ZMod (2*M)) := by
  letI : NeZero (2*M) := ⟨by omega⟩
  intro eqn
  have hval : (x.val : ZMod M) = 0 := by
    have e := congrArg (ZMod.castHom (show M ∣ 2*M by exact dvd_mul_left _ _) (ZMod M))
      (ZMod.natCast_zmod_val x)
    rw [map_natCast] at e
    exact e.trans eqn
  obtain ⟨j,hj⟩ := (ZMod.natCast_eq_zero_iff _ _).mp hval
  have bound := ZMod.val_lt x
  have small : j < 2 := by by_contra! h; nlinarith
  rcases (show j=0 ∨ j=1 by omega) with rfl|rfl
  · left; exact (ZMod.val_eq_zero x).mp (by simpa using hj)
  · right; apply ZMod.val_injective (n := 2*M)
    rw [ZMod.val_cast_of_lt (by omega)]; simpa using hj

private theorem merge_pair (M : ℕ) (hM : 0<M) (A : Finset (ZMod (2*M)))
    (zA : 0∈A) (tA : (M : ZMod (2*M)) ∈ A) (valid : IsValidMod A) :
    ∃ B : Finset (ZMod M), #B=#A-1 ∧ B=(A.erase (M : ZMod (2*M))).image (halfMap M) ∧
      Set.InjOn (halfMap M) (A.erase (M : ZMod (2*M)) : Finset (ZMod (2*M))) ∧ IsValidMod B := by
  classical
  letI : NeZero (2*M) := ⟨by omega⟩
  let t : ZMod (2*M) := M
  let f := halfMap M
  let E := A.erase t
  have tne : t ≠ 0 := by
    have val : t.val=M := ZMod.val_cast_of_lt (by omega)
    intro he; rw [he,ZMod.val_zero] at val; omega
  have htA : t∈A := tA
  have size : #E=#A-1 := Finset.card_erase_of_mem tA
  have inj : Set.InjOn f (E : Set (ZMod (2*M))) := by
    intro x hx y hy e
    by_contra ne
    have xy := ((project_kernel M hM (x-y)) (by change f (x-y)=0; rw [map_sub,e,sub_self])).resolve_left (sub_ne_zero.mpr ne)
    have hx0 : x≠0 := by
      rintro rfl
      have hyf : f y=0 := by rw [← e,map_zero]
      exact (project_kernel M hM y hyf).elim (fun he => ne he.symm) (Finset.ne_of_mem_erase hy)
    have hy0 : y≠0 := by
      rintro rfl
      have hxf : f x=0 := by rw [e,map_zero]
      exact (project_kernel M hM x hxf).elim ne (Finset.ne_of_mem_erase hx)
    let D := A.erase 0
    have it : t∈D := Finset.mem_erase.mpr ⟨tne,tA⟩
    have ix : x∈D := Finset.mem_erase.mpr ⟨hx0,Finset.mem_of_mem_erase hx⟩
    have iy : y∈D := Finset.mem_erase.mpr ⟨hy0,Finset.mem_of_mem_erase hy⟩
    have hty : t≠y := Ne.symm (Finset.ne_of_mem_erase hy)
    have sp : ({t,y} : Finset _) ⊆ D := by
      intro u hu; simp only [Finset.mem_insert,Finset.mem_singleton] at hu
      rcases hu with rfl|rfl <;> assumption
    have collision := anchored_subset_sums zA valid (Finset.mem_powerset.mpr sp)
      (Finset.mem_powerset.mpr (Finset.singleton_subset_iff.mpr ix))
      (by simpa [hty] using (show t+y=x by linear_combination -xy))
    have := congrArg Finset.card collision
    simp [hty] at this
  refine ⟨E.image f,(Finset.card_image_of_injOn inj).trans size,rfl,inj,?_⟩
  intro m cnt sum u hu
  obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hu
  rw [Finset.sum_image inj,Finset.card_image_of_injOn inj] at cnt
  rw [Finset.sum_image inj,Finset.sum_image inj] at sum
  let w (a : ZMod (2*M)) := if a=t then 0 else m (f a)
  have wt : w t=0 := by simp [w]
  have wE (a : ZMod (2*M)) (ha : a∈E) : w a=m (f a) := if_neg (Finset.ne_of_mem_erase ha)
  have wc : (∑ a∈A,w a)=#E := by
    rw [← Finset.sum_erase_add _ _ htA,wt,add_zero]
    exact (Finset.sum_congr rfl wE).trans cnt
  have ws : (∑ a∈A,(w a : ZMod (2*M))*a) = ∑ a∈E,(m (f a) : ZMod (2*M))*a := by
    rw [← Finset.sum_erase_add _ _ htA,wt,Nat.cast_zero,zero_mul,add_zero]
    exact Finset.sum_congr rfl (fun a ha => by rw [wE a ha])
  let diff := (∑ a∈A,(w a : ZMod (2*M))*a) - ∑ a∈E,a
  have fd : f diff = 0 := by
    dsimp only [diff]; rw [ws,map_sub,map_sum,map_sum]
    simp only [map_mul,map_natCast,sum,sub_self]
  have lift (b : ZMod (2*M)) (hb : b∈A) (eqn : diff+b=t) :
      ∀ a∈A,w a + (if a=b then 1 else 0) = 1 := by
    apply valid
    · rw [Finset.sum_add_distrib,wc]
      have hpos := Finset.card_pos.mpr (show A.Nonempty from ⟨0,zA⟩)
      simp only [Finset.sum_ite_eq',hb,if_true,size]; omega
    · simp only [Nat.cast_add,add_mul,Finset.sum_add_distrib,Nat.cast_ite,Nat.cast_one,
        Nat.cast_zero,ite_mul,one_mul,zero_mul,Finset.sum_ite_eq',hb,if_true]
      have hfull : (∑ a∈E,a)+t = ∑ a∈A,a := Finset.sum_erase_add _ _ tA
      dsimp only [diff] at eqn
      linear_combination eqn+hfull
  rcases project_kernel M hM diff fd with eq0|eqt
  · have all := lift t tA (by rw [eq0,zero_add])
    have hxne := Finset.ne_of_mem_erase hx
    simpa [w,hx,hxne] using all x (Finset.mem_of_mem_erase hx)
  · have bad := lift 0 zA (by rw [eqt,add_zero]) t tA
    simp [w,E,tne] at bad

/-! ### Two-torsion and difference uniqueness -/

private lemma uniq_diff {N : ℕ} {A : Finset (ZMod N)} (hv : IsValidMod A) {a b c d : ZMod N}
    (ha : a ∈ A) (hb : b ∈ A) (hc : c ∈ A) (hd : d ∈ A) (heq : a - b = c - d)
    (h2 : 2 * (a - b) ≠ 0) : a = c ∧ b = d := by
  have hsum : a + d = c + b := by linear_combination heq
  by_cases hcb : c = b
  · subst hcb
    exfalso
    by_cases had : a = d
    · subst had
      exact h2 (by linear_combination heq)
    · rcases sidon_of_valid hv hc hc ha hd had (by linear_combination -hsum) with
        ⟨h1, _⟩ | ⟨_, h1⟩
      · exact h2 (by rw [← h1, sub_self, mul_zero])
      · exact h2 (by rw [← h1, sub_self, mul_zero])
  · rcases sidon_of_valid hv ha hd hc hb hcb hsum with ⟨h1, h2'⟩ | ⟨h1, _⟩
    · exact ⟨h1, h2'.symm⟩
    · exact absurd (by rw [h1, sub_self, mul_zero]) h2

private lemma two_torsion_unique {N : ℕ} (hN : 0 < N) {x y : ZMod N} (hx : 2 * x = 0)
    (hy : 2 * y = 0) (hx0 : x ≠ 0) (hy0 : y ≠ 0) : x = y := by
  haveI : NeZero N := ⟨by omega⟩
  have key : ∀ z : ZMod N, 2 * z = 0 → z ≠ 0 → 2 * z.val = N := by
    intro z hz hz0
    have h1 : ((2 * z.val : ℕ) : ZMod N) = 0 := by
      push_cast
      rw [ZMod.natCast_zmod_val]
      exact hz
    obtain ⟨j, hj⟩ := (ZMod.natCast_eq_zero_iff _ _).mp h1
    have hlt := ZMod.val_lt z
    have hpos : 0 < z.val := Nat.pos_of_ne_zero (fun h => hz0 ((ZMod.val_eq_zero z).mp h))
    rcases j with _ | _ | j
    · omega
    · omega
    · nlinarith
  apply ZMod.val_injective
  have := key x hx hx0
  have := key y hy hy0
  omega

/-! ### Shifted collisions -/

private lemma shift_count_le_one {N : ℕ} {A : Finset (ZMod N)} (hv : IsValidMod A) {d : ZMod N}
    (hd : 2 * d ≠ 0) : #(A.filter fun b => b + d ∈ A) ≤ 1 := by
  classical
  apply Finset.card_le_one.mpr
  intro b1 h1 b2 h2
  rw [Finset.mem_filter] at h1 h2
  have := uniq_diff hv h1.2 h1.1 h2.2 h2.1 (by ring) (by rw [add_sub_cancel_left]; exact hd)
  exact this.2

private lemma shift_count_le_two {N : ℕ} {A : Finset (ZMod N)} (hv : IsValidMod A) {d : ZMod N}
    (hd : d ≠ 0) : #(A.filter fun b => b + d ∈ A) ≤ 2 := by
  classical
  rcases (A.filter fun b => b + d ∈ A).eq_empty_or_nonempty with h | ⟨b1, hb1⟩
  · rw [h]; simp
  · have sub : (A.filter fun b => b + d ∈ A) ⊆ {b1, b1 + d} := by
      intro b2 hb2
      rw [Finset.mem_insert, Finset.mem_singleton]
      by_contra hne
      push_neg at hne
      have m1 := Finset.mem_filter.mp hb1
      have m2 := Finset.mem_filter.mp hb2
      rcases sidon_of_valid hv m1.1 m2.2 m1.2 m2.1 (Ne.symm hne.2) (by ring) with
        ⟨h1, _⟩ | ⟨h1, _⟩
      · exact hd (by linear_combination -h1)
      · exact hne.1 h1.symm
    calc #(A.filter fun b => b + d ∈ A) ≤ #({b1, b1 + d} : Finset (ZMod N)) :=
          Finset.card_le_card sub
      _ ≤ 2 := Finset.card_le_two

private lemma shift_count_zero {N : ℕ} {A : Finset (ZMod N)} {d : ZMod N} (hd : d ≠ 0)
    (h2d : 2 * d = 0) (inj : Set.InjOn (fun x => 2 * x) (A : Set (ZMod N))) :
    #(A.filter fun b => b + d ∈ A) = 0 := by
  classical
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro b hb hbd
  have := inj (Finset.mem_coe.mpr hb) (Finset.mem_coe.mpr hbd)
    (show 2 * b = 2 * (b + d) by linear_combination -h2d)
  exact hd (by linear_combination -this)

private lemma inter_le_shift {N : ℕ} (A : Finset (ZMod N)) (a a' : ZMod N) :
    #(A.image (fun b => b + 2 * a) ∩ A.image (fun b => b + 2 * a')) ≤
      #(A.filter fun b => b + (2 * a - 2 * a') ∈ A) := by
  classical
  apply Finset.card_le_card_of_injOn (fun g => g - 2 * a)
  · intro g hg
    rw [Finset.mem_coe, Finset.mem_inter] at hg
    obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hg.1
    obtain ⟨b', hb', hbb⟩ := Finset.mem_image.mp hg.2
    rw [Finset.mem_coe, Finset.mem_filter]
    refine ⟨by simpa using hb, ?_⟩
    have : b + 2 * a - 2 * a + (2 * a - 2 * a') = b' := by linear_combination -hbb
    rw [this]; exact hb'
  · intro x _ y _ h
    simpa using h

/-! ### Lemma 3: `|A + 2.A| ≥ C(n+1, 2) - 2e` -/

private lemma lemma3_inj {N : ℕ} {A : Finset (ZMod N)} (hv : IsValidMod A)
    (inj : Set.InjOn (fun x => 2 * x) (A : Set (ZMod N))) :
    #A * (#A + 1) ≤ 2 * #(A.biUnion fun a => A.image (fun b => b + 2 * a)) := by
  classical
  have hb := bonferroni_k3 A (fun a => A.image (fun b => b + 2 * a))
  have hF : ∀ a ∈ A, #(A.image (fun b => b + 2 * a)) = #A := fun a _ =>
    Finset.card_image_of_injective _ (add_left_injective _)
  rw [Finset.sum_congr rfl hF, Finset.sum_const, smul_eq_mul] at hb
  have hpair : ∀ p ∈ A.offDiag,
      #(A.image (fun b => b + 2 * p.1) ∩ A.image (fun b => b + 2 * p.2)) ≤ 1 := by
    intro p hp
    obtain ⟨h1, h2, h12⟩ := Finset.mem_offDiag.mp hp
    refine (inter_le_shift A p.1 p.2).trans ?_
    have hd : 2 * p.1 - 2 * p.2 ≠ 0 := by
      intro h
      exact h12 (inj (Finset.mem_coe.mpr h1) (Finset.mem_coe.mpr h2)
        (show 2 * p.1 = 2 * p.2 by linear_combination h))
    by_cases h2d : 2 * (2 * p.1 - 2 * p.2) = 0
    · rw [shift_count_zero hd h2d inj]; omega
    · exact shift_count_le_one hv h2d
  have hsum := Finset.sum_le_sum hpair
  rw [Finset.sum_const, smul_eq_mul, mul_one] at hsum
  have hoff : #A.offDiag + #A = #A * #A := by
    rw [Finset.offDiag_card]; exact Nat.sub_add_cancel (Nat.le_mul_self _)
  have e : #A * (#A + 1) = #A * #A + #A := by ring
  rw [e]
  generalize #A * #A = s at *
  omega

private lemma erase_partner {N : ℕ} (hN : 0 < N) {A : Finset (ZMod N)} (hv : IsValidMod A)
    (h : ¬ Set.InjOn (fun x => 2 * x) (A : Set (ZMod N))) :
    ∃ c' ∈ A, Set.InjOn (fun x => 2 * x) ((A.erase c' : Finset (ZMod N)) : Set (ZMod N)) := by
  classical
  simp only [Set.InjOn, not_forall, exists_prop, Finset.mem_coe] at h
  obtain ⟨c, hc, c', hc', hcc, hne⟩ := h
  have hcc' : 2 * (c - c') = 0 := by linear_combination hcc
  have hcc0 : c - c' ≠ 0 := sub_ne_zero.mpr hne
  refine ⟨c', hc', ?_⟩
  intro a ha b hb hab
  rw [Finset.mem_coe, Finset.mem_erase] at ha hb
  by_contra hab'
  have hab2 : 2 * (a - b) = 0 := by
    have hab'' : 2 * a = 2 * b := hab
    linear_combination hab''
  have heq := two_torsion_unique hN hab2 hcc' (sub_ne_zero.mpr hab') hcc0
  by_cases hbc : b = c
  · subst hbc
    exact ha.1 (by linear_combination heq + hcc')
  · rcases sidon_of_valid hv ha.2 hc' hb.2 hc hbc (by linear_combination heq) with
      ⟨h1, _⟩ | ⟨_, h1⟩
    · exact hab' h1
    · exact hb.1 h1.symm

private lemma lemma3_gen {N : ℕ} (hN : 0 < N) {A : Finset (ZMod N)} (hv : IsValidMod A) :
    #A * (#A + 1) ≤ 2 * #(A.biUnion fun a => A.image (fun b => b + 2 * a)) + 4 := by
  classical
  by_cases inj : Set.InjOn (fun x => 2 * x) (A : Set (ZMod N))
  · have := lemma3_inj hv inj; omega
  obtain ⟨c', hc', inj0⟩ := erase_partner hN hv inj
  set A0 := A.erase c' with hA0def
  have hA0 : #A0 + 1 = #A := Finset.card_erase_add_one hc'
  have hb := bonferroni_k3 A0 (fun a => A.image (fun b => b + 2 * a))
  have hF : ∀ a ∈ A0, #(A.image (fun b => b + 2 * a)) = #A := fun a _ =>
    Finset.card_image_of_injective _ (add_left_injective _)
  rw [Finset.sum_congr rfl hF, Finset.sum_const, smul_eq_mul] at hb
  have hsub : (A0.biUnion fun a => A.image (fun b => b + 2 * a)) ⊆
      (A.biUnion fun a => A.image (fun b => b + 2 * a)) :=
    Finset.biUnion_subset_biUnion_of_subset_left _ (Finset.erase_subset _ _)
  have hR := Finset.card_le_card hsub
  have hpair : ∀ p ∈ A0.offDiag,
      #(A.image (fun b => b + 2 * p.1) ∩ A.image (fun b => b + 2 * p.2)) ≤
        1 + (if 2 * (2 * p.1 - 2 * p.2) = 0 then 1 else 0) := by
    intro p hp
    obtain ⟨h1, h2, h12⟩ := Finset.mem_offDiag.mp hp
    refine (inter_le_shift A p.1 p.2).trans ?_
    have hd : 2 * p.1 - 2 * p.2 ≠ 0 := by
      intro h
      exact h12 (inj0 (Finset.mem_coe.mpr h1) (Finset.mem_coe.mpr h2)
        (show 2 * p.1 = 2 * p.2 by linear_combination h))
    by_cases h2d : 2 * (2 * p.1 - 2 * p.2) = 0
    · rw [if_pos h2d]; have := shift_count_le_two hv hd; omega
    · rw [if_neg h2d]; have := shift_count_le_one hv h2d; omega
  have hsum := Finset.sum_le_sum hpair
  rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, mul_one, ← Finset.card_filter] at hsum
  -- at most two ordered pairs have a difference of order four
  have hS : #(A0.offDiag.filter fun p => 2 * (2 * p.1 - 2 * p.2) = 0) ≤ 2 := by
    set S := A0.offDiag.filter fun p => 2 * (2 * p.1 - 2 * p.2) = 0
    rcases S.eq_empty_or_nonempty with h | ⟨q, hq⟩
    · rw [h]; simp
    · have key : ∀ p ∈ S, 2 * (p.1 - p.2) ≠ 0 ∧ 2 * (2 * (p.1 - p.2)) = 0 := by
        intro p hp
        obtain ⟨hp1, hp2⟩ := Finset.mem_filter.mp hp
        obtain ⟨h1, h2, h12⟩ := Finset.mem_offDiag.mp hp1
        refine ⟨fun h => h12 (inj0 (Finset.mem_coe.mpr h1) (Finset.mem_coe.mpr h2)
          (show 2 * p.1 = 2 * p.2 by linear_combination h)), by linear_combination hp2⟩
      have img : S.image (fun p => p.1 - p.2) ⊆ {q.1 - q.2, -(q.1 - q.2)} := by
        intro x hx
        obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hx
        obtain ⟨kp1, kp2⟩ := key p hp
        obtain ⟨kq1, kq2⟩ := key q hq
        have e2 : 2 * (p.1 - p.2) = 2 * (q.1 - q.2) := two_torsion_unique hN kp2 kq2 kp1 kq1
        rw [Finset.mem_insert, Finset.mem_singleton]
        by_cases hpq : p.1 - p.2 - (q.1 - q.2) = 0
        · left; linear_combination hpq
        · right
          have e3 := two_torsion_unique hN
            (show 2 * (p.1 - p.2 - (q.1 - q.2)) = 0 by linear_combination e2) kq2 hpq kq1
          linear_combination e3 + kq2
      have injS : Set.InjOn (fun p : ZMod N × ZMod N => p.1 - p.2) (S : Set (ZMod N × ZMod N)) := by
        intro p hp p' hp' h
        have hpS := Finset.mem_coe.mp hp
        have hp'S := Finset.mem_coe.mp hp'
        obtain ⟨a1, a2, _⟩ := Finset.mem_offDiag.mp (Finset.mem_filter.mp hpS).1
        obtain ⟨b1, b2, _⟩ := Finset.mem_offDiag.mp (Finset.mem_filter.mp hp'S).1
        have := uniq_diff hv (Finset.mem_of_mem_erase a1) (Finset.mem_of_mem_erase a2)
          (Finset.mem_of_mem_erase b1) (Finset.mem_of_mem_erase b2) h (key p hpS).1
        exact Prod.ext this.1 this.2
      calc #S = #(S.image fun p => p.1 - p.2) := (Finset.card_image_of_injOn injS).symm
        _ ≤ #({q.1 - q.2, -(q.1 - q.2)} : Finset (ZMod N)) := Finset.card_le_card img
        _ ≤ 2 := Finset.card_le_two
  have hoff : #A0.offDiag + #A0 = #A0 * #A0 := by
    rw [Finset.offDiag_card]; exact Nat.sub_add_cancel (Nat.le_mul_self _)
  rw [← hA0] at hb ⊢
  have e1 : #A0 * (#A0 + 1) = #A0 * #A0 + #A0 := by ring
  have e2 : (#A0 + 1) * (#A0 + 1 + 1) = #A0 * #A0 + 3 * #A0 + 2 := by ring
  rw [e1] at hb
  rw [e2]
  generalize #A0 * #A0 = s at *
  omega

private lemma doubles_gen {N : ℕ} (hN : 0 < N) {A : Finset (ZMod N)} (hv : IsValidMod A) :
    #A ≤ #(A.image fun a => 2 * a) + 1 := by
  classical
  by_cases inj : Set.InjOn (fun x => 2 * x) (A : Set (ZMod N))
  · rw [Finset.card_image_of_injOn inj]; omega
  obtain ⟨c', hc', inj0⟩ := erase_partner hN hv inj
  have h1 := Finset.card_erase_add_one hc'
  have h2 : #((A.erase c').image fun a => 2 * a) ≤ #(A.image fun a => 2 * a) :=
    Finset.card_le_card (Finset.image_subset_image (Finset.erase_subset _ _))
  rw [Finset.card_image_of_injOn inj0] at h2
  omega

/-! ### Levels: squarefree sums and doubled sums (Theorem 1) -/

private def Sq {N : ℕ} (A : Finset (ZMod N)) (k : ℕ) : Finset (ZMod N) :=
  (A.powersetCard k).image (fun S => ∑ x ∈ S, x)

private def Rep {N : ℕ} (A : Finset (ZMod N)) (k : ℕ) (X : Finset (ZMod N)) : Prop :=
  ∀ x ∈ X, ∃ P : Multiset (ZMod N), (∀ a ∈ P, a ∈ A) ∧ P.card = k ∧ P.sum = x

private def DRep {N : ℕ} (A : Finset (ZMod N)) (k : ℕ) (X : Finset (ZMod N)) : Prop :=
  ∀ x ∈ X, ∃ P : Multiset (ZMod N), (∀ a ∈ P, a ∈ A) ∧ P.card = k ∧ ¬ P.Nodup ∧ P.sum = x

private lemma rep_sq {N : ℕ} (A : Finset (ZMod N)) (k : ℕ) : Rep A k (Sq A k) := by
  intro x hx
  obtain ⟨S, hS, rfl⟩ := Finset.mem_image.mp hx
  rw [Finset.mem_powersetCard] at hS
  exact ⟨S.val, fun a ha => hS.1 ha, by rw [Finset.card_val, hS.2], finset_val_sum S⟩

private lemma rep_union {N : ℕ} {A : Finset (ZMod N)} {k : ℕ} {X Y : Finset (ZMod N)}
    (hX : Rep A k X) (hY : Rep A k Y) : Rep A k (X ∪ Y) := by
  intro x hx
  rcases Finset.mem_union.mp hx with h | h
  · exact hX x h
  · exact hY x h

private lemma rep_of_drep {N : ℕ} {A : Finset (ZMod N)} {k : ℕ} {X : Finset (ZMod N)}
    (hX : DRep A k X) : Rep A k X := by
  intro x hx
  obtain ⟨P, hP, hc, _, hs⟩ := hX x hx
  exact ⟨P, hP, hc, hs⟩

private lemma card_level {N : ℕ} {A : Finset (ZMod N)} (hv : IsValidMod A) {k : ℕ}
    {X : Finset (ZMod N)} (hX : DRep A k X) : #(Sq A k ∪ X) = (#A).choose k + #X := by
  classical
  have hdis : Disjoint (Sq A k) X := by
    rw [Finset.disjoint_left]
    intro x hx hxX
    obtain ⟨S, hS, rfl⟩ := Finset.mem_image.mp hx
    rw [Finset.mem_powersetCard] at hS
    obtain ⟨P, hP, hPc, hPn, hPs⟩ := hX _ hxX
    have := multiset_eq_of_valid hv P hP S hS.1 (by rw [hPc, hS.2]) hPs
    exact hPn (this ▸ S.nodup)
  rw [Finset.card_union_of_disjoint hdis]
  unfold Sq
  rw [card_powersetCard_sum hv k]

private lemma drep_doubles {N : ℕ} (A : Finset (ZMod N)) :
    DRep A 2 (A.image fun a => 2 * a) := by
  intro x hx
  obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hx
  refine ⟨a ::ₘ a ::ₘ 0, ?_, by simp, ?_, by simp [two_mul]⟩
  · intro b hb
    simp only [Multiset.mem_cons, Multiset.notMem_zero, or_false, or_self] at hb
    rw [hb]; exact ha
  · intro hnd
    rw [Multiset.nodup_cons] at hnd
    exact hnd.1 (Multiset.mem_cons_self _ _)

private lemma drep_three {N : ℕ} (A : Finset (ZMod N)) :
    DRep A 3 (A.biUnion fun a => A.image fun b => b + 2 * a) := by
  intro x hx
  obtain ⟨a, ha, hx'⟩ := Finset.mem_biUnion.mp hx
  obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hx'
  refine ⟨a ::ₘ a ::ₘ b ::ₘ 0, ?_, by simp, ?_, ?_⟩
  · intro c hc
    simp only [Multiset.mem_cons, Multiset.notMem_zero, or_false] at hc
    rcases hc with rfl | rfl | rfl <;> assumption
  · intro hnd
    rw [Multiset.nodup_cons] at hnd
    exact hnd.1 (Multiset.mem_cons_self _ _)
  · simp only [Multiset.sum_cons, Multiset.sum_zero]; ring

private lemma drep_shift {N : ℕ} {A : Finset (ZMod N)} {k : ℕ} {X : Finset (ZMod N)}
    (hX : Rep A k X) {a0 : ZMod N} (ha0 : a0 ∈ A) :
    DRep A (k + 2) (X.image fun x => x + 2 * a0) := by
  intro y hy
  obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hy
  obtain ⟨P, hP, hPc, hPs⟩ := hX x hx
  refine ⟨a0 ::ₘ a0 ::ₘ P, ?_, by simp [hPc], ?_, ?_⟩
  · intro c hc
    rcases Multiset.mem_cons.mp hc with rfl | hc
    · exact ha0
    rcases Multiset.mem_cons.mp hc with rfl | hc
    · exact ha0
    exact hP c hc
  · intro hnd
    rw [Multiset.nodup_cons] at hnd
    exact hnd.1 (Multiset.mem_cons_self _ _)
  · rw [Multiset.sum_cons, Multiset.sum_cons, hPs]; ring

/-- Theorem 5 of the notes (duality): sums of `k1` and of `k2 = n - k1` elements meet, after
reflection through the total, only in the squarefree sums. -/
private lemma duality {N : ℕ} (hN : 0 < N) {A : Finset (ZMod N)} (hv : IsValidMod A)
    {k1 k2 : ℕ} (hk : k1 + k2 = #A) {X Y : Finset (ZMod N)} (hX : Rep A k1 X)
    (hY : Rep A k2 Y) : #X + #Y ≤ N + (#A).choose k1 := by
  classical
  have : NeZero N := ⟨by omega⟩
  let S := ∑ a ∈ A, a
  let Y' := Y.image (fun y => S - y)
  have hY'card : #Y' = #Y := by
    apply Finset.card_image_of_injective
    intro a b hab; linear_combination -hab
  have huni : #(X ∪ Y') ≤ N := by
    calc #(X ∪ Y') ≤ Fintype.card (ZMod N) := Finset.card_le_univ _
      _ = N := ZMod.card N
  have hinter_sub : X ∩ Y' ⊆ Sq A k1 := by
    intro x hx
    rcases Finset.mem_inter.1 hx with ⟨hxX, hxY'⟩
    rcases Finset.mem_image.1 hxY' with ⟨y, hyY, hyx⟩
    rcases hX x hxX with ⟨P, hP, hPc, hPs⟩
    rcases hY y hyY with ⟨Q, hQ, hQc, hQs⟩
    have hPQ : ∀ a ∈ P + Q, a ∈ A := by
      intro a ha; rw [Multiset.mem_add] at ha
      rcases ha with ha | ha
      · exact hP a ha
      · exact hQ a ha
    have hPQeq := multiset_eq_of_valid hv (P + Q) hPQ A (Finset.Subset.refl A)
      (by rw [Multiset.card_add, hPc, hQc, hk])
      (by rw [Multiset.sum_add, hPs, hQs]; linear_combination -hyx)
    have hPnd : P.Nodup := by
      have hPle : P ≤ A.val := by rw [← hPQeq]; exact Multiset.le_add_right P Q
      exact Multiset.nodup_of_le hPle A.nodup
    let U : Finset (ZMod N) := ⟨P, hPnd⟩
    have hUmem : U ∈ A.powersetCard k1 := by
      rw [Finset.mem_powersetCard]
      exact ⟨fun a ha => hP a ha, hPc⟩
    exact Finset.mem_image.2 ⟨U, hUmem, by rw [← finset_val_sum]; exact hPs⟩
  have hinter : #(X ∩ Y') ≤ (#A).choose k1 := by
    calc #(X ∩ Y') ≤ #(Sq A k1) := Finset.card_le_card hinter_sub
      _ = (#A).choose k1 := card_powersetCard_sum hv k1
  have hcu := Finset.card_union_add_card_inter X Y'
  omega

private lemma levels {N : ℕ} (hN : 0 < N) {A : Finset (ZMod N)} (hv : IsValidMod A)
    (hne : A.Nonempty) :
    ∃ X2 X3 X4 X5 : Finset (ZMod N), Rep A 2 X2 ∧ Rep A 3 X3 ∧ Rep A 4 X4 ∧ Rep A 5 X5 ∧
      #X4 = (#A).choose 4 + #X2 ∧ #X5 = (#A).choose 5 + #X3 ∧
      (#A).choose 2 + #A ≤ #X2 + 1 ∧ 2 * (#A).choose 3 + #A * (#A + 1) ≤ 2 * #X3 + 4 ∧
      (Set.InjOn (fun x => 2 * x) (A : Set (ZMod N)) →
        (#A).choose 2 + #A ≤ #X2 ∧ 2 * (#A).choose 3 + #A * (#A + 1) ≤ 2 * #X3) := by
  classical
  obtain ⟨a0, ha0⟩ := hne
  have r2 : Rep A 2 (Sq A 2 ∪ A.image fun a => 2 * a) :=
    rep_union (rep_sq A 2) (rep_of_drep (drep_doubles A))
  have r3 : Rep A 3 (Sq A 3 ∪ A.biUnion fun a => A.image fun b => b + 2 * a) :=
    rep_union (rep_sq A 3) (rep_of_drep (drep_three A))
  have c2 := card_level hv (drep_doubles A)
  have c3 := card_level hv (drep_three A)
  have d4 : DRep A 4 ((Sq A 2 ∪ A.image fun a => 2 * a).image fun x => x + 2 * a0) :=
    drep_shift r2 ha0
  have d5 : DRep A 5
      ((Sq A 3 ∪ A.biUnion fun a => A.image fun b => b + 2 * a).image fun x => x + 2 * a0) :=
    drep_shift r3 ha0
  refine ⟨_, _, _, _, r2, r3, rep_union (rep_sq A 4) (rep_of_drep d4),
    rep_union (rep_sq A 5) (rep_of_drep d5), ?_, ?_, ?_, ?_, ?_⟩
  · rw [card_level hv d4, Finset.card_image_of_injective _ (add_left_injective _)]
  · rw [card_level hv d5, Finset.card_image_of_injective _ (add_left_injective _)]
  · have := doubles_gen hN hv; omega
  · have := lemma3_gen hN hv; omega
  · intro inj
    have h1 : #(A.image fun a => 2 * a) = #A := Finset.card_image_of_injOn inj
    have h2 := lemma3_inj hv inj
    constructor <;> omega

private lemma inj_of_odd {N : ℕ} (hodd : N % 2 = 1) (A : Finset (ZMod N)) :
    Set.InjOn (fun x => 2 * x) (A : Set (ZMod N)) :=
  fun _ _ _ _ h => mul_two_inj hodd h

/-! ### Theorem 7 of the notes for `5 ≤ n ≤ 8` -/

private lemma T7_5 {N : ℕ} (hN : 0 < N) {A : Finset (ZMod N)} (hv : IsValidMod A) (hA : #A = 5) :
    27 ≤ N ∧ (Set.InjOn (fun x => 2 * x) (A : Set (ZMod N)) → 30 ≤ N) := by
  obtain ⟨X2, X3, X4, X5, r2, r3, r4, r5, c4, c5, b2, b3, binj⟩ :=
    levels hN hv (Finset.card_pos.mp (by omega))
  have d := duality hN hv (by omega : 2 + 3 = #A) r2 r3
  have e2 : Nat.choose 5 2 = 10 := by decide
  have e3 : Nat.choose 5 3 = 10 := by decide
  rw [hA, e2] at d b2
  rw [hA, e3] at b3
  rw [hA, e2, e3] at binj
  refine ⟨by omega, fun inj => ?_⟩
  obtain ⟨i2, i3⟩ := binj inj
  omega

private lemma T7_6 {N : ℕ} (hN : 0 < N) {A : Finset (ZMod N)} (hv : IsValidMod A) (hA : #A = 6) :
    58 ≤ N ∧ (Set.InjOn (fun x => 2 * x) (A : Set (ZMod N)) → 62 ≤ N) := by
  obtain ⟨X2, X3, X4, X5, r2, r3, r4, r5, c4, c5, b2, b3, binj⟩ :=
    levels hN hv (Finset.card_pos.mp (by omega))
  have d := duality hN hv (by omega : 3 + 3 = #A) r3 r3
  have e2 : Nat.choose 6 2 = 15 := by decide
  have e3 : Nat.choose 6 3 = 20 := by decide
  rw [hA, e3] at d b3
  rw [hA, e2, e3] at binj
  refine ⟨by omega, fun inj => ?_⟩
  obtain ⟨i2, i3⟩ := binj inj
  omega

private lemma T7_7 {N : ℕ} (hN : 0 < N) {A : Finset (ZMod N)} (hv : IsValidMod A) (hA : #A = 7) :
    88 ≤ N ∧ (Set.InjOn (fun x => 2 * x) (A : Set (ZMod N)) → 91 ≤ N) := by
  obtain ⟨X2, X3, X4, X5, r2, r3, r4, r5, c4, c5, b2, b3, binj⟩ :=
    levels hN hv (Finset.card_pos.mp (by omega))
  have d := duality hN hv (by omega : 3 + 4 = #A) r3 r4
  have e2 : Nat.choose 7 2 = 21 := by decide
  have e3 : Nat.choose 7 3 = 35 := by decide
  have e4 : Nat.choose 7 4 = 35 := by decide
  rw [hA, e3] at d b3
  rw [hA, e2] at b2
  rw [hA, e4] at c4
  rw [hA, e2, e3] at binj
  refine ⟨by omega, fun inj => ?_⟩
  obtain ⟨i2, i3⟩ := binj inj
  omega

private lemma T7_8 {N : ℕ} (hN : 0 < N) {A : Finset (ZMod N)} (hv : IsValidMod A) (hA : #A = 8) :
    180 ≤ N ∧ (Set.InjOn (fun x => 2 * x) (A : Set (ZMod N)) → 184 ≤ N) := by
  obtain ⟨X2, X3, X4, X5, r2, r3, r4, r5, c4, c5, b2, b3, binj⟩ :=
    levels hN hv (Finset.card_pos.mp (by omega))
  have d := duality hN hv (by omega : 3 + 5 = #A) r3 r5
  have e2 : Nat.choose 8 2 = 28 := by decide
  have e3 : Nat.choose 8 3 = 56 := by decide
  have e5 : Nat.choose 8 5 = 56 := by decide
  rw [hA, e3] at d b3
  rw [hA, e5] at c5
  rw [hA, e2, e3] at binj
  refine ⟨by omega, fun inj => ?_⟩
  obtain ⟨i2, i3⟩ := binj inj
  omega

/-! ### The two descents for an even modulus -/

/-- Halving keeps the absence of antipodal pairs. -/
private lemma halve_injOn {M : ℕ} (hM : 0 < M) (C : Finset (ZMod (2 * M))) (p : ℕ)
    (hp : ∀ a ∈ C, a.val % 2 = p)
    (inj : Set.InjOn (fun x => 2 * x) (C : Set (ZMod (2 * M)))) :
    Set.InjOn (fun x => 2 * x) ((C.image fun a => ((a.val / 2 : ℕ) : ZMod M)) : Set (ZMod M)) := by
  classical
  haveI : NeZero (2 * M) := ⟨by omega⟩
  intro x hx y hy hxy
  obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hx)
  obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hy)
  suffices hab : a = b by rw [hab]
  apply inj (Finset.mem_coe.mpr ha) (Finset.mem_coe.mpr hb)
  have h1 : ((2 * (a.val / 2) : ℕ) : ZMod M) = ((2 * (b.val / 2) : ℕ) : ZMod M) := by
    push_cast
    exact hxy
  rw [ZMod.natCast_eq_natCast_iff] at h1
  have h2 := (Nat.ModEq.mul_left' 2 h1).add_right (2 * p)
  have ea : 2 * a.val = 2 * (2 * (a.val / 2)) + 2 * p := by have := hp a ha; omega
  have eb : 2 * b.val = 2 * (2 * (b.val / 2)) + 2 * p := by have := hp b hb; omega
  rw [← ea, ← eb, ← ZMod.natCast_eq_natCast_iff] at h2
  push_cast at h2
  rw [ZMod.natCast_zmod_val, ZMod.natCast_zmod_val] at h2
  exact h2

/-- A parity class holding all but at most one residue halves to a valid set of one size less. -/
private lemma parity_descent {M : ℕ} (hM : 0 < M) (A : Finset (ZMod (2 * M)))
    (hv : IsValidMod A) (hpos : 0 < #A)
    (h : #(A.filter fun a => a.val % 2 = 0) ≤ 1 ∨ #(A.filter fun a => a.val % 2 = 1) ≤ 1) :
    ∃ B : Finset (ZMod M), #B + 1 = #A ∧ IsValidMod B ∧
      (Set.InjOn (fun x => 2 * x) (A : Set (ZMod (2 * M))) →
        Set.InjOn (fun x => 2 * x) (B : Set (ZMod M))) := by
  classical
  have hsplit : #(A.filter fun a => a.val % 2 = 0) + #(A.filter fun a => a.val % 2 = 1) = #A := by
    have := Finset.card_filter_add_card_filter_not (s := A) (fun a : ZMod (2 * M) => a.val % 2 = 0)
    have e : (A.filter fun a => ¬ (a.val % 2 = 0)) = A.filter fun a => a.val % 2 = 1 := by
      ext x
      simp only [Finset.mem_filter]
      constructor
      · rintro ⟨h1, h2⟩; exact ⟨h1, by omega⟩
      · rintro ⟨h1, h2⟩; exact ⟨h1, by omega⟩
    rw [e] at this
    exact this
  obtain ⟨p, hp⟩ : ∃ p, #A ≤ #(A.filter fun a => a.val % 2 = p) + 1 := by
    rcases h with h | h
    · exact ⟨1, by omega⟩
    · exact ⟨0, by omega⟩
  obtain ⟨C, hC, hCc⟩ := Finset.exists_subset_card_eq
    (show #A - 1 ≤ #(A.filter fun a => a.val % 2 = p) by omega)
  have hCp : ∀ a ∈ C, a.val % 2 = p := fun a ha => (Finset.mem_filter.mp (hC ha)).2
  have hCA : C ⊆ A := hC.trans (Finset.filter_subset _ _)
  obtain ⟨hc, hvC⟩ := halve_explicit hM C p hCp (isValidMod_subset hCA hv)
  refine ⟨_, by omega, hvC, fun inj => halve_injOn hM C p hCp (inj.mono ?_)⟩
  intro x hx
  exact Finset.mem_coe.mpr (hCA (Finset.mem_coe.mp hx))

/-- An antipodal pair can be translated to `{0, M}`. -/
private lemma antipodal_normalize {M : ℕ} (hM : 0 < M) (A : Finset (ZMod (2 * M)))
    (hv : IsValidMod A) (h : ¬ Set.InjOn (fun x => 2 * x) (A : Set (ZMod (2 * M)))) :
    ∃ A' : Finset (ZMod (2 * M)), #A' = #A ∧ (0 : ZMod (2 * M)) ∈ A' ∧
      ((M : ℕ) : ZMod (2 * M)) ∈ A' ∧ IsValidMod A' := by
  classical
  simp only [Set.InjOn, not_forall, exists_prop, Finset.mem_coe] at h
  obtain ⟨a, ha, b, hb, e, hne⟩ := h
  have hroot : 2 * (b - a) = 0 := by linear_combination -e
  have half := ((halves M hM (b - a)).mp hroot).resolve_left (sub_ne_zero.mpr (Ne.symm hne))
  exact ⟨A.image (fun x => x - a), Finset.card_image_of_injective _ sub_left_injective,
    Finset.mem_image.mpr ⟨a, ha, sub_self a⟩, Finset.mem_image.mpr ⟨b, hb, half⟩,
    OMA.R_Arxiv_2607_08366_min_modulus_R2.valid_translate A a hv⟩

/-- A valid set containing `0` and `M` modulo `2M` gives a valid set of one size less modulo `M`. -/
private lemma merge_descent {M : ℕ} (hM : 0 < M) (A : Finset (ZMod (2 * M)))
    (h0 : (0 : ZMod (2 * M)) ∈ A) (hM' : ((M : ℕ) : ZMod (2 * M)) ∈ A) (hv : IsValidMod A) :
    ∃ B : Finset (ZMod M), #B + 1 = #A ∧ IsValidMod B := by
  obtain ⟨B, hB, -, -, hvB⟩ := merge_pair M hM A h0 hM' hv
  have hpos : 0 < #A := Finset.card_pos.mpr ⟨0, h0⟩
  exact ⟨B, by omega, hvB⟩

/-! ### Assembly, size by size -/

private lemma Q5 {N : ℕ} (hN : 0 < N) (hlt : N < 28) (A : Finset (ZMod N)) (hA : #A = 5)
    (hv : IsValidMod A) : False := by
  have h1 := (T7_5 hN hv hA).1
  have hodd : N % 2 = 1 := by omega
  have h2 := (T7_5 hN hv hA).2 (inj_of_odd hodd A)
  omega

private lemma Q6 {N : ℕ} (hN : 0 < N) (hlt : N < 60) (A : Finset (ZMod N)) (hA : #A = 6)
    (hv : IsValidMod A) : False := by
  have h1 := (T7_6 hN hv hA).1
  by_cases inj : Set.InjOn (fun x => 2 * x) (A : Set (ZMod N))
  · have := (T7_6 hN hv hA).2 inj
    omega
  rcases Nat.mod_two_eq_zero_or_one N with hev | hodd
  · obtain ⟨M, rfl⟩ : ∃ M, N = 2 * M := ⟨N / 2, by omega⟩
    have hM : 0 < M := by omega
    obtain ⟨A', hA', h0, hM', hv'⟩ := antipodal_normalize hM A hv inj
    obtain ⟨B, hB, hvB⟩ := merge_descent hM A' h0 hM' hv'
    have hM29 : M = 29 := by omega
    have := (T7_5 hM hvB (by omega)).2 (inj_of_odd (by omega) B)
    omega
  · exact inj (inj_of_odd hodd A)

private lemma Q7 (h1 : H1) (h3 : H3) {N : ℕ} (hN : 0 < N) (hlt : N < 124)
    (A : Finset (ZMod N)) (hA : #A = 7) (hv : IsValidMod A) : False := by
  rcases Nat.mod_two_eq_zero_or_one N with hev | hodd
  · obtain ⟨M, rfl⟩ : ∃ M, N = 2 * M := ⟨N / 2, by omega⟩
    have hM : 0 < M := by omega
    by_cases inj : Set.InjOn (fun x => 2 * x) (A : Set (ZMod (2 * M)))
    · by_cases bal : 2 ≤ #(A.filter fun a => a.val % 2 = 0) ∧
          2 ≤ #(A.filter fun a => a.val % 2 = 1)
      · have hb := (T7_7 hN hv hA).2 inj
        exact h1 (2 * M) (by omega) hlt (by omega) A hA inj bal.1 bal.2 hv
      · obtain ⟨B, hB, hvB, hBinj⟩ := parity_descent hM A hv (by omega) (by omega)
        have := (T7_6 hM hvB (by omega)).2 (hBinj inj)
        omega
    · obtain ⟨A', hA', h0, hM', hv'⟩ := antipodal_normalize hM A hv inj
      obtain ⟨B, hB, hvB⟩ := merge_descent hM A' h0 hM' hv'
      have hM60 : M = 60 := by
        by_contra hne
        by_cases hM60 : M < 60
        · exact Q6 hM hM60 B (by omega) hvB
        · have hodd' : M % 2 = 1 := by omega
          have := (T7_6 hM hvB (by omega)).2 (inj_of_odd hodd' B)
          omega
      subst hM60
      exact h3 A' (by omega) h0 (by simpa using hM') hv'
  · have := bound_n7 hodd hv hA
    omega

private lemma Q8 (h1 : H1) (h2 : H2) (h3 : H3) {N : ℕ} (hN : 0 < N) (hlt : N < 248)
    (A : Finset (ZMod N)) (hA : #A = 8) (hv : IsValidMod A) : False := by
  rcases Nat.mod_two_eq_zero_or_one N with hev | hodd
  · obtain ⟨M, rfl⟩ : ∃ M, N = 2 * M := ⟨N / 2, by omega⟩
    have hM : 0 < M := by omega
    have seven : ∀ B : Finset (ZMod M), #B = 7 → IsValidMod B → False :=
      fun B hB hvB => Q7 h1 h3 hM (by omega) B hB hvB
    by_cases inj : Set.InjOn (fun x => 2 * x) (A : Set (ZMod (2 * M)))
    · by_cases bal : 2 ≤ #(A.filter fun a => a.val % 2 = 0) ∧
          2 ≤ #(A.filter fun a => a.val % 2 = 1)
      · have hb := (T7_8 hN hv hA).2 inj
        exact h2 (2 * M) (by omega) hlt (by omega) A hA inj bal.1 bal.2 hv
      · obtain ⟨B, hB, hvB, -⟩ := parity_descent hM A hv (by omega) (by omega)
        exact seven B (by omega) hvB
    · obtain ⟨A', hA', h0, hM', hv'⟩ := antipodal_normalize hM A hv inj
      obtain ⟨B, hB, hvB⟩ := merge_descent hM A' h0 hM' hv'
      exact seven B (by omega) hvB
  · have := bound_n8 hodd hv hA
    omega

end

theorem main : H1 → H2 → H3 → OMA.R_Arxiv_2607_08366_min_modulus_R2_H2_R1.H3 := by
  intro h1 h2 h3 n N h5 h8 hlo hhi A hA _ _ hv
  have hN : 0 < N := lt_of_lt_of_le (Nat.two_pow_pos _) hlo
  have hn : n = 5 ∨ n = 6 ∨ n = 7 ∨ n = 8 := by omega
  rcases hn with rfl | rfl | rfl | rfl
  · change N < 28 at hhi
    exact Q5 hN hhi A hA hv
  · change N < 60 at hhi
    exact Q6 hN hhi A hA hv
  · change N < 124 at hhi
    exact Q7 h1 h3 hN hhi A hA hv
  · change N < 248 at hhi
    exact Q8 h1 h2 h3 hN hhi A hA hv

end OMA.R_Arxiv_2607_08366_min_modulus_R2_H2_R1_H3_R1
