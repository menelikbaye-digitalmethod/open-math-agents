import OMAReductions.R_Arxiv_2607_08366_min_modulus_R2_H2_R1_H3_R1

/-!
Proof of Arxiv.2607.08366.min_modulus.R2.H2.R1.H3.R1.H1: no balanced, antipodal-free valid
7-set exists modulo an even N with 92 <= N < 124 (in fact N >= 128).

We generalize the sumset-duality and Dawson-Sankoff 3A/4A framework of reduction R1.H1.R2
from odd moduli to arbitrary even moduli N = 2M with Set.InjOn (2 * .) A (proving an
unconditional 4-pair upper bound on U-edges covering both 2d = 0 and 2d != 0), and combine
it with a new parity-fiber U-edge lower bound U_ord >= 2n - 4 for balanced antipodal-free
valid sets via unique 2-subset M-pairs and intersecting M-AP families. At n = 7 this yields
U_ord >= 10 and 6N >= 714 + 5 * U_ord >= 764, contradicting N < 124.
-/

namespace OMA.MinModulusEvenH1

open Finset Arxiv.«2607.08366»
open scoped Pointwise

section Core

private lemma finset_val_sum {α : Type*} [AddCommMonoid α] (s : Finset α) :
    s.val.sum = ∑ x ∈ s, x :=
  Finset.sum_val s

private lemma isValidMod_translate {N : ℕ} {A : Finset (ZMod N)} (hv : IsValidMod A)
    (c : ZMod N) : IsValidMod (A.image (fun x => x + c)) := by
  classical
  have hinj : Function.Injective (fun x : ZMod N => x + c) := fun a b h => by linear_combination h
  intro m hm_card hm_sum b hb
  rcases Finset.mem_image.1 hb with ⟨a0, ha0, rfl⟩
  rw [Finset.card_image_of_injective A hinj, Finset.sum_image (fun x _ y _ h => hinj h)] at hm_card
  rw [Finset.sum_image (fun x _ y _ h => hinj h),
    Finset.sum_image (fun x _ y _ h => hinj h)] at hm_sum
  have hsumA : ∑ a ∈ A, (m (a + c) : ZMod N) * a = ∑ a ∈ A, a := by
    have hcast : ∑ a ∈ A, (m (a + c) : ZMod N) = (#A : ZMod N) := by
      rw [← Nat.cast_sum, hm_card]
    have h1 : ∑ a ∈ A, (m (a + c) : ZMod N) * (a + c) =
        ∑ a ∈ A, (m (a + c) : ZMod N) * a + (#A : ZMod N) * c := by
      simp only [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, hcast]
    have h2 : ∑ a ∈ A, (a + c) = ∑ a ∈ A, a + (#A : ZMod N) * c := by
      rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul]
    rw [h1, h2] at hm_sum
    linear_combination hm_sum
  exact hv (fun a => m (a + c)) hm_card hsumA a0 ha0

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
    · intro x hx; exact hP x (Multiset.mem_toFinset.1 hx)
    · intro x _ hx; exact Multiset.count_eq_zero.2 (fun h => hx (Multiset.mem_toFinset.2 h))
  have hsum_ind : ∑ x ∈ A, (if x ∈ Q then (1 : ℕ) else 0) = #Q := by
    rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.inter_eq_right.2 hQ]
    simp
  have hm_card : ∑ x ∈ A, m x = #A := by
    have h1 : ∑ x ∈ A, (m x + (if x ∈ Q then 1 else 0)) = ∑ x ∈ A, (1 + P.count x) := by
      refine Finset.sum_congr rfl fun x _ => ?_
      dsimp only [m]; have := hle x; omega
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

private lemma sidon_of_valid {N : ℕ} {A : Finset (ZMod N)} (hv : IsValidMod A)
    {a b c d : ZMod N} (ha : a ∈ A) (hb : b ∈ A) (hc : c ∈ A) (hd : d ∈ A)
    (hcd : c ≠ d) (heq : a + b = c + d) : (a = c ∧ b = d) ∨ (a = d ∧ b = c) := by
  classical
  let P : Multiset (ZMod N) := a ::ₘ b ::ₘ 0
  let Q : Finset (ZMod N) := {c, d}
  have hQsub : Q ⊆ A := by
    intro x hx; simp [Q] at hx; rcases hx with rfl | rfl <;> assumption
  have hQcard : #Q = 2 := Finset.card_pair hcd
  have hQsum : ∑ x ∈ Q, x = c + d := Finset.sum_pair hcd
  have hPmem : ∀ x ∈ P, x ∈ A := by
    intro x hx; simp [P] at hx; rcases hx with rfl | rfl <;> assumption
  have hmeq := multiset_eq_of_valid hv P hPmem Q hQsub (by simp [P, hQcard])
    (by simp [P, hQsum, heq])
  have haQ : a ∈ Q := by
    have : a ∈ Q.val := hmeq ▸ (by simp [P])
    exact this
  have hbQ : b ∈ Q := by
    have : b ∈ Q.val := hmeq ▸ (by simp [P])
    exact this
  have hab : a ≠ b := by
    intro h; subst h
    have hcnt := congrArg (Multiset.count a) hmeq
    have h2 : P.count a = 2 := by simp [P]
    have h1 : Q.val.count a ≤ 1 := Multiset.nodup_iff_count_le_one.1 Q.nodup a
    omega
  simp [Q] at haQ hbQ
  rcases haQ with rfl | rfl <;> rcases hbQ with rfl | rfl
  · exact absurd rfl hab
  · exact Or.inl ⟨rfl, rfl⟩
  · exact Or.inr ⟨rfl, rfl⟩
  · exact absurd rfl hab

private lemma no_3ap {N : ℕ} {A : Finset (ZMod N)} (hv : IsValidMod A)
    (hinj2 : Set.InjOn (fun x => 2 * x) (A : Set (ZMod N)))
    {a b c : ZMod N} (ha : a ∈ A) (hb : b ∈ A) (hc : c ∈ A)
    (heq : a + b = 2 * c) : a = c ∧ b = c := by
  by_cases hab : a = b
  · subst hab
    have h : a = c := hinj2 ha hc (by linear_combination heq)
    exact ⟨h, h⟩
  · exfalso
    have h := sidon_of_valid hv hc hc ha hb hab (by linear_combination -heq)
    rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact hab (h1.symm.trans h2)
    · exact hab (h2.symm.trans h1)

private lemma diff_inj {N : ℕ} {A : Finset (ZMod N)} (hv : IsValidMod A)
    (hinj2 : Set.InjOn (fun x => 2 * x) (A : Set (ZMod N)))
    {a b c d : ZMod N} (ha : a ∈ A) (hb : b ∈ A) (hc : c ∈ A) (hd : d ∈ A)
    (hab : a ≠ b) (heq : a - b = c - d) : a = c ∧ b = d := by
  have hsum : a + d = b + c := by linear_combination heq
  by_cases hbc : b = c
  · subst hbc
    have h3 := no_3ap hv hinj2 ha hd hb (by linear_combination hsum)
    exact absurd h3.1 hab
  · rcases sidon_of_valid hv ha hd hb hc hbc hsum with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact absurd h1 hab
    · exact ⟨h1, h2.symm⟩

private lemma pair_eq_of_mem_of_card_two {α : Type*} [DecidableEq α] {P : Finset α} {a : α}
    (hP : #P = 2) (ha : a ∈ P) : ∃ b, b ≠ a ∧ P = {a, b} := by
  obtain ⟨b, hb, hba⟩ := Finset.exists_mem_ne (by omega : 1 < #P) a
  refine ⟨b, hba, ?_⟩
  symm
  apply Finset.eq_of_subset_of_card_le
  · intro x hx; simp at hx; rcases hx with rfl | rfl <;> assumption
  · rw [Finset.card_pair hba.symm, hP]

private lemma no_two_plus_one_eq_three {N : ℕ} {A : Finset (ZMod N)} (hv : IsValidMod A)
    {z y : ZMod N} (hz : z ∈ A) (hy : y ∈ A) {Q : Finset (ZMod N)} (hQ : Q ∈ A.powersetCard 3) :
    2 * z + y ≠ ∑ x ∈ Q, x := by
  intro heq
  rw [Finset.mem_powersetCard] at hQ
  let P : Multiset (ZMod N) := z ::ₘ z ::ₘ y ::ₘ 0
  have hPmem : ∀ x ∈ P, x ∈ A := by
    intro x hx; simp [P] at hx; rcases hx with rfl | rfl <;> assumption
  have hmeq := multiset_eq_of_valid hv P hPmem Q hQ.1 (by simp [P, hQ.2])
    (by simp [P]; linear_combination heq)
  have hcnt := congrArg (Multiset.count z) hmeq
  have h2 : 2 ≤ P.count z := by simp [P]
  have h1 : Q.val.count z ≤ 1 := Multiset.nodup_iff_count_le_one.1 Q.nodup z
  omega

private lemma no_two_plus_two_eq_four {N : ℕ} {A : Finset (ZMod N)} (hv : IsValidMod A)
    {z : ZMod N} (hz : z ∈ A) {P Q : Finset (ZMod N)}
    (hP : P ∈ A.powersetCard 2) (hQ : Q ∈ A.powersetCard 4) :
    2 * z + ∑ x ∈ P, x ≠ ∑ x ∈ Q, x := by
  intro heq
  rw [Finset.mem_powersetCard] at hP hQ
  let M : Multiset (ZMod N) := z ::ₘ z ::ₘ P.val
  have hMmem : ∀ x ∈ M, x ∈ A := by
    intro x hx; simp [M] at hx; rcases hx with rfl | hxP
    · exact hz
    · exact hP.1 hxP
  have hmeq := multiset_eq_of_valid hv M hMmem Q hQ.1 (by simp [M, hP.2, hQ.2])
    (by simp [M]; linear_combination heq)
  have hcnt := congrArg (Multiset.count z) hmeq
  have h2 : 2 ≤ M.count z := by simp [M]
  have h1 : Q.val.count z ≤ 1 := Multiset.nodup_iff_count_le_one.1 Q.nodup z
  omega

private lemma no_two_plus_two_pair_eq_four {N : ℕ} {A : Finset (ZMod N)} (hv : IsValidMod A)
    {y1 y2 : ZMod N} (hy1 : y1 ∈ A) (hy2 : y2 ∈ A) {Q : Finset (ZMod N)}
    (hQ : Q ∈ A.powersetCard 4) :
    2 * y1 + 2 * y2 ≠ ∑ x ∈ Q, x := by
  intro heq
  rw [Finset.mem_powersetCard] at hQ
  let M : Multiset (ZMod N) := y1 ::ₘ y1 ::ₘ y2 ::ₘ y2 ::ₘ 0
  have hMmem : ∀ x ∈ M, x ∈ A := by
    intro x hx; simp [M] at hx; rcases hx with rfl | rfl <;> assumption
  have hmeq := multiset_eq_of_valid hv M hMmem Q hQ.1 (by simp [M, hQ.2])
    (by simp [M]; linear_combination heq)
  have hcnt := congrArg (Multiset.count y1) hmeq
  have h2 : 2 ≤ M.count y1 := by simp [M]
  have h1 : Q.val.count y1 ≤ 1 := Multiset.nodup_iff_count_le_one.1 Q.nodup y1
  omega

private lemma no_four_mul_eq_four {N : ℕ} {A : Finset (ZMod N)} (hv : IsValidMod A)
    {z : ZMod N} (hz : z ∈ A) {Q : Finset (ZMod N)} (hQ : Q ∈ A.powersetCard 4) :
    4 * z ≠ ∑ x ∈ Q, x := by
  have := no_two_plus_two_pair_eq_four hv hz hz hQ
  intro h; exact this (by linear_combination h)

/-- If two pairs of 2-subsets of `A` have equal 4-sums and one side is disjoint, then the other
side is also disjoint and the two 4-unions coincide. -/
private lemma four_sum_eq_of_disjoint {N : ℕ} {A : Finset (ZMod N)} (hv : IsValidMod A)
    {P1 Q2 Q1 P2 : Finset (ZMod N)}
    (hP1 : P1 ∈ A.powersetCard 2) (hQ2 : Q2 ∈ A.powersetCard 2)
    (hQ1 : Q1 ∈ A.powersetCard 2) (hP2 : P2 ∈ A.powersetCard 2)
    (hdj : Disjoint P1 Q2)
    (hsum : ∑ x ∈ P1, x + ∑ x ∈ Q2, x = ∑ x ∈ Q1, x + ∑ x ∈ P2, x) :
    Disjoint Q1 P2 ∧ P1 ∪ Q2 = Q1 ∪ P2 := by
  classical
  rw [Finset.mem_powersetCard] at hP1 hQ2 hQ1 hP2
  let U := P1 ∪ Q2
  have hUsub : U ⊆ A := Finset.union_subset hP1.1 hQ2.1
  have hUcard : #U = 4 := by rw [Finset.card_union_of_disjoint hdj, hP1.2, hQ2.2]
  have hUsum : ∑ x ∈ U, x = ∑ x ∈ P1, x + ∑ x ∈ Q2, x := Finset.sum_union hdj
  let M : Multiset (ZMod N) := Q1.val + P2.val
  have hMmem : ∀ x ∈ M, x ∈ A := by
    intro x hx; rw [Multiset.mem_add] at hx
    rcases hx with hx | hx
    · exact hQ1.1 hx
    · exact hP2.1 hx
  have hmeq := multiset_eq_of_valid hv M hMmem U hUsub
    (by simp [M, hQ1.2, hP2.2, hUcard])
    (by simp [M, hUsum, hsum])
  have hnd : M.Nodup := hmeq ▸ U.nodup
  have hdj2 : Disjoint Q1 P2 := by
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    have hcnt := Multiset.nodup_iff_count_le_one.1 hnd x
    have h1 : 1 ≤ Q1.val.count x := Multiset.count_pos.2 hx1
    have h2 : 1 ≤ P2.val.count x := Multiset.count_pos.2 hx2
    have ha : M.count x = Q1.val.count x + P2.val.count x := Multiset.count_add x Q1.val P2.val
    omega
  refine ⟨hdj2, ?_⟩
  ext x
  have h1 : x ∈ U ↔ x ∈ U.val := Iff.rfl
  rw [h1, ← hmeq, Multiset.mem_add, Finset.mem_union]
  rfl

private lemma self_multiset_repr {N : ℕ} (A : Finset (ZMod N)) :
    ∀ x ∈ A, ∃ P : Multiset (ZMod N), (∀ a ∈ P, a ∈ A) ∧ P.card = 1 ∧ P.sum = x := by
  intro x hx
  exact ⟨{x}, fun a ha => by rw [Multiset.mem_singleton.1 ha]; exact hx, by simp, by simp⟩

private lemma add_multiset_repr {N : ℕ} {A X Y : Finset (ZMod N)} {k1 k2 : ℕ}
    (hX : ∀ x ∈ X, ∃ P : Multiset (ZMod N), (∀ a ∈ P, a ∈ A) ∧ P.card = k1 ∧ P.sum = x)
    (hY : ∀ y ∈ Y, ∃ Q : Multiset (ZMod N), (∀ a ∈ Q, a ∈ A) ∧ Q.card = k2 ∧ Q.sum = y) :
    ∀ z ∈ X + Y, ∃ R : Multiset (ZMod N), (∀ a ∈ R, a ∈ A) ∧ R.card = k1 + k2 ∧ R.sum = z := by
  intro z hz
  rcases Finset.mem_add.1 hz with ⟨x, hx, y, hy, rfl⟩
  rcases hX x hx with ⟨P, hP, hPc, hPs⟩
  rcases hY y hy with ⟨Q, hQ, hQc, hQs⟩
  refine ⟨P + Q, ?_, by rw [Multiset.card_add, hPc, hQc], by rw [Multiset.sum_add, hPs, hQs]⟩
  intro a ha
  rw [Multiset.mem_add] at ha
  rcases ha with ha | ha
  · exact hP a ha
  · exact hQ a ha

private lemma complement_inter_le {N : ℕ} (hN : 0 < N) {A X Y : Finset (ZMod N)}
    (hv : IsValidMod A) {k1 k2 : ℕ} (hk : k1 + k2 = #A)
    (hX : ∀ x ∈ X, ∃ P : Multiset (ZMod N), (∀ a ∈ P, a ∈ A) ∧ P.card = k1 ∧ P.sum = x)
    (hY : ∀ y ∈ Y, ∃ Q : Multiset (ZMod N), (∀ a ∈ Q, a ∈ A) ∧ Q.card = k2 ∧ Q.sum = y) :
    #X + #Y ≤ N + (#A).choose k1 := by
  classical
  have : NeZero N := ⟨by omega⟩
  let S := ∑ a ∈ A, a
  let Y' := Y.image (fun y => S - y)
  have hY'card : #Y' = #Y :=
    Finset.card_image_of_injective Y (fun a b hab => by linear_combination -hab)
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

end Core

section UPairFour

private lemma pair_cross_properties {N : ℕ} {A : Finset (ZMod N)} (hv : IsValidMod A)
    (hinj2 : Set.InjOn (fun x => 2 * x) (A : Set (ZMod N)))
    {d : ZMod N} {P1 Q1 P2 Q2 : Finset (ZMod N)}
    (hP1 : P1 ∈ A.powersetCard 2) (hQ1 : Q1 ∈ A.powersetCard 2)
    (hP2 : P2 ∈ A.powersetCard 2) (hQ2 : Q2 ∈ A.powersetCard 2)
    (hdj1 : Disjoint P1 Q1) (hdj2 : Disjoint P2 Q2)
    (hs1 : ∑ x ∈ Q1, x - ∑ x ∈ P1, x = d)
    (hs2 : ∑ x ∈ Q2, x - ∑ x ∈ P2, x = d)
    (hne : (P1, Q1) ≠ (P2, Q2)) :
    P1 ≠ P2 ∧ Q1 ≠ Q2 ∧ ¬ Disjoint P1 Q2 ∧ ¬ Disjoint Q1 P2 ∧
    (Disjoint P1 P2 ∨ Disjoint Q1 Q2) := by
  classical
  have hP12 : P1 ≠ P2 := by
    intro h; subst h
    have hq : ∑ x ∈ Q1, x = ∑ x ∈ Q2, x := by linear_combination hs1 - hs2
    exact hne (Prod.ext rfl (subset_sum_inj hv 2 hQ1 hQ2 hq))
  have hQ12 : Q1 ≠ Q2 := by
    intro h; subst h
    have hp : ∑ x ∈ P1, x = ∑ x ∈ P2, x := by linear_combination hs2 - hs1
    exact hne (Prod.ext (subset_sum_inj hv 2 hP1 hP2 hp) rfl)
  have h4sum : ∑ x ∈ P1, x + ∑ x ∈ Q2, x = ∑ x ∈ Q1, x + ∑ x ∈ P2, x := by
    linear_combination hs2 - hs1
  have hcross1 : ¬ Disjoint P1 Q2 := by
    intro hd
    have ⟨_, heq⟩ := four_sum_eq_of_disjoint hv hP1 hQ2 hQ1 hP2 hd h4sum
    have hsub : P1 ⊆ P2 := by
      intro x hx
      have hxU : x ∈ Q1 ∪ P2 := heq ▸ Finset.mem_union_left Q2 hx
      rcases Finset.mem_union.1 hxU with hxq | hxp
      · exact absurd hxq (Finset.disjoint_left.1 hdj1 hx)
      · exact hxp
    have hpeq := Finset.eq_of_subset_of_card_le hsub
      (by rw [(Finset.mem_powersetCard.1 hP1).2, (Finset.mem_powersetCard.1 hP2).2])
    exact hP12 hpeq
  have hcross2 : ¬ Disjoint Q1 P2 := by
    intro hd
    have ⟨_, heq⟩ := four_sum_eq_of_disjoint hv hQ1 hP2 hP1 hQ2 hd h4sum.symm
    have hsub : Q1 ⊆ Q2 := by
      intro x hx
      have hxU : x ∈ P1 ∪ Q2 := heq ▸ Finset.mem_union_left P2 hx
      rcases Finset.mem_union.1 hxU with hxp | hxq
      · exact absurd hx (Finset.disjoint_left.1 hdj1 hxp)
      · exact hxq
    have hqeq := Finset.eq_of_subset_of_card_le hsub
      (by rw [(Finset.mem_powersetCard.1 hQ1).2, (Finset.mem_powersetCard.1 hQ2).2])
    exact hQ12 hqeq
  have hnoswap : Disjoint P1 P2 ∨ Disjoint Q1 Q2 := by
    by_contra h
    push Not at h
    rcases Finset.not_disjoint_iff.1 h.1 with ⟨a, ha1, ha2⟩
    rcases Finset.not_disjoint_iff.1 h.2 with ⟨u, hu1, hu2⟩
    obtain ⟨b, hba, hP1eq⟩ := pair_eq_of_mem_of_card_two (Finset.mem_powersetCard.1 hP1).2 ha1
    obtain ⟨c, hca, hP2eq⟩ := pair_eq_of_mem_of_card_two (Finset.mem_powersetCard.1 hP2).2 ha2
    obtain ⟨v, hvu, hQ1eq⟩ := pair_eq_of_mem_of_card_two (Finset.mem_powersetCard.1 hQ1).2 hu1
    obtain ⟨w, hwu, hQ2eq⟩ := pair_eq_of_mem_of_card_two (Finset.mem_powersetCard.1 hQ2).2 hu2
    have hcv : c = v := by
      rcases Finset.not_disjoint_iff.1 hcross2 with ⟨x, hxQ1, hxP2⟩
      rw [hQ1eq] at hxQ1; rw [hP2eq] at hxP2
      simp only [Finset.mem_insert, Finset.mem_singleton] at hxQ1 hxP2
      rcases hxQ1 with rfl | rfl
      · exact absurd (by rw [hP2eq]; simpa using hxP2) (Finset.disjoint_right.1 hdj2 hu2)
      · rcases hxP2 with rfl | rfl
        · exact absurd ha1 (Finset.disjoint_right.1 hdj1 (by rw [hQ1eq]; simp))
        · rfl
    have hbw : b = w := by
      rcases Finset.not_disjoint_iff.1 hcross1 with ⟨x, hxP1, hxQ2⟩
      rw [hP1eq] at hxP1; rw [hQ2eq] at hxQ2
      simp only [Finset.mem_insert, Finset.mem_singleton] at hxP1 hxQ2
      rcases hxP1 with rfl | rfl
      · exact absurd (by rw [hQ2eq]; simpa using hxQ2) (Finset.disjoint_left.1 hdj2 ha2)
      · rcases hxQ2 with rfl | rfl
        · exact absurd hu1 (Finset.disjoint_left.1 hdj1 (by rw [hP1eq]; simp))
        · rfl
    rw [hP1eq, hQ1eq, Finset.sum_pair hba.symm, Finset.sum_pair hvu.symm] at hs1
    rw [hP2eq, hQ2eq, Finset.sum_pair hca.symm, Finset.sum_pair hwu.symm] at hs2
    subst hcv; subst hbw
    have hbA : b ∈ A := (Finset.mem_powersetCard.1 hP1).1 (by rw [hP1eq]; simp)
    have hcA : c ∈ A := (Finset.mem_powersetCard.1 hP2).1 (by rw [hP2eq]; simp)
    have hbc : b = c := hinj2 hbA hcA (by linear_combination hs2 - hs1)
    subst hbc
    exact Finset.disjoint_left.1 hdj1 (show b ∈ P1 by rw [hP1eq]; simp) (by rw [hQ1eq]; simp)
  exact ⟨hP12, hQ12, hcross1, hcross2, hnoswap⟩

/-- If `2 * d = 0` and `d ≠ 0`, at most 2 ordered disjoint 2-subset pairs have difference `d`
(a single unordered pair `{P, Q}` and its reverse `(Q, P)`). -/
private lemma u_pair_le_two_of_two_mul_zero {N : ℕ} {A : Finset (ZMod N)} (hv : IsValidMod A)
    (hinj2 : Set.InjOn (fun x => 2 * x) (A : Set (ZMod N)))
    {d : ZMod N} (h2d : 2 * d = 0)
    (S : Finset (Finset (ZMod N) × Finset (ZMod N)))
    (hS : ∀ p ∈ S, p.1 ∈ A.powersetCard 2 ∧ p.2 ∈ A.powersetCard 2 ∧
      Disjoint p.1 p.2 ∧ ∑ x ∈ p.2, x - ∑ x ∈ p.1, x = d) :
    #S ≤ 2 := by
  classical
  by_cases hempty : S = ∅
  · simp [hempty]
  obtain ⟨p0, hp0⟩ := Finset.nonempty_iff_ne_empty.2 hempty
  have hsub : S ⊆ {p0, (p0.2, p0.1)} := by
    intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton]
    by_contra hneither
    push Not at hneither
    have h0 := hS p0 hp0
    have h1 := hS p hp
    have hci := pair_cross_properties hv hinj2 h0.1 h0.2.1 h1.1 h1.2.1 h0.2.2.1 h1.2.2.1
      h0.2.2.2 h1.2.2.2 hneither.1.symm
    have hsum_same : ∑ x ∈ p0.1, x + ∑ x ∈ p.1, x = ∑ x ∈ p0.2, x + ∑ x ∈ p.2, x := by
      linear_combination -h0.2.2.2 - h1.2.2.2 - h2d
    have hndP : ¬ Disjoint p0.1 p.1 := by
      intro hd
      have ⟨_, heq⟩ := four_sum_eq_of_disjoint hv h0.1 h1.1 h0.2.1 h1.2.1 hd hsum_same
      have hsub1 : p0.1 ⊆ p.2 := by
        intro x hx
        have hxU : x ∈ p0.2 ∪ p.2 := heq ▸ Finset.mem_union_left p.1 hx
        rcases Finset.mem_union.1 hxU with hxq | hxp
        · exact absurd hxq (Finset.disjoint_left.1 h0.2.2.1 hx)
        · exact hxp
      have heq1 : p0.1 = p.2 := Finset.eq_of_subset_of_card_le hsub1
        (by rw [(Finset.mem_powersetCard.1 h0.1).2, (Finset.mem_powersetCard.1 h1.2.1).2])
      have hsum2 : ∑ x ∈ p.1, x = ∑ x ∈ p0.2, x := by
        rw [← heq1] at hsum_same; linear_combination hsum_same
      have heq2 : p.1 = p0.2 := subset_sum_inj hv 2 h1.1 h0.2.1 hsum2
      exact hneither.2 (Prod.ext heq2 heq1.symm)
    have hndQ : ¬ Disjoint p0.2 p.2 := by
      intro hd
      have ⟨_, heq⟩ := four_sum_eq_of_disjoint hv h0.2.1 h1.2.1 h0.1 h1.1 hd hsum_same.symm
      have hsub1 : p0.2 ⊆ p.1 := by
        intro x hx
        have hxU : x ∈ p0.1 ∪ p.1 := heq ▸ Finset.mem_union_left p.2 hx
        rcases Finset.mem_union.1 hxU with hxp | hxq
        · exact absurd hx (Finset.disjoint_left.1 h0.2.2.1 hxp)
        · exact hxq
      have heq1 : p0.2 = p.1 := Finset.eq_of_subset_of_card_le hsub1
        (by rw [(Finset.mem_powersetCard.1 h0.2.1).2, (Finset.mem_powersetCard.1 h1.1).2])
      have hsum2 : ∑ x ∈ p.2, x = ∑ x ∈ p0.1, x := by
        rw [← heq1] at hsum_same; linear_combination -hsum_same
      have heq2 : p.2 = p0.1 := subset_sum_inj hv 2 h1.2.1 h0.1 hsum2
      exact hneither.2 (Prod.ext heq1.symm heq2)
    rcases hci.2.2.2.2 with hdP | hdQ
    · exact hndP hdP
    · exact hndQ hdQ
  calc #S ≤ #({p0, (p0.2, p0.1)} : Finset _) := Finset.card_le_card hsub
    _ ≤ 2 := Finset.card_le_two

/-- Unconditional 4-pair bound for antipodal-free valid sets (no odd-modulus assumption!). -/
private lemma u_pair_le_four {N : ℕ} {A : Finset (ZMod N)} (hv : IsValidMod A)
    (hinj2 : Set.InjOn (fun x => 2 * x) (A : Set (ZMod N)))
    {d : ZMod N}
    (S : Finset (Finset (ZMod N) × Finset (ZMod N)))
    (hS : ∀ p ∈ S, p.1 ∈ A.powersetCard 2 ∧ p.2 ∈ A.powersetCard 2 ∧
      Disjoint p.1 p.2 ∧ ∑ x ∈ p.2, x - ∑ x ∈ p.1, x = d) :
    #S ≤ 4 := by
  classical
  by_cases h2d : 2 * d = 0
  · exact le_trans (u_pair_le_two_of_two_mul_zero hv hinj2 h2d S hS) (by decide)
  by_contra hgt
  have h5 : 5 ≤ #S := by omega
  obtain ⟨p0, hp0⟩ := Finset.card_pos.1 (by omega : 0 < #S)
  have h0 := hS p0 hp0
  obtain ⟨a, ha0⟩ := Finset.card_pos.1 (by rw [(Finset.mem_powersetCard.1 h0.1).2]; omega)
  obtain ⟨b, hba, hP0eq⟩ := pair_eq_of_mem_of_card_two (Finset.mem_powersetCard.1 h0.1).2 ha0
  obtain ⟨u, hu0⟩ := Finset.card_pos.1 (by rw [(Finset.mem_powersetCard.1 h0.2.1).2]; omega)
  obtain ⟨v, hvu, hQ0eq⟩ := pair_eq_of_mem_of_card_two (Finset.mem_powersetCard.1 h0.2.1).2 hu0
  have haA : a ∈ A := (Finset.mem_powersetCard.1 h0.1).1 ha0
  have hbA : b ∈ A := (Finset.mem_powersetCard.1 h0.1).1 (by rw [hP0eq]; simp)
  have huA : u ∈ A := (Finset.mem_powersetCard.1 h0.2.1).1 hu0
  have hvA : v ∈ A := (Finset.mem_powersetCard.1 h0.2.1).1 (by rw [hQ0eq]; simp)
  have hau : a ≠ u := fun h => Finset.disjoint_left.1 h0.2.2.1 ha0 (h ▸ hu0)
  have hav : a ≠ v := fun h => Finset.disjoint_left.1 h0.2.2.1 ha0 (by rw [h, hQ0eq]; simp)
  have hbu : b ≠ u := fun h => Finset.disjoint_left.1 h0.2.2.1 (by rw [hP0eq]; simp) (h ▸ hu0)
  have hbv : b ≠ v := fun h => Finset.disjoint_left.1 h0.2.2.1 (show b ∈ p0.1 by rw [hP0eq]; simp) (by rw [h, hQ0eq]; simp)
  let S' := S.erase p0
  have hS'card : 4 ≤ #S' := by rw [Finset.card_erase_of_mem hp0]; omega
  let SA := S'.filter fun p => ¬ Disjoint p.1 p0.1
  let SB := S'.filter fun p => Disjoint p.1 p0.1 ∧ ¬ Disjoint p.2 p0.2
  let SC := S'.filter fun p => Disjoint p.1 p0.1 ∧ Disjoint p.2 p0.2
  have hS'part : #SA + #SB + #SC = #S' := by
    have h1 := Finset.card_filter_add_card_filter_not (s := S') (fun p => ¬ Disjoint p.1 p0.1)
    have h2 := Finset.card_filter_add_card_filter_not
      (s := S'.filter fun p => Disjoint p.1 p0.1) (fun p => ¬ Disjoint p.2 p0.2)
    have e1 : (S'.filter fun p => ¬ ¬ Disjoint p.1 p0.1) = S'.filter fun p => Disjoint p.1 p0.1 :=
      Finset.filter_congr fun _ _ => not_not
    have e2 : ((S'.filter fun p => Disjoint p.1 p0.1).filter fun p => ¬ Disjoint p.2 p0.2) = SB := by
      ext p; simp [SB, and_assoc]
    have e3 : ((S'.filter fun p => Disjoint p.1 p0.1).filter fun p => ¬ ¬ Disjoint p.2 p0.2) = SC := by
      ext p; simp [SC, and_assoc]
    change #SA + #(S'.filter fun p => ¬ ¬ Disjoint p.1 p0.1) = #S' at h1
    rw [e1] at h1; rw [e2, e3] at h2; omega
  -- Helper: every p ∈ S' has cross-intersections with p0 and cannot equal (p0.2, p0.1)
  have hci0 : ∀ p ∈ S', p.1 ≠ p0.1 ∧ p.2 ≠ p0.2 ∧ ¬ Disjoint p0.1 p.2 ∧ ¬ Disjoint p0.2 p.1 ∧
      (Disjoint p0.1 p.1 ∨ Disjoint p0.2 p.2) := by
    intro p hp
    have hne : p0 ≠ p := (Finset.mem_erase.1 hp).1.symm
    have h1 := hS p (Finset.mem_erase.1 hp).2
    have h := pair_cross_properties hv hinj2 h0.1 h0.2.1 h1.1 h1.2.1 h0.2.2.1 h1.2.2.1
      h0.2.2.2 h1.2.2.2 hne
    exact ⟨h.1.symm, h.2.1.symm, h.2.2.1, h.2.2.2.1, h.2.2.2.2⟩
  -- Shape of p ∈ SA: p.1 = {ap, up} (ap ∈ P0, up ∈ Q0), p.2 = {bp, xp} (bp ∈ P0 \ {ap}, xp ∉ P0 ∪ Q0)
  have hSA_shape : ∀ p ∈ SA,
      ∃ ap bp up xp, (ap = a ∧ bp = b ∨ ap = b ∧ bp = a) ∧ (up = u ∨ up = v) ∧
        xp ∉ p0.1 ∧ xp ∉ p0.2 ∧ p.1 = {ap, up} ∧ p.2 = {bp, xp} := by
    intro p hp
    have hpS' := (Finset.mem_filter.1 hp).1
    have hndP : ¬ Disjoint p.1 p0.1 := (Finset.mem_filter.1 hp).2
    have h1 := hS p (Finset.mem_erase.1 hpS').2
    have hc := hci0 p hpS'
    have hdjQ : Disjoint p.2 p0.2 := (hc.2.2.2.2.resolve_left (fun h => hndP h.symm)).symm
    rcases Finset.not_disjoint_iff.1 hndP with ⟨ap, hap1, hap0⟩
    rcases Finset.not_disjoint_iff.1 hc.2.2.2.1 with ⟨up, hup0, hup1⟩
    have hap_ne_up : ap ≠ up := fun h => Finset.disjoint_left.1 h0.2.2.1 hap0 (h ▸ hup0)
    have hp1eq : p.1 = {ap, up} := by
      symm
      apply Finset.eq_of_subset_of_card_le
      · intro x hx; simp at hx; rcases hx with rfl | rfl <;> assumption
      · rw [Finset.card_pair hap_ne_up, (Finset.mem_powersetCard.1 h1.1).2]
    rcases Finset.not_disjoint_iff.1 hc.2.2.1 with ⟨bp, hbp0, hbp2⟩
    have hbp_ne_ap : bp ≠ ap := fun h => Finset.disjoint_left.1 h1.2.2.1 hap1 (h ▸ hbp2)
    obtain ⟨xp, hxp_ne, hp2eq⟩ := pair_eq_of_mem_of_card_two (Finset.mem_powersetCard.1 h1.2.1).2 hbp2
    have hxpP0 : xp ∉ p0.1 := by
      rw [hP0eq]; simp only [Finset.mem_insert, Finset.mem_singleton]
      rw [hP0eq] at hap0 hbp0; simp only [Finset.mem_insert, Finset.mem_singleton] at hap0 hbp0
      rintro (rfl | rfl)
      · rcases hap0 with rfl | rfl
        · exact Finset.disjoint_left.1 h1.2.2.1 hap1 (by rw [hp2eq]; simp)
        · rcases hbp0 with rfl | rfl
          · exact hxp_ne rfl
          · exact hbp_ne_ap rfl
      · rcases hap0 with rfl | rfl
        · rcases hbp0 with rfl | rfl
          · exact hbp_ne_ap rfl
          · exact hxp_ne rfl
        · exact Finset.disjoint_left.1 h1.2.2.1 hap1 (by rw [hp2eq]; simp)
    have hxpQ0 : xp ∉ p0.2 := Finset.disjoint_left.1 hdjQ (by rw [hp2eq]; simp)
    refine ⟨ap, bp, up, xp, ?_, ?_, hxpP0, hxpQ0, hp1eq, hp2eq⟩
    · rw [hP0eq] at hap0 hbp0; simp only [Finset.mem_insert, Finset.mem_singleton] at hap0 hbp0
      rcases hap0 with rfl | rfl <;> rcases hbp0 with rfl | rfl
      · exact absurd rfl hbp_ne_ap
      · exact Or.inl ⟨rfl, rfl⟩
      · exact Or.inr ⟨rfl, rfl⟩
      · exact absurd rfl hbp_ne_ap
    · rw [hQ0eq] at hup0; simpa using hup0
  -- Shape of q ∈ SB: q.2 = {aq, uq} (aq ∈ P0, uq ∈ Q0), q.1 = {vq, yq} (vq ∈ Q0 \ {uq}, yq ∉ P0 ∪ Q0)
  have hSB_shape : ∀ q ∈ SB,
      ∃ aq uq vq yq, (aq = a ∨ aq = b) ∧ (uq = u ∧ vq = v ∨ uq = v ∧ vq = u) ∧
        yq ∉ p0.1 ∧ yq ∉ p0.2 ∧ q.1 = {vq, yq} ∧ q.2 = {aq, uq} := by
    intro q hq
    have hqS' := (Finset.mem_filter.1 hq).1
    have hdjP : Disjoint q.1 p0.1 := (Finset.mem_filter.1 hq).2.1
    have hndQ : ¬ Disjoint q.2 p0.2 := (Finset.mem_filter.1 hq).2.2
    have h1 := hS q (Finset.mem_erase.1 hqS').2
    have hc := hci0 q hqS'
    rcases Finset.not_disjoint_iff.1 hc.2.2.1 with ⟨aq, haq0, haq2⟩
    rcases Finset.not_disjoint_iff.1 hndQ with ⟨uq, huq2, huq0⟩
    have haq_ne_uq : aq ≠ uq := fun h => Finset.disjoint_left.1 h0.2.2.1 haq0 (h ▸ huq0)
    have hq2eq : q.2 = {aq, uq} := by
      symm
      apply Finset.eq_of_subset_of_card_le
      · intro x hx; simp at hx; rcases hx with rfl | rfl <;> assumption
      · rw [Finset.card_pair haq_ne_uq, (Finset.mem_powersetCard.1 h1.2.1).2]
    rcases Finset.not_disjoint_iff.1 hc.2.2.2.1 with ⟨vq, hvq0, hvq1⟩
    have hvq_ne_uq : vq ≠ uq := fun h => Finset.disjoint_right.1 h1.2.2.1 huq2 (h ▸ hvq1)
    obtain ⟨yq, hyq_ne, hq1eq⟩ := pair_eq_of_mem_of_card_two (Finset.mem_powersetCard.1 h1.1).2 hvq1
    have hyqQ0 : yq ∉ p0.2 := by
      rw [hQ0eq]; simp only [Finset.mem_insert, Finset.mem_singleton]
      rw [hQ0eq] at huq0 hvq0; simp only [Finset.mem_insert, Finset.mem_singleton] at huq0 hvq0
      rintro (rfl | rfl)
      · rcases huq0 with rfl | rfl
        · exact Finset.disjoint_right.1 h1.2.2.1 huq2 (by rw [hq1eq]; simp)
        · rcases hvq0 with rfl | rfl
          · exact hyq_ne rfl
          · exact hvq_ne_uq rfl
      · rcases huq0 with rfl | rfl
        · rcases hvq0 with rfl | rfl
          · exact hvq_ne_uq rfl
          · exact hyq_ne rfl
        · exact Finset.disjoint_right.1 h1.2.2.1 huq2 (by rw [hq1eq]; simp)
    have hyqP0 : yq ∉ p0.1 := Finset.disjoint_left.1 hdjP (by rw [hq1eq]; simp)
    refine ⟨aq, uq, vq, yq, ?_, ?_, hyqP0, hyqQ0, hq1eq, hq2eq⟩
    · rw [hP0eq] at haq0; simpa using haq0
    · rw [hQ0eq] at huq0 hvq0; simp only [Finset.mem_insert, Finset.mem_singleton] at huq0 hvq0
      rcases huq0 with rfl | rfl <;> rcases hvq0 with rfl | rfl
      · exact absurd rfl hvq_ne_uq
      · exact Or.inl ⟨rfl, rfl⟩
      · exact Or.inr ⟨rfl, rfl⟩
      · exact absurd rfl hvq_ne_uq
  -- #SA ≤ 2: at most one with a ∈ p.1 and at most one with b ∈ p.1
  have hSA_uniq : ∀ p1 ∈ SA, ∀ p2 ∈ SA, p1 ≠ p2 → (a ∈ p1.1 ∧ b ∈ p2.1) ∨ (b ∈ p1.1 ∧ a ∈ p2.1) := by
    intro p1 hp1 p2 hp2 hne
    obtain ⟨a1, b1, u1, x1, hab1, _, _, _, hp11, hp12⟩ := hSA_shape p1 hp1
    obtain ⟨a2, b2, u2, x2, hab2, _, _, _, hp21, hp22⟩ := hSA_shape p2 hp2
    have h1 := hS p1 (Finset.mem_erase.1 (Finset.mem_filter.1 hp1).1).2
    have h2 := hS p2 (Finset.mem_erase.1 (Finset.mem_filter.1 hp2).1).2
    have hci := pair_cross_properties hv hinj2 h1.1 h1.2.1 h2.1 h2.2.1 h1.2.2.1 h2.2.2.1
      h1.2.2.2 h2.2.2.2 hne
    rcases hab1 with ⟨ha1, hb1⟩ | ⟨ha1, hb1⟩ <;> rcases hab2 with ⟨ha2, hb2⟩ | ⟨ha2, hb2⟩
    · rw [ha1] at hp11; rw [hb1] at hp12; rw [ha2] at hp21; rw [hb2] at hp22
      exfalso; rcases hci.2.2.2.2 with hd | hd
      · exact Finset.disjoint_left.1 hd (show a ∈ p1.1 by rw [hp11]; simp) (by rw [hp21]; simp)
      · exact Finset.disjoint_left.1 hd (show b ∈ p1.2 by rw [hp12]; simp) (by rw [hp22]; simp)
    · rw [ha1] at hp11; rw [ha2] at hp21
      exact Or.inl ⟨by rw [hp11]; simp, by rw [hp21]; simp⟩
    · rw [ha1] at hp11; rw [ha2] at hp21
      exact Or.inr ⟨by rw [hp11]; simp, by rw [hp21]; simp⟩
    · rw [ha1] at hp11; rw [hb1] at hp12; rw [ha2] at hp21; rw [hb2] at hp22
      exfalso; rcases hci.2.2.2.2 with hd | hd
      · exact Finset.disjoint_left.1 hd (show b ∈ p1.1 by rw [hp11]; simp) (by rw [hp21]; simp)
      · exact Finset.disjoint_left.1 hd (show a ∈ p1.2 by rw [hp12]; simp) (by rw [hp22]; simp)
  have hSA_le2 : #SA ≤ 2 := by
    by_contra h
    obtain ⟨p1, hp1, p2, hp2, h12⟩ := Finset.one_lt_card.1 (by omega : 1 < #SA)
    obtain ⟨p3, hp3⟩ := Finset.card_pos.1 (by
      have : #((SA.erase p1).erase p2) = #SA - 2 := by
        rw [Finset.card_erase_of_mem (Finset.mem_erase.2 ⟨h12.symm, hp2⟩),
          Finset.card_erase_of_mem hp1]; omega
      omega : 0 < #((SA.erase p1).erase p2))
    have h32 : p3 ≠ p2 := (Finset.mem_erase.1 hp3).1
    have h31 : p3 ≠ p1 := (Finset.mem_erase.1 (Finset.mem_erase.1 hp3).2).1
    have hp3S : p3 ∈ SA := (Finset.mem_erase.1 (Finset.mem_erase.1 hp3).2).2
    have h12' := hSA_uniq p1 hp1 p2 hp2 h12
    have h13' := hSA_uniq p1 hp1 p3 hp3S h31.symm
    have h23' := hSA_uniq p2 hp2 p3 hp3S h32.symm
    obtain ⟨a1, b1, _, _, hab1, _, _, _, hp11, _⟩ := hSA_shape p1 hp1
    obtain ⟨a2, b2, _, _, hab2, _, _, _, hp21, _⟩ := hSA_shape p2 hp2
    obtain ⟨a3, b3, _, _, hab3, _, _, _, hp31, _⟩ := hSA_shape p3 hp3S
    have hnotab : ∀ p ∈ SA, ¬ (a ∈ p.1 ∧ b ∈ p.1) := by
      intro p hp ⟨ha, hb⟩
      obtain ⟨ap, bp, up, _, habp, hup, _, _, hp1', _⟩ := hSA_shape p hp
      rw [hp1'] at ha hb; simp only [Finset.mem_insert, Finset.mem_singleton] at ha hb
      rcases habp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases hup with rfl | rfl
      · rcases hb with h | h; exact hba h; exact hbu h
      · rcases hb with h | h; exact hba h; exact hbv h
      · rcases ha with h | h; exact hba h.symm; exact hau h
      · rcases ha with h | h; exact hba h.symm; exact hav h
    rcases h12' with ⟨h1a, h2b⟩ | ⟨h1b, h2a⟩
    · rcases h13' with ⟨_, h3b⟩ | ⟨h1b, _⟩
      · rcases h23' with ⟨h2a, _⟩ | ⟨_, h3a⟩
        · exact hnotab p2 hp2 ⟨h2a, h2b⟩
        · exact hnotab p3 hp3S ⟨h3a, h3b⟩
      · exact hnotab p1 hp1 ⟨h1a, h1b⟩
    · rcases h13' with ⟨h1a, _⟩ | ⟨_, h3a⟩
      · exact hnotab p1 hp1 ⟨h1a, h1b⟩
      · rcases h23' with ⟨_, h3b⟩ | ⟨h2b, _⟩
        · exact hnotab p3 hp3S ⟨h3a, h3b⟩
        · exact hnotab p2 hp2 ⟨h2a, h2b⟩
  -- #SB ≤ 2: exact mirror of #SA ≤ 2
  have hSB_uniq : ∀ q1 ∈ SB, ∀ q2 ∈ SB, q1 ≠ q2 → (u ∈ q1.2 ∧ v ∈ q2.2) ∨ (v ∈ q1.2 ∧ u ∈ q2.2) := by
    intro q1 hq1 q2 hq2 hne
    obtain ⟨a1, u1, v1, y1, _, huv1, _, _, hq11, hq12⟩ := hSB_shape q1 hq1
    obtain ⟨a2, u2, v2, y2, _, huv2, _, _, hq21, hq22⟩ := hSB_shape q2 hq2
    have h1 := hS q1 (Finset.mem_erase.1 (Finset.mem_filter.1 hq1).1).2
    have h2 := hS q2 (Finset.mem_erase.1 (Finset.mem_filter.1 hq2).1).2
    have hci := pair_cross_properties hv hinj2 h1.1 h1.2.1 h2.1 h2.2.1 h1.2.2.1 h2.2.2.1
      h1.2.2.2 h2.2.2.2 hne
    rcases huv1 with ⟨hu1, hv1⟩ | ⟨hu1, hv1⟩ <;> rcases huv2 with ⟨hu2, hv2⟩ | ⟨hu2, hv2⟩
    · rw [hv1] at hq11; rw [hu1] at hq12; rw [hv2] at hq21; rw [hu2] at hq22
      exfalso; rcases hci.2.2.2.2 with hd | hd
      · exact Finset.disjoint_left.1 hd (show v ∈ q1.1 by rw [hq11]; simp) (by rw [hq21]; simp)
      · exact Finset.disjoint_left.1 hd (show u ∈ q1.2 by rw [hq12]; simp) (by rw [hq22]; simp)
    · rw [hu1] at hq12; rw [hu2] at hq22
      exact Or.inl ⟨by rw [hq12]; simp, by rw [hq22]; simp⟩
    · rw [hu1] at hq12; rw [hu2] at hq22
      exact Or.inr ⟨by rw [hq12]; simp, by rw [hq22]; simp⟩
    · rw [hv1] at hq11; rw [hu1] at hq12; rw [hv2] at hq21; rw [hu2] at hq22
      exfalso; rcases hci.2.2.2.2 with hd | hd
      · exact Finset.disjoint_left.1 hd (show u ∈ q1.1 by rw [hq11]; simp) (by rw [hq21]; simp)
      · exact Finset.disjoint_left.1 hd (show v ∈ q1.2 by rw [hq12]; simp) (by rw [hq22]; simp)
  have hSB_le2 : #SB ≤ 2 := by
    by_contra h
    obtain ⟨q1, hq1, q2, hq2, h12⟩ := Finset.one_lt_card.1 (by omega : 1 < #SB)
    obtain ⟨q3, hq3⟩ := Finset.card_pos.1 (by
      have : #((SB.erase q1).erase q2) = #SB - 2 := by
        rw [Finset.card_erase_of_mem (Finset.mem_erase.2 ⟨h12.symm, hq2⟩),
          Finset.card_erase_of_mem hq1]; omega
      omega : 0 < #((SB.erase q1).erase q2))
    have h32 : q3 ≠ q2 := (Finset.mem_erase.1 hq3).1
    have h31 : q3 ≠ q1 := (Finset.mem_erase.1 (Finset.mem_erase.1 hq3).2).1
    have hq3S : q3 ∈ SB := (Finset.mem_erase.1 (Finset.mem_erase.1 hq3).2).2
    have h12' := hSB_uniq q1 hq1 q2 hq2 h12
    have h13' := hSB_uniq q1 hq1 q3 hq3S h31.symm
    have h23' := hSB_uniq q2 hq2 q3 hq3S h32.symm
    have hnotuv : ∀ q ∈ SB, ¬ (u ∈ q.2 ∧ v ∈ q.2) := by
      intro q hq ⟨hu, hvv⟩
      obtain ⟨aq, uq, _, _, haq, huvq, _, _, _, hq2'⟩ := hSB_shape q hq
      rw [hq2'] at hu hvv; simp only [Finset.mem_insert, Finset.mem_singleton] at hu hvv
      rcases huvq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases haq with rfl | rfl
      · rcases hvv with h | h; exact hav h.symm; exact hvu h
      · rcases hvv with h | h; exact hbv h.symm; exact hvu h
      · rcases hu with h | h; exact hau h.symm; exact hvu h.symm
      · rcases hu with h | h; exact hbu h.symm; exact hvu h.symm
    rcases h12' with ⟨h1u, h2v⟩ | ⟨h1v, h2u⟩
    · rcases h13' with ⟨_, h3v⟩ | ⟨h1v, _⟩
      · rcases h23' with ⟨h2u, _⟩ | ⟨_, h3u⟩
        · exact hnotuv q2 hq2 ⟨h2u, h2v⟩
        · exact hnotuv q3 hq3S ⟨h3u, h3v⟩
      · exact hnotuv q1 hq1 ⟨h1u, h1v⟩
    · rcases h13' with ⟨h1u, _⟩ | ⟨_, h3u⟩
      · exact hnotuv q1 hq1 ⟨h1u, h1v⟩
      · rcases h23' with ⟨_, h3v⟩ | ⟨h2v, _⟩
        · exact hnotuv q3 hq3S ⟨h3u, h3v⟩
        · exact hnotuv q2 hq2 ⟨h2u, h2v⟩
  -- Shape of two distinct elements in SC: forces unique outside elements swapped!
  have hSC_pair : ∀ c1 ∈ SC, ∀ c2 ∈ SC, c1 ≠ c2 →
      ∃ u1 a1 u2 a2 z1 z2, u1 ∈ p0.2 ∧ u2 ∈ p0.2 ∧ a1 ∈ p0.1 ∧ a2 ∈ p0.1 ∧
        z1 ∉ p0.1 ∧ z1 ∉ p0.2 ∧ z2 ∉ p0.1 ∧ z2 ∉ p0.2 ∧ z1 ≠ z2 ∧
        c1.1 = {u1, z1} ∧ c1.2 = {a1, z2} ∧ c2.1 = {u2, z2} ∧ c2.2 = {a2, z1} := by
    intro c1 hc1 c2 hc2 h12
    have hc1S' := (Finset.mem_filter.1 hc1).1
    have hc2S' := (Finset.mem_filter.1 hc2).1
    have hdj1P : Disjoint c1.1 p0.1 := (Finset.mem_filter.1 hc1).2.1
    have hdj1Q : Disjoint c1.2 p0.2 := (Finset.mem_filter.1 hc1).2.2
    have hdj2P : Disjoint c2.1 p0.1 := (Finset.mem_filter.1 hc2).2.1
    have hdj2Q : Disjoint c2.2 p0.2 := (Finset.mem_filter.1 hc2).2.2
    have h1 := hS c1 (Finset.mem_erase.1 hc1S').2
    have h2 := hS c2 (Finset.mem_erase.1 hc2S').2
    have hci12 := pair_cross_properties hv hinj2 h1.1 h1.2.1 h2.1 h2.2.1 h1.2.2.1 h2.2.2.1
      h1.2.2.2 h2.2.2.2 h12
    rcases Finset.not_disjoint_iff.1 (hci0 c1 hc1S').2.2.2.1 with ⟨u1, hu10, hu1c⟩
    rcases Finset.not_disjoint_iff.1 (hci0 c1 hc1S').2.2.1 with ⟨a1, ha10, ha1c⟩
    rcases Finset.not_disjoint_iff.1 (hci0 c2 hc2S').2.2.2.1 with ⟨u2, hu20, hu2c⟩
    rcases Finset.not_disjoint_iff.1 (hci0 c2 hc2S').2.2.1 with ⟨a2, ha20, ha2c⟩
    rcases Finset.not_disjoint_iff.1 hci12.2.2.1 with ⟨z1, hz1c1, hz1c2⟩
    rcases Finset.not_disjoint_iff.1 hci12.2.2.2.1 with ⟨z2, hz2c1, hz2c2⟩
    have hz1P : z1 ∉ p0.1 := Finset.disjoint_left.1 hdj1P hz1c1
    have hz1Q : z1 ∉ p0.2 := Finset.disjoint_left.1 hdj2Q hz1c2
    have hz2P : z2 ∉ p0.1 := Finset.disjoint_left.1 hdj2P hz2c2
    have hz2Q : z2 ∉ p0.2 := Finset.disjoint_left.1 hdj1Q hz2c1
    have hz12 : z1 ≠ z2 := fun h => Finset.disjoint_left.1 h1.2.2.1 hz1c1 (h ▸ hz2c1)
    have mk2 : ∀ {P : Finset (ZMod N)} {x y : ZMod N}, #P = 2 → x ∈ P → y ∈ P → x ≠ y → P = {x, y} := by
      intro P x y hP hx hy hxy
      symm; apply Finset.eq_of_subset_of_card_le
      · intro t ht; simp at ht; rcases ht with rfl | rfl <;> assumption
      · rw [Finset.card_pair hxy, hP]
    refine ⟨u1, a1, u2, a2, z1, z2, hu10, hu20, ha10, ha20, hz1P, hz1Q, hz2P, hz2Q, hz12, ?_, ?_, ?_, ?_⟩
    · exact mk2 (Finset.mem_powersetCard.1 h1.1).2 hu1c hz1c1 (fun h => hz1Q (h ▸ hu10))
    · exact mk2 (Finset.mem_powersetCard.1 h1.2.1).2 ha1c hz2c1 (fun h => hz2P (h ▸ ha10))
    · exact mk2 (Finset.mem_powersetCard.1 h2.1).2 hu2c hz2c2 (fun h => hz2Q (h ▸ hu20))
    · exact mk2 (Finset.mem_powersetCard.1 h2.2.1).2 ha2c hz1c2 (fun h => hz1P (h ▸ ha20))
  -- #SC ≤ 2
  have hSC_le2 : #SC ≤ 2 := by
    by_contra h
    obtain ⟨c1, hc1, c2, hc2, h12⟩ := Finset.one_lt_card.1 (by omega : 1 < #SC)
    obtain ⟨c3, hc3⟩ := Finset.card_pos.1 (by
      have : #((SC.erase c1).erase c2) = #SC - 2 := by
        rw [Finset.card_erase_of_mem (Finset.mem_erase.2 ⟨h12.symm, hc2⟩),
          Finset.card_erase_of_mem hc1]; omega
      omega : 0 < #((SC.erase c1).erase c2))
    have h32 : c3 ≠ c2 := (Finset.mem_erase.1 hc3).1
    have h31 : c3 ≠ c1 := (Finset.mem_erase.1 (Finset.mem_erase.1 hc3).2).1
    have hc3S : c3 ∈ SC := (Finset.mem_erase.1 (Finset.mem_erase.1 hc3).2).2
    obtain ⟨u1, a1, u2, a2, z1, z2, hu1, hu2, ha1, ha2, hz1P, hz1Q, hz2P, hz2Q, hz12,
      hc11, hc12, hc21, hc22⟩ := hSC_pair c1 hc1 c2 hc2 h12
    have h1 := hS c1 (Finset.mem_erase.1 (Finset.mem_filter.1 hc1).1).2
    have h2 := hS c2 (Finset.mem_erase.1 (Finset.mem_filter.1 hc2).1).2
    have h3 := hS c3 (Finset.mem_erase.1 (Finset.mem_filter.1 hc3S).1).2
    have hdj3P : Disjoint c3.1 p0.1 := (Finset.mem_filter.1 hc3S).2.1
    have hdj3Q : Disjoint c3.2 p0.2 := (Finset.mem_filter.1 hc3S).2.2
    have hci13 := pair_cross_properties hv hinj2 h1.1 h1.2.1 h3.1 h3.2.1 h1.2.2.1 h3.2.2.1
      h1.2.2.2 h3.2.2.2 h31.symm
    have hci23 := pair_cross_properties hv hinj2 h2.1 h2.2.1 h3.1 h3.2.1 h2.2.2.1 h3.2.2.1
      h2.2.2.2 h3.2.2.2 h32.symm
    -- z1 ∈ c3.2 (from ¬ Disjoint c1.1 c3.2) and z2 ∈ c3.1 (from ¬ Disjoint c1.2 c3.1)
    have hz1_c32 : z1 ∈ c3.2 := by
      rcases Finset.not_disjoint_iff.1 hci13.2.2.1 with ⟨x, hx1, hx3⟩
      rw [hc11] at hx1; simp at hx1
      rcases hx1 with rfl | rfl
      · exact absurd hu1 (Finset.disjoint_left.1 hdj3Q hx3)
      · exact hx3
    have hz2_c32 : z2 ∈ c3.2 := by
      rcases Finset.not_disjoint_iff.1 hci23.2.2.1 with ⟨x, hx2, hx3⟩
      rw [hc21] at hx2; simp at hx2
      rcases hx2 with rfl | rfl
      · exact absurd hu2 (Finset.disjoint_left.1 hdj3Q hx3)
      · exact hx3
    have hz2_c31 : z2 ∈ c3.1 := by
      rcases Finset.not_disjoint_iff.1 hci13.2.2.2.1 with ⟨x, hx1, hx3⟩
      rw [hc12] at hx1; simp at hx1
      rcases hx1 with rfl | rfl
      · exact absurd ha1 (Finset.disjoint_left.1 hdj3P hx3)
      · exact hx3
    exact Finset.disjoint_left.1 h3.2.2.1 hz2_c31 hz2_c32
  -- #SC ≥ 2 → #SA = 0
  have hSC2_noSA : 2 ≤ #SC → #SA = 0 := by
    intro hsc2
    by_contra hne0
    obtain ⟨c1, hc1, c2, hc2, h12⟩ := Finset.one_lt_card.1 (by omega : 1 < #SC)
    obtain ⟨p, hp⟩ := Finset.card_pos.1 (by omega : 0 < #SA)
    obtain ⟨u1, a1, u2, a2, z1, z2, hu1, hu2, _, _, _, _, _, _, hz12,
      hc11, _, hc21, _⟩ := hSC_pair c1 hc1 c2 hc2 h12
    obtain ⟨ap, bp, up, xp, habp, _, _, hxpQ, _, hp2eq⟩ := hSA_shape p hp
    have hbp0 : bp ∈ p0.1 := by
      rw [hP0eq]; rcases habp with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> simp
    have h1 := hS c1 (Finset.mem_erase.1 (Finset.mem_filter.1 hc1).1).2
    have h2 := hS c2 (Finset.mem_erase.1 (Finset.mem_filter.1 hc2).1).2
    have hpS := hS p (Finset.mem_erase.1 (Finset.mem_filter.1 hp).1).2
    have hne1' : c1 ≠ p := by
      intro h; subst h; exact (Finset.mem_filter.1 hp).2 (Finset.mem_filter.1 hc1).2.1
    have hne2' : c2 ≠ p := by
      intro h; subst h; exact (Finset.mem_filter.1 hp).2 (Finset.mem_filter.1 hc2).2.1
    have hci1p := pair_cross_properties hv hinj2 h1.1 h1.2.1 hpS.1 hpS.2.1 h1.2.2.1 hpS.2.2.1
      h1.2.2.2 hpS.2.2.2 hne1'
    have hci2p := pair_cross_properties hv hinj2 h2.1 h2.2.1 hpS.1 hpS.2.1 h2.2.2.1 hpS.2.2.1
      h2.2.2.2 hpS.2.2.2 hne2'
    have hxz1 : xp = z1 := by
      rcases Finset.not_disjoint_iff.1 hci1p.2.2.1 with ⟨x, hx1, hxp⟩
      rw [hc11] at hx1; rw [hp2eq] at hxp; simp at hx1 hxp
      rcases hx1 with rfl | rfl
      · rcases hxp with rfl | rfl
        · exact absurd hu1 (Finset.disjoint_left.1 h0.2.2.1 hbp0)
        · exact absurd hu1 hxpQ
      · rcases hxp with rfl | rfl
        · exact absurd hbp0 (Finset.disjoint_left.1 (Finset.mem_filter.1 hc1).2.1 (by rw [hc11]; simp))
        · exact rfl
    have hxz2 : xp = z2 := by
      rcases Finset.not_disjoint_iff.1 hci2p.2.2.1 with ⟨x, hx2, hxp⟩
      rw [hc21] at hx2; rw [hp2eq] at hxp; simp at hx2 hxp
      rcases hx2 with rfl | rfl
      · rcases hxp with rfl | rfl
        · exact absurd hu2 (Finset.disjoint_left.1 h0.2.2.1 hbp0)
        · exact absurd hu2 hxpQ
      · rcases hxp with rfl | rfl
        · exact absurd hbp0 (Finset.disjoint_left.1 (Finset.mem_filter.1 hc2).2.1 (by rw [hc21]; simp))
        · exact rfl
    exact hz12 (hxz1.symm.trans hxz2)
  -- #SC ≥ 2 → #SB = 0
  have hSC2_noSB : 2 ≤ #SC → #SB = 0 := by
    intro hsc2
    by_contra hne0
    obtain ⟨c1, hc1, c2, hc2, h12⟩ := Finset.one_lt_card.1 (by omega : 1 < #SC)
    obtain ⟨q, hq⟩ := Finset.card_pos.1 (by omega : 0 < #SB)
    obtain ⟨_, a1, _, a2, z1, z2, _, _, ha1, ha2, _, _, _, _, hz12,
      _, hc12, _, hc22⟩ := hSC_pair c1 hc1 c2 hc2 h12
    obtain ⟨_, _, vq, yq, _, huvq, hyqP, _, hq1eq, _⟩ := hSB_shape q hq
    have hvq0 : vq ∈ p0.2 := by
      rw [hQ0eq]; rcases huvq with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> simp
    have h1 := hS c1 (Finset.mem_erase.1 (Finset.mem_filter.1 hc1).1).2
    have h2 := hS c2 (Finset.mem_erase.1 (Finset.mem_filter.1 hc2).1).2
    have hqS := hS q (Finset.mem_erase.1 (Finset.mem_filter.1 hq).1).2
    have hne1' : c1 ≠ q := by
      intro h; subst h; exact (Finset.mem_filter.1 hq).2.2 (Finset.mem_filter.1 hc1).2.2
    have hne2' : c2 ≠ q := by
      intro h; subst h; exact (Finset.mem_filter.1 hq).2.2 (Finset.mem_filter.1 hc2).2.2
    have hci1q := pair_cross_properties hv hinj2 h1.1 h1.2.1 hqS.1 hqS.2.1 h1.2.2.1 hqS.2.2.1
      h1.2.2.2 hqS.2.2.2 hne1'
    have hci2q := pair_cross_properties hv hinj2 h2.1 h2.2.1 hqS.1 hqS.2.1 h2.2.2.1 hqS.2.2.1
      h2.2.2.2 hqS.2.2.2 hne2'
    have hyz2 : yq = z2 := by
      rcases Finset.not_disjoint_iff.1 hci1q.2.2.2.1 with ⟨x, hx1, hxq⟩
      rw [hc12] at hx1; rw [hq1eq] at hxq; simp at hx1 hxq
      rcases hx1 with rfl | rfl
      · rcases hxq with rfl | rfl
        · exact absurd hvq0 (Finset.disjoint_left.1 h0.2.2.1 ha1)
        · exact absurd ha1 hyqP
      · rcases hxq with rfl | rfl
        · exact absurd hvq0 (Finset.disjoint_left.1 (Finset.mem_filter.1 hc1).2.2 (by rw [hc12]; simp))
        · exact rfl
    have hyz1 : yq = z1 := by
      rcases Finset.not_disjoint_iff.1 hci2q.2.2.2.1 with ⟨x, hx2, hxq⟩
      rw [hc22] at hx2; rw [hq1eq] at hxq; simp at hx2 hxq
      rcases hx2 with rfl | rfl
      · rcases hxq with rfl | rfl
        · exact absurd hvq0 (Finset.disjoint_left.1 h0.2.2.1 ha2)
        · exact absurd ha2 hyqP
      · rcases hxq with rfl | rfl
        · exact absurd hvq0 (Finset.disjoint_left.1 (Finset.mem_filter.1 hc2).2.2 (by rw [hc22]; simp))
        · exact rfl
    exact hz12 (hyz1.symm.trans hyz2)
  -- Since #SA + #SB + #SC ≥ 4, #SA ≤ 2, #SB ≤ 2, #SC ≤ 2, and #SC ≥ 2 → #SA=#SB=0:
  -- We MUST have #SC ≤ 1, AND (#SA = 2 ∧ #SB = 2) ∨ (#SA = 2 ∧ #SB = 1 ∧ #SC = 1) ∨ (#SA = 1 ∧ #SB = 2 ∧ #SC = 1)!
  have hSC_le1 : #SC ≤ 1 := by
    by_contra h
    have hA0 := hSC2_noSA (by omega)
    have hB0 := hSC2_noSB (by omega)
    omega
  -- Common structural consequence of #SA = 2 ∧ #SB ≥ 1:
  have hSA2_SB1_kills : #SA = 2 → 1 ≤ #SB → #SB = 1 ∧ #SC = 0 := by
    intro hSA2 hSB1
    obtain ⟨p1, hp1, p2, hp2, h12⟩ := Finset.one_lt_card.1 (by omega : 1 < #SA)
    -- Swap p1, p2 if needed so a ∈ p1.1 and b ∈ p2.1
    obtain ⟨pa, hpa, pb, hpb, hab_ne, ha_pa, hb_pb⟩ :
        ∃ pa ∈ SA, ∃ pb ∈ SA, pa ≠ pb ∧ a ∈ pa.1 ∧ b ∈ pb.1 := by
      rcases hSA_uniq p1 hp1 p2 hp2 h12 with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact ⟨p1, hp1, p2, hp2, h12, h1, h2⟩
      · exact ⟨p2, hp2, p1, hp1, h12.symm, h2, h1⟩
    obtain ⟨aa, ba, u1, x1, haba, hu1, hx1P, hx1Q, hpa1, hpa2⟩ := hSA_shape pa hpa
    obtain ⟨ab, bb, u2, x2, habb, hu2, hx2P, hx2Q, hpb1, hpb2⟩ := hSA_shape pb hpb
    have h_aa : aa = a ∧ ba = b := by
      rcases haba with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact ⟨rfl, rfl⟩
      · rw [hpa1] at ha_pa; simp at ha_pa
        rcases ha_pa with h | h
        · exact absurd h.symm hba
        · rcases hu1 with rfl | rfl
          · exact absurd h hau
          · exact absurd h hav
    have h_ab : ab = b ∧ bb = a := by
      rcases habb with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · rw [hpb1] at hb_pb; simp at hb_pb
        rcases hb_pb with h | h
        · exact absurd h hba
        · rcases hu2 with rfl | rfl
          · exact absurd h hbu
          · exact absurd h hbv
      · exact ⟨rfl, rfl⟩
    rw [h_aa.1] at hpa1; rw [h_aa.2] at hpa2
    rw [h_ab.1] at hpb1; rw [h_ab.2] at hpb2
    have hpaS := hS pa (Finset.mem_erase.1 (Finset.mem_filter.1 hpa).1).2
    have hpbS := hS pb (Finset.mem_erase.1 (Finset.mem_filter.1 hpb).1).2
    -- Any q ∈ SB forces yq = x1 = x2!
    have hq_forces : ∀ q ∈ SB, ∃ aq uq vq, q.1 = {vq, x1} ∧ q.2 = {aq, uq} ∧
        ((aq = a ∧ uq = u2 ∧ vq = u1) ∨ (aq = b ∧ uq = u1 ∧ vq = u2)) := by
      intro q hq
      obtain ⟨aq, uq, vq, yq, haq, huvq, hyqP, hyqQ, hq1, hq2⟩ := hSB_shape q hq
      have hqS := hS q (Finset.mem_erase.1 (Finset.mem_filter.1 hq).1).2
      have hne_qa : pa ≠ q := by
        intro h; subst h; exact (Finset.mem_filter.1 hpa).2 (Finset.mem_filter.1 hq).2.1
      have hne_qb : pb ≠ q := by
        intro h; subst h; exact (Finset.mem_filter.1 hpb).2 (Finset.mem_filter.1 hq).2.1
      have hci_aq := pair_cross_properties hv hinj2 hpaS.1 hpaS.2.1 hqS.1 hqS.2.1 hpaS.2.2.1 hqS.2.2.1
        hpaS.2.2.2 hqS.2.2.2 hne_qa
      have hci_bq := pair_cross_properties hv hinj2 hpbS.1 hpbS.2.1 hqS.1 hqS.2.1 hpbS.2.2.1 hqS.2.2.1
        hpbS.2.2.2 hqS.2.2.2 hne_qb
      have hyx1 : yq = x1 := by
        rcases Finset.not_disjoint_iff.1 hci_aq.2.2.2.1 with ⟨x, hxp, hxq⟩
        rw [hpa2] at hxp; rw [hq1] at hxq; simp at hxp hxq
        rcases hxp with rfl | rfl
        · rcases hxq with rfl | rfl
          · rcases huvq with ⟨_, rfl⟩ | ⟨_, rfl⟩
            · exact absurd rfl hbv
            · exact absurd rfl hbu
          · exact absurd (by rw [hP0eq]; simp) hyqP
        · rcases hxq with rfl | rfl
          · rcases huvq with ⟨_, rfl⟩ | ⟨_, rfl⟩
            · exact absurd (by rw [hQ0eq]; simp) hx1Q
            · exact absurd (by rw [hQ0eq]; simp) hx1Q
          · exact rfl
      have hyx2 : yq = x2 := by
        rcases Finset.not_disjoint_iff.1 hci_bq.2.2.2.1 with ⟨x, hxp, hxq⟩
        rw [hpb2] at hxp; rw [hq1] at hxq; simp at hxp hxq
        rcases hxp with rfl | rfl
        · rcases hxq with rfl | rfl
          · rcases huvq with ⟨_, rfl⟩ | ⟨_, rfl⟩
            · exact absurd rfl hav
            · exact absurd rfl hau
          · exact absurd (by rw [hP0eq]; simp) hyqP
        · rcases hxq with rfl | rfl
          · rcases huvq with ⟨_, rfl⟩ | ⟨_, rfl⟩
            · exact absurd (by rw [hQ0eq]; simp) hx2Q
            · exact absurd (by rw [hQ0eq]; simp) hx2Q
          · exact rfl
      have hx12 : x1 = x2 := hyx1.symm.trans hyx2
      have hu12 : u1 ≠ u2 := by
        have hci_ab := pair_cross_properties hv hinj2 hpaS.1 hpaS.2.1 hpbS.1 hpbS.2.1 hpaS.2.2.1 hpbS.2.2.1
          hpaS.2.2.2 hpbS.2.2.2 hab_ne
        have hdj_p1 : Disjoint pa.1 pb.1 := hci_ab.2.2.2.2.resolve_right (fun hd =>
          Finset.disjoint_left.1 hd (show x1 ∈ pa.2 by rw [hpa2]; simp) (by rw [hpb2, ← hx12]; simp))
        intro h; exact Finset.disjoint_left.1 hdj_p1 (show u1 ∈ pa.1 by rw [hpa1]; simp) (by rw [hpb1, ← h]; simp)
      refine ⟨aq, uq, vq, by rw [← hyx1]; exact hq1, hq2, ?_⟩
      rcases haq with rfl | rfl
      · left
        have huq2 : uq = u2 := by
          rcases Finset.not_disjoint_iff.1 hci_bq.2.2.1 with ⟨x, hxp, hxq⟩
          rw [hpb1] at hxp; rw [hq2] at hxq; simp at hxp hxq
          rcases hxp with rfl | rfl
          · rcases hxq with rfl | rfl
            · exact absurd rfl hba
            · rcases huvq with ⟨rfl, _⟩ | ⟨rfl, _⟩
              · exact absurd rfl hbu
              · exact absurd rfl hbv
          · rcases hxq with rfl | rfl
            · rcases hu2 with rfl | rfl
              · exact absurd rfl hau.symm
              · exact absurd rfl hav.symm
            · exact rfl
        have hvq1 : vq = u1 := by
          rcases hu1 with rfl | rfl <;> rcases hu2 with rfl | rfl <;>
          rcases huvq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> first | rfl | exact absurd rfl hu12 | exact absurd huq2 hvu | exact absurd huq2 hvu.symm
        exact ⟨rfl, huq2, hvq1⟩
      · right
        have huq1 : uq = u1 := by
          rcases Finset.not_disjoint_iff.1 hci_aq.2.2.1 with ⟨x, hxp, hxq⟩
          rw [hpa1] at hxp; rw [hq2] at hxq; simp at hxp hxq
          rcases hxp with rfl | rfl
          · rcases hxq with rfl | rfl
            · exact absurd rfl hba.symm
            · rcases huvq with ⟨rfl, _⟩ | ⟨rfl, _⟩
              · exact absurd rfl hau
              · exact absurd rfl hav
          · rcases hxq with rfl | rfl
            · rcases hu1 with rfl | rfl
              · exact absurd rfl hbu.symm
              · exact absurd rfl hbv.symm
            · exact rfl
        have hvq2 : vq = u2 := by
          rcases hu1 with rfl | rfl <;> rcases hu2 with rfl | rfl <;>
          rcases huvq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> first | rfl | exact absurd rfl hu12 | exact absurd huq1 hvu | exact absurd huq1 hvu.symm
        exact ⟨rfl, huq1, hvq2⟩
    -- Obtain x1 = x2 and u1 ≠ u2 from the one q0 ∈ SB
    obtain ⟨q0, hq0⟩ := Finset.card_pos.1 (by omega : 0 < #SB)
    obtain ⟨_, _, _, _, _, hq0case⟩ := hq_forces q0 hq0
    have hx12 : x1 = x2 := by
      obtain ⟨_, _, _, yq, _, huvq, hyqP, _, hq1, _⟩ := hSB_shape q0 hq0
      have hqS := hS q0 (Finset.mem_erase.1 (Finset.mem_filter.1 hq0).1).2
      have hne_qa : pa ≠ q0 := fun h => (Finset.mem_filter.1 hpa).2 (h ▸ (Finset.mem_filter.1 hq0).2.1)
      have hne_qb : pb ≠ q0 := fun h => (Finset.mem_filter.1 hpb).2 (h ▸ (Finset.mem_filter.1 hq0).2.1)
      have hci_aq := pair_cross_properties hv hinj2 hpaS.1 hpaS.2.1 hqS.1 hqS.2.1 hpaS.2.2.1 hqS.2.2.1
        hpaS.2.2.2 hqS.2.2.2 hne_qa
      have hci_bq := pair_cross_properties hv hinj2 hpbS.1 hpbS.2.1 hqS.1 hqS.2.1 hpbS.2.2.1 hqS.2.2.1
        hpbS.2.2.2 hqS.2.2.2 hne_qb
      have hyx1 : yq = x1 := by
        rcases Finset.not_disjoint_iff.1 hci_aq.2.2.2.1 with ⟨x, hxp, hxq⟩
        rw [hpa2] at hxp; rw [hq1] at hxq; simp at hxp hxq
        rcases hxp with rfl | rfl
        · rcases hxq with rfl | rfl
          · rcases huvq with ⟨_, rfl⟩ | ⟨_, rfl⟩; exact absurd rfl hbv; exact absurd rfl hbu
          · exact absurd (by rw [hP0eq]; simp) hyqP
        · rcases hxq with rfl | rfl
          · rcases huvq with ⟨_, rfl⟩ | ⟨_, rfl⟩
            · exact absurd (by rw [hQ0eq]; simp) hx1Q
            · exact absurd (by rw [hQ0eq]; simp) hx1Q
          · exact rfl
      have hyx2 : yq = x2 := by
        rcases Finset.not_disjoint_iff.1 hci_bq.2.2.2.1 with ⟨x, hxp, hxq⟩
        rw [hpb2] at hxp; rw [hq1] at hxq; simp at hxp hxq
        rcases hxp with rfl | rfl
        · rcases hxq with rfl | rfl
          · rcases huvq with ⟨_, rfl⟩ | ⟨_, rfl⟩; exact absurd rfl hav; exact absurd rfl hau
          · exact absurd (by rw [hP0eq]; simp) hyqP
        · rcases hxq with rfl | rfl
          · rcases huvq with ⟨_, rfl⟩ | ⟨_, rfl⟩
            · exact absurd (by rw [hQ0eq]; simp) hx2Q
            · exact absurd (by rw [hQ0eq]; simp) hx2Q
          · exact rfl
      exact hyx1.symm.trans hyx2
    subst hx12
    have hu12 : u1 ≠ u2 := by
      have hci_ab := pair_cross_properties hv hinj2 hpaS.1 hpaS.2.1 hpbS.1 hpbS.2.1 hpaS.2.2.1 hpbS.2.2.1
        hpaS.2.2.2 hpbS.2.2.2 hab_ne
      have hdj_p1 : Disjoint pa.1 pb.1 := hci_ab.2.2.2.2.resolve_right (fun hd =>
        Finset.disjoint_left.1 hd (show x1 ∈ pa.2 by rw [hpa2]; simp) (by rw [hpb2]; simp))
      intro h; exact Finset.disjoint_left.1 hdj_p1 (show u1 ∈ pa.1 by rw [hpa1]; simp) (by rw [hpb1, ← h]; simp)
    -- Show #SB = 1 (if #SB = 2, then a + b + u1 + u2 = 4 * x1, contradicting no_four_mul_eq_four!)
    have hSB_eq1 : #SB = 1 := by
      by_contra hne1
      obtain ⟨q1, hq1, q2, hq2, hq12⟩ := Finset.one_lt_card.1 (by omega : 1 < #SB)
      obtain ⟨a1, uq1, vq1, hq11, hq12', hcase1⟩ := hq_forces q1 hq1
      obtain ⟨a2, uq2, vq2, hq21, hq22', hcase2⟩ := hq_forces q2 hq2
      have hq1S := hS q1 (Finset.mem_erase.1 (Finset.mem_filter.1 hq1).1).2
      have hq2S := hS q2 (Finset.mem_erase.1 (Finset.mem_filter.1 hq2).1).2
      rcases hcase1 with ⟨ha1, huq1, hvq1⟩ | ⟨ha1, huq1, hvq1⟩ <;>
      rcases hcase2 with ⟨ha2, huq2, hvq2⟩ | ⟨ha2, huq2, hvq2⟩
      · rw [hvq1] at hq11; rw [ha1, huq1] at hq12'; rw [hvq2] at hq21; rw [ha2, huq2] at hq22'
        exact hq12 (Prod.ext (hq11.trans hq21.symm) (hq12'.trans hq22'.symm))
      · rw [hvq1] at hq11; rw [ha1, huq1] at hq12'; rw [hvq2] at hq21; rw [ha2, huq2] at hq22'
        have hsum_pa := hpaS.2.2.2
        have hsum_pb := hpbS.2.2.2
        have hsum_q1 := hq1S.2.2.2
        have hsum_q2 := hq2S.2.2.2
        have hau1 : a ≠ u1 := by rcases hu1 with rfl | rfl; exact hau; exact hav
        have hbu2 : b ≠ u2 := by rcases hu2 with rfl | rfl; exact hbu; exact hbv
        have hau2 : a ≠ u2 := by rcases hu2 with rfl | rfl; exact hau; exact hav
        have hbu1 : b ≠ u1 := by rcases hu1 with rfl | rfl; exact hbu; exact hbv
        have hbx1 : b ≠ x1 := fun h => hx1P (by rw [hP0eq, ← h]; simp)
        have hax1 : a ≠ x1 := fun h => hx1P (by rw [hP0eq, ← h]; simp)
        have hu1x1 : u1 ≠ x1 := fun h => hx1Q (by rw [hQ0eq, ← h]; rcases hu1 with rfl | rfl <;> simp)
        have hu2x1 : u2 ≠ x1 := fun h => hx1Q (by rw [hQ0eq, ← h]; rcases hu2 with rfl | rfl <;> simp)
        rw [hpa1, hpa2, Finset.sum_pair hau1, Finset.sum_pair hbx1] at hsum_pa
        rw [hpb1, hpb2, Finset.sum_pair hbu2, Finset.sum_pair hax1] at hsum_pb
        rw [hq11, hq12', Finset.sum_pair hu1x1, Finset.sum_pair hau2] at hsum_q1
        rw [hq21, hq22', Finset.sum_pair hu2x1, Finset.sum_pair hbu1] at hsum_q2
        have h4x : 4 * x1 = ∑ x ∈ p0.1 ∪ p0.2, x := by
          have hQ0' : p0.2 = {u1, u2} := by
            rw [hQ0eq]; rcases hu1 with rfl | rfl <;> rcases hu2 with rfl | rfl
            · exact absurd rfl hu12
            · rfl
            · rw [Finset.pair_comm]
            · exact absurd rfl hu12
          rw [Finset.sum_union h0.2.2.1, hP0eq, hQ0', Finset.sum_pair hba.symm, Finset.sum_pair hu12]
          linear_combination hsum_pa + hsum_pb - hsum_q1 - hsum_q2
        have hx1A : x1 ∈ A := (Finset.mem_powersetCard.1 hpaS.2.1).1 (by rw [hpa2]; simp)
        have hU4 : p0.1 ∪ p0.2 ∈ A.powersetCard 4 := by
          rw [Finset.mem_powersetCard]
          exact ⟨Finset.union_subset (Finset.mem_powersetCard.1 h0.1).1 (Finset.mem_powersetCard.1 h0.2.1).1,
            by rw [Finset.card_union_of_disjoint h0.2.2.1, (Finset.mem_powersetCard.1 h0.1).2,
              (Finset.mem_powersetCard.1 h0.2.1).2]⟩
        exact no_four_mul_eq_four hv hx1A hU4 h4x
      · rw [hvq1] at hq11; rw [ha1, huq1] at hq12'; rw [hvq2] at hq21; rw [ha2, huq2] at hq22'
        have hsum_pa := hpaS.2.2.2
        have hsum_pb := hpbS.2.2.2
        have hsum_q1 := hq1S.2.2.2
        have hsum_q2 := hq2S.2.2.2
        have hau1 : a ≠ u1 := by rcases hu1 with rfl | rfl; exact hau; exact hav
        have hbu2 : b ≠ u2 := by rcases hu2 with rfl | rfl; exact hbu; exact hbv
        have hau2 : a ≠ u2 := by rcases hu2 with rfl | rfl; exact hau; exact hav
        have hbu1 : b ≠ u1 := by rcases hu1 with rfl | rfl; exact hbu; exact hbv
        have hbx1 : b ≠ x1 := fun h => hx1P (by rw [hP0eq, ← h]; simp)
        have hax1 : a ≠ x1 := fun h => hx1P (by rw [hP0eq, ← h]; simp)
        have hu1x1 : u1 ≠ x1 := fun h => hx1Q (by rw [hQ0eq, ← h]; rcases hu1 with rfl | rfl <;> simp)
        have hu2x1 : u2 ≠ x1 := fun h => hx1Q (by rw [hQ0eq, ← h]; rcases hu2 with rfl | rfl <;> simp)
        rw [hpa1, hpa2, Finset.sum_pair hau1, Finset.sum_pair hbx1] at hsum_pa
        rw [hpb1, hpb2, Finset.sum_pair hbu2, Finset.sum_pair hax1] at hsum_pb
        rw [hq11, hq12', Finset.sum_pair hu2x1, Finset.sum_pair hbu1] at hsum_q1
        rw [hq21, hq22', Finset.sum_pair hu1x1, Finset.sum_pair hau2] at hsum_q2
        have h4x : 4 * x1 = ∑ x ∈ p0.1 ∪ p0.2, x := by
          have hQ0' : p0.2 = {u1, u2} := by
            rw [hQ0eq]; rcases hu1 with rfl | rfl <;> rcases hu2 with rfl | rfl
            · exact absurd rfl hu12
            · rfl
            · rw [Finset.pair_comm]
            · exact absurd rfl hu12
          rw [Finset.sum_union h0.2.2.1, hP0eq, hQ0', Finset.sum_pair hba.symm, Finset.sum_pair hu12]
          linear_combination hsum_pa + hsum_pb - hsum_q1 - hsum_q2
        have hx1A : x1 ∈ A := (Finset.mem_powersetCard.1 hpaS.2.1).1 (by rw [hpa2]; simp)
        have hU4 : p0.1 ∪ p0.2 ∈ A.powersetCard 4 := by
          rw [Finset.mem_powersetCard]
          exact ⟨Finset.union_subset (Finset.mem_powersetCard.1 h0.1).1 (Finset.mem_powersetCard.1 h0.2.1).1,
            by rw [Finset.card_union_of_disjoint h0.2.2.1, (Finset.mem_powersetCard.1 h0.1).2,
              (Finset.mem_powersetCard.1 h0.2.1).2]⟩
        exact no_four_mul_eq_four hv hx1A hU4 h4x
      · rw [hvq1] at hq11; rw [ha1, huq1] at hq12'; rw [hvq2] at hq21; rw [ha2, huq2] at hq22'
        exact hq12 (Prod.ext (hq11.trans hq21.symm) (hq12'.trans hq22'.symm))
    -- Show #SC = 0
    have hSC_eq0 : #SC = 0 := by
      by_contra hne0
      obtain ⟨c, hc⟩ := Finset.card_pos.1 (by omega : 0 < #SC)
      have hcS' := (Finset.mem_filter.1 hc).1
      have hdjP : Disjoint c.1 p0.1 := (Finset.mem_filter.1 hc).2.1
      have hdjQ : Disjoint c.2 p0.2 := (Finset.mem_filter.1 hc).2.2
      have hcS := hS c (Finset.mem_erase.1 hcS').2
      have hne_ac : pa ≠ c := fun h => (Finset.mem_filter.1 hpa).2 (h ▸ hdjP)
      have hne_bc : pb ≠ c := fun h => (Finset.mem_filter.1 hpb).2 (h ▸ hdjP)
      have hci_ac := pair_cross_properties hv hinj2 hpaS.1 hpaS.2.1 hcS.1 hcS.2.1 hpaS.2.2.1 hcS.2.2.1
        hpaS.2.2.2 hcS.2.2.2 hne_ac
      have hci_bc := pair_cross_properties hv hinj2 hpbS.1 hpbS.2.1 hcS.1 hcS.2.1 hpbS.2.2.1 hcS.2.2.1
        hpbS.2.2.2 hcS.2.2.2 hne_bc
      have ha_c2 : a ∈ c.2 := by
        rcases Finset.not_disjoint_iff.1 hci_ac.2.2.1 with ⟨x, hxp, hxc⟩
        rw [hpa1] at hxp; simp at hxp
        rcases hxp with rfl | rfl
        · exact hxc
        · exact absurd (by rw [hQ0eq]; rcases hu1 with rfl | rfl <;> simp) (Finset.disjoint_left.1 hdjQ hxc)
      have hb_c2 : b ∈ c.2 := by
        rcases Finset.not_disjoint_iff.1 hci_bc.2.2.1 with ⟨x, hxp, hxc⟩
        rw [hpb1] at hxp; simp at hxp
        rcases hxp with rfl | rfl
        · exact hxc
        · exact absurd (by rw [hQ0eq]; rcases hu2 with rfl | rfl <;> simp) (Finset.disjoint_left.1 hdjQ hxc)
      have hc2eq : c.2 = {a, b} := by
        symm; apply Finset.eq_of_subset_of_card_le
        · intro x hx; simp at hx; rcases hx with rfl | rfl <;> assumption
        · rw [Finset.card_pair hba.symm, (Finset.mem_powersetCard.1 hcS.2.1).2]
      have hx1_c1 : x1 ∈ c.1 := by
        rcases Finset.not_disjoint_iff.1 hci_ac.2.2.2.1 with ⟨x, hxp, hxc⟩
        rw [hpa2] at hxp; simp at hxp
        rcases hxp with rfl | rfl
        · exact absurd (by rw [hP0eq]; simp) (Finset.disjoint_left.1 hdjP hxc)
        · exact hxc
      have hx1A : x1 ∈ A := (Finset.mem_powersetCard.1 hpaS.2.1).1 (by rw [hpa2]; simp)
      rcases Finset.not_disjoint_iff.1 (hci0 c hcS').2.2.2.1 with ⟨w, hw0, hwc1⟩
      have hQ0' : p0.2 = {u1, u2} := by
        rw [hQ0eq]; rcases hu1 with rfl | rfl <;> rcases hu2 with rfl | rfl
        · exact absurd rfl hu12
        · rfl
        · rw [Finset.pair_comm]
        · exact absurd rfl hu12
      rw [hQ0'] at hw0; simp at hw0
      rcases hw0 with hw1 | hw2
      · rw [hw1] at hwc1
        have hu1x1 : u1 ≠ x1 := fun h => hx1Q (by rw [hQ0', ← h]; simp)
        have hc1eq : c.1 = {u1, x1} := by
          symm; apply Finset.eq_of_subset_of_card_le
          · intro x hx; simp at hx; rcases hx with rfl | rfl <;> assumption
          · rw [Finset.card_pair hu1x1, (Finset.mem_powersetCard.1 hcS.1).2]
        have hsc := hcS.2.2.2
        have hsp := hpaS.2.2.2
        have hau1 : a ≠ u1 := by rcases hu1 with rfl | rfl; exact hau; exact hav
        have hbx1 : b ≠ x1 := fun h => hx1P (by rw [hP0eq, ← h]; simp)
        rw [hc1eq, hc2eq, Finset.sum_pair hu1x1, Finset.sum_pair hba.symm] at hsc
        rw [hpa1, hpa2, Finset.sum_pair hau1, Finset.sum_pair hbx1] at hsp
        have hax : a = x1 := hinj2 haA hx1A (by linear_combination hsc - hsp)
        exact hx1P (hax ▸ ha0)
      · rw [hw2] at hwc1
        have hu2x1 : u2 ≠ x1 := fun h => hx1Q (by rw [hQ0', ← h]; simp)
        have hc1eq : c.1 = {u2, x1} := by
          symm; apply Finset.eq_of_subset_of_card_le
          · intro x hx; simp at hx; rcases hx with rfl | rfl <;> assumption
          · rw [Finset.card_pair hu2x1, (Finset.mem_powersetCard.1 hcS.1).2]
        have hsc := hcS.2.2.2
        have hsp := hpbS.2.2.2
        have hbu2 : b ≠ u2 := by rcases hu2 with rfl | rfl; exact hbu; exact hbv
        have hax1 : a ≠ x1 := fun h => hx1P (by rw [hP0eq, ← h]; simp)
        rw [hc1eq, hc2eq, Finset.sum_pair hu2x1, Finset.sum_pair hba.symm] at hsc
        rw [hpb1, hpb2, Finset.sum_pair hbu2, Finset.sum_pair hax1] at hsp
        have hbx : b = x1 := hinj2 hbA hx1A (by linear_combination hsc - hsp)
        exact hx1P (by rw [hP0eq, ← hbx]; simp)
    exact ⟨hSB_eq1, hSC_eq0⟩
  -- Mirror: #SB = 2 ∧ #SA ≥ 1 → #SA = 1 ∧ #SC = 0
  have hSB2_SA1_kills : #SB = 2 → 1 ≤ #SA → #SA = 1 ∧ #SC = 0 := by
    intro hSB2 hSA1
    obtain ⟨q1, hq1, q2, hq2, h12⟩ := Finset.one_lt_card.1 (by omega : 1 < #SB)
    obtain ⟨qu, hqu, qv, hqv, huv_ne, hu_qu, hv_qv⟩ :
        ∃ qu ∈ SB, ∃ qv ∈ SB, qu ≠ qv ∧ u ∈ qu.2 ∧ v ∈ qv.2 := by
      rcases hSB_uniq q1 hq1 q2 hq2 h12 with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact ⟨q1, hq1, q2, hq2, h12, h1, h2⟩
      · exact ⟨q2, hq2, q1, hq1, h12.symm, h2, h1⟩
    obtain ⟨a1, uu, vu, y1, ha1, huvu, hy1P, hy1Q, hqu1, hqu2⟩ := hSB_shape qu hqu
    obtain ⟨a2, uv, vv, y2, ha2, huvv, hy2P, hy2Q, hqv1, hqv2⟩ := hSB_shape qv hqv
    have h_uu : uu = u ∧ vu = v := by
      rcases huvu with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact ⟨rfl, rfl⟩
      · rw [hqu2] at hu_qu; simp at hu_qu
        rcases hu_qu with h | h
        · rcases ha1 with rfl | rfl; exact absurd h.symm hau; exact absurd h.symm hbu
        · exact absurd h.symm hvu
    have h_uv : uv = v ∧ vv = u := by
      rcases huvv with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · rw [hqv2] at hv_qv; simp at hv_qv
        rcases hv_qv with h | h
        · rcases ha2 with rfl | rfl; exact absurd h.symm hav; exact absurd h.symm hbv
        · exact absurd h hvu
      · exact ⟨rfl, rfl⟩
    rw [h_uu.2] at hqu1; rw [h_uu.1] at hqu2
    rw [h_uv.2] at hqv1; rw [h_uv.1] at hqv2
    have hquS := hS qu (Finset.mem_erase.1 (Finset.mem_filter.1 hqu).1).2
    have hqvS := hS qv (Finset.mem_erase.1 (Finset.mem_filter.1 hqv).1).2
    obtain ⟨p0', hp0'⟩ := Finset.card_pos.1 (by omega : 0 < #SA)
    obtain ⟨ap, bp, up, xp, habp, hup, hxpP, hxpQ, hp1, hp2⟩ := hSA_shape p0' hp0'
    have hpS := hS p0' (Finset.mem_erase.1 (Finset.mem_filter.1 hp0').1).2
    have hne_up : qu ≠ p0' := fun h => (Finset.mem_filter.1 hp0').2 (h ▸ (Finset.mem_filter.1 hqu).2.1)
    have hne_vp : qv ≠ p0' := fun h => (Finset.mem_filter.1 hp0').2 (h ▸ (Finset.mem_filter.1 hqv).2.1)
    have hci_up := pair_cross_properties hv hinj2 hquS.1 hquS.2.1 hpS.1 hpS.2.1 hquS.2.2.1 hpS.2.2.1
      hquS.2.2.2 hpS.2.2.2 hne_up
    have hci_vp := pair_cross_properties hv hinj2 hqvS.1 hqvS.2.1 hpS.1 hpS.2.1 hqvS.2.2.1 hpS.2.2.1
      hqvS.2.2.2 hpS.2.2.2 hne_vp
    have hxy1 : xp = y1 := by
      rcases Finset.not_disjoint_iff.1 hci_up.2.2.1 with ⟨x, hxq, hxp⟩
      rw [hqu1] at hxq; rw [hp2] at hxp; simp at hxq hxp
      rcases hxq with rfl | rfl
      · rcases hxp with rfl | rfl
        · rcases habp with ⟨_, rfl⟩ | ⟨_, rfl⟩; exact absurd rfl hbv.symm; exact absurd rfl hav.symm
        · exact absurd (by rw [hQ0eq]; simp) hxpQ
      · rcases hxp with rfl | rfl
        · rcases habp with ⟨_, rfl⟩ | ⟨_, rfl⟩
          · exact absurd (by rw [hP0eq]; simp) hy1P
          · exact absurd (by rw [hP0eq]; simp) hy1P
        · exact rfl
    have hxy2 : xp = y2 := by
      rcases Finset.not_disjoint_iff.1 hci_vp.2.2.1 with ⟨x, hxq, hxp⟩
      rw [hqv1] at hxq; rw [hp2] at hxp; simp at hxq hxp
      rcases hxq with rfl | rfl
      · rcases hxp with rfl | rfl
        · rcases habp with ⟨_, rfl⟩ | ⟨_, rfl⟩; exact absurd rfl hbu.symm; exact absurd rfl hau.symm
        · exact absurd (by rw [hQ0eq]; simp) hxpQ
      · rcases hxp with rfl | rfl
        · rcases habp with ⟨_, rfl⟩ | ⟨_, rfl⟩
          · exact absurd (by rw [hP0eq]; simp) hy2P
          · exact absurd (by rw [hP0eq]; simp) hy2P
        · exact rfl
    have hy12 : y1 = y2 := hxy1.symm.trans hxy2
    subst hy12
    have ha12 : a1 ≠ a2 := by
      have hci_uv := pair_cross_properties hv hinj2 hquS.1 hquS.2.1 hqvS.1 hqvS.2.1 hquS.2.2.1 hqvS.2.2.1
        hquS.2.2.2 hqvS.2.2.2 huv_ne
      have hdj_q2 : Disjoint qu.2 qv.2 := hci_uv.2.2.2.2.resolve_left (fun hd =>
        Finset.disjoint_left.1 hd (show y1 ∈ qu.1 by rw [hqu1]; simp) (by rw [hqv1]; simp))
      intro h; exact Finset.disjoint_left.1 hdj_q2 (show a1 ∈ qu.2 by rw [hqu2]; simp) (by rw [hqv2, ← h]; simp)
    have hSA_eq1 : #SA = 1 := by
      by_contra hne1
      have hA2 : #SA = 2 := by omega
      exact absurd (hSA2_SB1_kills hA2 (by omega)).1 (by omega)
    have hSC_eq0 : #SC = 0 := by
      by_contra hne0
      obtain ⟨c, hc⟩ := Finset.card_pos.1 (by omega : 0 < #SC)
      have hcS' := (Finset.mem_filter.1 hc).1
      have hdjP : Disjoint c.1 p0.1 := (Finset.mem_filter.1 hc).2.1
      have hdjQ : Disjoint c.2 p0.2 := (Finset.mem_filter.1 hc).2.2
      have hcS := hS c (Finset.mem_erase.1 hcS').2
      have hne_uc : qu ≠ c := fun h => (Finset.mem_filter.1 hqu).2.2 (h ▸ hdjQ)
      have hne_vc : qv ≠ c := fun h => (Finset.mem_filter.1 hqv).2.2 (h ▸ hdjQ)
      have hci_uc := pair_cross_properties hv hinj2 hquS.1 hquS.2.1 hcS.1 hcS.2.1 hquS.2.2.1 hcS.2.2.1
        hquS.2.2.2 hcS.2.2.2 hne_uc
      have hci_vc := pair_cross_properties hv hinj2 hqvS.1 hqvS.2.1 hcS.1 hcS.2.1 hqvS.2.2.1 hcS.2.2.1
        hqvS.2.2.2 hcS.2.2.2 hne_vc
      have hu_c1 : u ∈ c.1 := by
        rcases Finset.not_disjoint_iff.1 hci_uc.2.2.2.1 with ⟨x, hxq, hxc⟩
        rw [hqu2] at hxq; simp at hxq
        rcases hxq with rfl | rfl
        · exact absurd (by rw [hP0eq]; rcases ha1 with rfl | rfl <;> simp) (Finset.disjoint_left.1 hdjP hxc)
        · exact hxc
      have hv_c1 : v ∈ c.1 := by
        rcases Finset.not_disjoint_iff.1 hci_vc.2.2.2.1 with ⟨x, hxq, hxc⟩
        rw [hqv2] at hxq; simp at hxq
        rcases hxq with rfl | rfl
        · exact absurd (by rw [hP0eq]; rcases ha2 with rfl | rfl <;> simp) (Finset.disjoint_left.1 hdjP hxc)
        · exact hxc
      have hc1eq : c.1 = {u, v} := by
        symm; apply Finset.eq_of_subset_of_card_le
        · intro x hx; simp at hx; rcases hx with rfl | rfl <;> assumption
        · rw [Finset.card_pair hvu.symm, (Finset.mem_powersetCard.1 hcS.1).2]
      have hy1_c2 : y1 ∈ c.2 := by
        rcases Finset.not_disjoint_iff.1 hci_uc.2.2.1 with ⟨x, hxq, hxc⟩
        rw [hqu1] at hxq; simp at hxq
        rcases hxq with rfl | rfl
        · exact absurd (by rw [hQ0eq]; simp) (Finset.disjoint_left.1 hdjQ hxc)
        · exact hxc
      have hy1A : y1 ∈ A := (Finset.mem_powersetCard.1 hquS.1).1 (by rw [hqu1]; simp)
      rcases Finset.not_disjoint_iff.1 (hci0 c hcS').2.2.1 with ⟨w, hw0, hwc2⟩
      have hP0' : p0.1 = {a1, a2} := by
        rw [hP0eq]; rcases ha1 with rfl | rfl <;> rcases ha2 with rfl | rfl
        · exact absurd rfl ha12
        · rfl
        · rw [Finset.pair_comm]
        · exact absurd rfl ha12
      rw [hP0'] at hw0; simp at hw0
      rcases hw0 with hw1 | hw2
      · rw [hw1] at hwc2
        have ha1y1 : a1 ≠ y1 := fun h => hy1P (by rw [hP0', ← h]; simp)
        have hc2eq : c.2 = {a1, y1} := by
          symm; apply Finset.eq_of_subset_of_card_le
          · intro x hx; simp at hx; rcases hx with rfl | rfl <;> assumption
          · rw [Finset.card_pair ha1y1, (Finset.mem_powersetCard.1 hcS.2.1).2]
        have hsc := hcS.2.2.2
        have hsq := hquS.2.2.2
        have hvy1 : v ≠ y1 := fun h => hy1Q (by rw [hQ0eq, ← h]; simp)
        have ha1u : a1 ≠ u := by rcases ha1 with rfl | rfl; exact hau; exact hbu
        rw [hc1eq, hc2eq, Finset.sum_pair hvu.symm, Finset.sum_pair ha1y1] at hsc
        rw [hqu1, hqu2, Finset.sum_pair hvy1, Finset.sum_pair ha1u] at hsq
        have huy : u = y1 := hinj2 huA hy1A (by linear_combination hsq - hsc)
        exact hy1Q (huy ▸ hu0)
      · rw [hw2] at hwc2
        have ha2y1 : a2 ≠ y1 := fun h => hy1P (by rw [hP0', ← h]; simp)
        have hc2eq : c.2 = {a2, y1} := by
          symm; apply Finset.eq_of_subset_of_card_le
          · intro x hx; simp at hx; rcases hx with rfl | rfl <;> assumption
          · rw [Finset.card_pair ha2y1, (Finset.mem_powersetCard.1 hcS.2.1).2]
        have hsc := hcS.2.2.2
        have hsq := hqvS.2.2.2
        have huy1 : u ≠ y1 := fun h => hy1Q (by rw [hQ0eq, ← h]; simp)
        have ha2v : a2 ≠ v := by rcases ha2 with rfl | rfl; exact hav; exact hbv
        rw [hc1eq, hc2eq, Finset.sum_pair hvu.symm, Finset.sum_pair ha2y1] at hsc
        rw [hqv1, hqv2, Finset.sum_pair huy1, Finset.sum_pair ha2v] at hsq
        have hvy : v = y1 := hinj2 hvA hy1A (by linear_combination hsq - hsc)
        exact hy1Q (by rw [hQ0eq, ← hvy]; simp)
    exact ⟨hSA_eq1, hSC_eq0⟩
  -- Finish: #SA + #SB + #SC ≥ 4 with #SA ≤ 2, #SB ≤ 2, #SC ≤ 1 is now impossible!
  by_cases hA2 : #SA = 2
  · have hB1 : 1 ≤ #SB := by omega
    have hkill := hSA2_SB1_kills hA2 hB1
    omega
  · have hB2 : #SB = 2 := by omega
    have hA1 : 1 ≤ #SA := by omega
    have hkill := hSB2_SA1_kills hB2 hA1
    omega

end UPairFour

section Sum3AndSum4

private lemma sum_card_eq_sum_deg {α β : Type*} [DecidableEq α] [DecidableEq β]
    (A : Finset α) (F : α → Finset β) :
    ∑ z ∈ A, #(F z) = ∑ g ∈ A.biUnion F, #(A.filter fun z => g ∈ F z) := by
  classical
  have h1 : ∀ z ∈ A, #(F z) = ∑ g ∈ A.biUnion F, (if g ∈ F z then (1 : ℕ) else 0) := by
    intro z hz
    rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul, mul_one]
    congr 1; ext g; simp only [Finset.mem_filter, Finset.mem_biUnion]
    exact ⟨fun hg => ⟨⟨z, hz, hg⟩, hg⟩, fun h => h.2⟩
  rw [Finset.sum_congr rfl h1, Finset.sum_comm]
  refine Finset.sum_congr rfl fun g _ => ?_
  rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul, mul_one]

private lemma sum_offDiag_inter_eq_sum_deg_mul {α β : Type*} [DecidableEq α] [DecidableEq β]
    (A : Finset α) (F : α → Finset β) :
    ∑ p ∈ A.offDiag, #(F p.1 ∩ F p.2) =
      ∑ g ∈ A.biUnion F, #(A.filter fun z => g ∈ F z) * (#(A.filter fun z => g ∈ F z) - 1) := by
  classical
  have h1 : ∀ p ∈ A.offDiag, #(F p.1 ∩ F p.2) =
      ∑ g ∈ A.biUnion F, (if g ∈ F p.1 ∧ g ∈ F p.2 then (1 : ℕ) else 0) := by
    intro p hp
    rcases Finset.mem_offDiag.1 hp with ⟨hp1, _, _⟩
    rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul, mul_one]
    congr 1; ext g; simp only [Finset.mem_filter, Finset.mem_inter, Finset.mem_biUnion]
    exact ⟨fun ⟨h1, h2⟩ => ⟨⟨p.1, hp1, h1⟩, h1, h2⟩, fun h => h.2⟩
  rw [Finset.sum_congr rfl h1, Finset.sum_comm]
  refine Finset.sum_congr rfl fun g _ => ?_
  let B := A.filter fun z => g ∈ F z
  have h2 : (A.offDiag.filter fun p => g ∈ F p.1 ∧ g ∈ F p.2) = B.offDiag := by
    ext p; simp only [Finset.mem_filter, Finset.mem_offDiag, B]; tauto
  rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul, mul_one, h2, Finset.offDiag_card]
  cases hc : #B with
  | zero => simp
  | succ k => simp [Nat.mul_succ]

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
  rcases m with _ | _ | m
  · simp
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
  rcases m with _ | _ | _ | m
  · simp
  · simp
  · simp
  · simp only [Nat.add_sub_cancel]; nlinarith

private lemma mul_self_sub_self (n : ℕ) : n * n - n = n * (n - 1) := by
  cases n with
  | zero => simp
  | succ k => simp [Nat.mul_succ]

private lemma card_sum3_bound {N : ℕ} {A : Finset (ZMod N)} (hv : IsValidMod A)
    (hinj2 : Set.InjOn (fun x => 2 * x) (A : Set (ZMod N))) :
    2 * (#A + (#A).choose 2 + (#A).choose 3) +
      #(A.offDiag.filter fun p => ¬ ∃ u ∈ A, ∃ v ∈ A, 2 * (p.1 - p.2) = u - v) ≤
      2 * #(A + A + A) := by
  classical
  let T : ZMod N → Finset (ZMod N) := fun z => A.image (fun a => 2 * z + a)
  let R3 := A.biUnion T
  let S3 := (A.powersetCard 3).image (fun P => ∑ x ∈ P, x)
  have hTcard : ∀ z ∈ A, #(T z) = #A := fun z _ =>
    Finset.card_image_of_injective A (fun a b hab => by linear_combination hab)
  have hS1 : ∑ z ∈ A, #(T z) = #A * #A := by
    rw [Finset.sum_congr rfl hTcard, Finset.sum_const, smul_eq_mul]
  let L_ord := A.offDiag.filter fun p => ∃ u ∈ A, ∃ v ∈ A, 2 * (p.1 - p.2) = u - v
  let U_ord := A.offDiag.filter fun p => ¬ ∃ u ∈ A, ∃ v ∈ A, 2 * (p.1 - p.2) = u - v
  have hLU : #L_ord + #U_ord = #A * (#A - 1) := by
    have h1 := Finset.card_filter_add_card_filter_not (s := A.offDiag)
      (fun p => ∃ u ∈ A, ∃ v ∈ A, 2 * (p.1 - p.2) = u - v)
    change #L_ord + #U_ord = #A.offDiag at h1
    rw [Finset.offDiag_card, mul_self_sub_self] at h1
    exact h1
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
        exact hne (hinj2 hp1 hp2 (by linear_combination -hba1))
      have hdi := diff_inj hv hinj2 hb1 ha1 hb2 ha2 hne_b1a1 (by rw [hba1, hba2])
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
    exact no_two_plus_one_eq_three hv hz hy hP hPsum.symm
  have hsub : R3 ∪ S3 ⊆ A + A + A := by
    intro g hg
    rcases Finset.mem_union.1 hg with hg | hg
    · rcases Finset.mem_biUnion.1 hg with ⟨z, hz, hgT⟩
      rcases Finset.mem_image.1 hgT with ⟨y, hy, rfl⟩
      exact Finset.mem_add.2 ⟨z + z, Finset.mem_add.2 ⟨z, hz, z, hz, rfl⟩, y, hy, by ring⟩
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
      exact Finset.mem_add.2 ⟨u + v, Finset.mem_add.2 ⟨u, hP.1 huP, v, hP.1 (Finset.mem_erase.1 hvPe).2, rfl⟩,
        w, hP.1 (Finset.mem_erase.1 (by rw [hPeeq]; simp)).2, by ring⟩
  have hS3card : #S3 = (#A).choose 3 := card_powersetCard_sum hv 3
  have hcard_le : #R3 + #S3 ≤ #(A + A + A) := by
    rw [← Finset.card_union_of_disjoint hdj]
    exact Finset.card_le_card hsub
  change 2 * (#A + (#A).choose 2 + (#A).choose 3) + #U_ord ≤ 2 * #(A + A + A)
  omega

private lemma card_inter_S_le_of_U {N : ℕ} {A : Finset (ZMod N)} (hv : IsValidMod A)
    (hinj2 : Set.InjOn (fun x => 2 * x) (A : Set (ZMod N)))
    {z1 z2 : ZMod N} (hz1 : z1 ∈ A) (hz2 : z2 ∈ A) (hne : z1 ≠ z2)
    (hU : ¬ ∃ u ∈ A, ∃ v ∈ A, 2 * (z1 - z2) = u - v) :
    #(((A.powersetCard 2).image fun P => 2 * z1 + ∑ x ∈ P, x) ∩
      ((A.powersetCard 2).image fun P => 2 * z2 + ∑ x ∈ P, x)) ≤ 4 := by
  classical
  let d := 2 * (z1 - z2)
  have hd0 : d ≠ 0 := fun h => hne (hinj2 hz1 hz2 (by linear_combination h))
  let S_z1 := (A.powersetCard 2).image fun P => 2 * z1 + ∑ x ∈ P, x
  let S_z2 := (A.powersetCard 2).image fun P => 2 * z2 + ∑ x ∈ P, x
  let Pairs := ((A.powersetCard 2).product (A.powersetCard 2)).filter fun pq =>
    ∑ x ∈ pq.2, x - ∑ x ∈ pq.1, x = d
  have hPairs_valid : ∀ pq ∈ Pairs, pq.1 ∈ A.powersetCard 2 ∧ pq.2 ∈ A.powersetCard 2 ∧
      Disjoint pq.1 pq.2 ∧ ∑ x ∈ pq.2, x - ∑ x ∈ pq.1, x = d := by
    intro pq hpq
    rcases Finset.mem_filter.1 hpq with ⟨hmem, hdiff⟩
    rcases Finset.mem_product.1 hmem with ⟨hP, hQ⟩
    refine ⟨hP, hQ, ?_, hdiff⟩
    rw [Finset.disjoint_left]
    intro x hxP hxQ
    obtain ⟨p, hpx, hPeq⟩ := pair_eq_of_mem_of_card_two (Finset.mem_powersetCard.1 hP).2 hxP
    obtain ⟨q, hqx, hQeq⟩ := pair_eq_of_mem_of_card_two (Finset.mem_powersetCard.1 hQ).2 hxQ
    rw [hPeq, hQeq, Finset.sum_pair hpx.symm, Finset.sum_pair hqx.symm] at hdiff
    have hpA : p ∈ A := (Finset.mem_powersetCard.1 hP).1 (by rw [hPeq]; simp)
    have hqA : q ∈ A := (Finset.mem_powersetCard.1 hQ).1 (by rw [hQeq]; simp)
    exact hU ⟨q, hqA, p, hpA, by linear_combination -hdiff⟩
  have hsub : S_z1 ∩ S_z2 ⊆ Pairs.image (fun pq => 2 * z1 + ∑ x ∈ pq.1, x) := by
    intro g hg
    rcases Finset.mem_inter.1 hg with ⟨h1, h2⟩
    rcases Finset.mem_image.1 h1 with ⟨P, hP, rfl⟩
    rcases Finset.mem_image.1 h2 with ⟨Q, hQ, heq⟩
    refine Finset.mem_image.2 ⟨(P, Q), Finset.mem_filter.2 ⟨Finset.mem_product.2 ⟨hP, hQ⟩, ?_⟩, rfl⟩
    dsimp [d]; linear_combination heq
  calc #(S_z1 ∩ S_z2) ≤ #(Pairs.image fun pq => 2 * z1 + ∑ x ∈ pq.1, x) := Finset.card_le_card hsub
    _ ≤ #Pairs := Finset.card_image_le
    _ ≤ 4 := u_pair_le_four hv hinj2 Pairs hPairs_valid

private lemma card_inter_S_le_of_L {N : ℕ} {A : Finset (ZMod N)} (hv : IsValidMod A)
    (hinj2 : Set.InjOn (fun x => 2 * x) (A : Set (ZMod N)))
    {z1 z2 : ZMod N} (hz1 : z1 ∈ A) (hz2 : z2 ∈ A) (hne : z1 ≠ z2)
    (hL : ∃ u ∈ A, ∃ v ∈ A, 2 * (z1 - z2) = u - v) :
    #(((A.powersetCard 2).image fun P => 2 * z1 + ∑ x ∈ P, x) ∩
      ((A.powersetCard 2).image fun P => 2 * z2 + ∑ x ∈ P, x)) ≤ #A - 1 := by
  classical
  rcases hL with ⟨c0, hc0, a0, ha0, hca⟩
  have hca_ne : c0 ≠ a0 := fun h => hne (hinj2 hz1 hz2 (by rw [h] at hca; linear_combination hca))
  let S_z1 := (A.powersetCard 2).image fun P => 2 * z1 + ∑ x ∈ P, x
  let S_z2 := (A.powersetCard 2).image fun P => 2 * z2 + ∑ x ∈ P, x
  let Sh := (A.erase c0 |>.erase a0).image (fun x => 2 * z1 + a0 + x)
  let Rem := (S_z1 ∩ S_z2) \ Sh
  have hSh_le : #Sh ≤ #A - 2 := by
    calc #Sh ≤ #((A.erase c0).erase a0) := Finset.card_image_le
      _ = #A - 2 := by
        rw [Finset.card_erase_of_mem (Finset.mem_erase.2 ⟨hca_ne.symm, ha0⟩),
          Finset.card_erase_of_mem hc0]
        omega
  have hRem_le : #Rem ≤ 1 := by
    rw [Finset.card_le_one]
    intro g1 hg1 g2 hg2
    have hmem_rem : ∀ g ∈ Rem, ∃ d ∈ A, ∃ b ∈ A, 2 * (c0 - a0) = d - b ∧ g = 2 * z1 + c0 + b := by
      intro g hg
      rcases Finset.mem_sdiff.1 hg with ⟨hinter, hnotSh⟩
      rcases Finset.mem_inter.1 hinter with ⟨h1, h2⟩
      rcases Finset.mem_image.1 h1 with ⟨P, hP, rfl⟩
      rcases Finset.mem_image.1 h2 with ⟨Q, hQ, heq⟩
      have hPQ_sum : ∑ x ∈ Q, x - ∑ x ∈ P, x = c0 - a0 := by linear_combination heq + hca
      have hdisj : Disjoint P Q := by
        rw [Finset.disjoint_left]
        intro x hxP hxQ
        obtain ⟨p, hpx, hPeq⟩ := pair_eq_of_mem_of_card_two (Finset.mem_powersetCard.1 hP).2 hxP
        obtain ⟨q, hqx, hQeq⟩ := pair_eq_of_mem_of_card_two (Finset.mem_powersetCard.1 hQ).2 hxQ
        rw [hPeq, hQeq, Finset.sum_pair hpx.symm, Finset.sum_pair hqx.symm] at hPQ_sum
        have hpA : p ∈ A := (Finset.mem_powersetCard.1 hP).1 (by rw [hPeq]; simp)
        have hqA : q ∈ A := (Finset.mem_powersetCard.1 hQ).1 (by rw [hQeq]; simp)
        have hdi := diff_inj hv hinj2 hqA hpA hc0 ha0
          (fun h => hca_ne (by linear_combination -hPQ_sum + h)) (by linear_combination hPQ_sum)
        have hx_ne_a0 : x ≠ a0 := hdi.2 ▸ hpx.symm
        have hx_ne_c0 : x ≠ c0 := hdi.1 ▸ hqx.symm
        have hxA : x ∈ A := (Finset.mem_powersetCard.1 hP).1 hxP
        have hx_in : x ∈ (A.erase c0).erase a0 :=
          Finset.mem_erase.2 ⟨hx_ne_a0, Finset.mem_erase.2 ⟨hx_ne_c0, hxA⟩⟩
        apply hnotSh
        refine Finset.mem_image.2 ⟨x, hx_in, ?_⟩
        rw [hPeq, Finset.sum_pair hpx.symm, hdi.2]; ring
      have hc0P : c0 ∈ P := by
        by_contra hc0nP
        have hP3 : insert c0 P ∈ A.powersetCard 3 := by
          rw [Finset.mem_powersetCard]
          exact ⟨Finset.insert_subset hc0 (Finset.mem_powersetCard.1 hP).1,
            by rw [Finset.card_insert_of_notMem hc0nP, (Finset.mem_powersetCard.1 hP).2]⟩
        by_cases ha0Q : a0 ∈ Q
        · obtain ⟨d, hda, hQeq⟩ := pair_eq_of_mem_of_card_two (Finset.mem_powersetCard.1 hQ).2 ha0Q
          have hdA : d ∈ A := (Finset.mem_powersetCard.1 hQ).1 (by rw [hQeq]; simp)
          apply no_two_plus_one_eq_three hv ha0 hdA hP3
          rw [Finset.sum_insert hc0nP]
          rw [hQeq, Finset.sum_pair hda.symm] at hPQ_sum
          linear_combination hPQ_sum
        · have hQ3 : insert a0 Q ∈ A.powersetCard 3 := by
            rw [Finset.mem_powersetCard]
            exact ⟨Finset.insert_subset ha0 (Finset.mem_powersetCard.1 hQ).1,
              by rw [Finset.card_insert_of_notMem ha0Q, (Finset.mem_powersetCard.1 hQ).2]⟩
          have h3eq := subset_sum_inj hv 3 hP3 hQ3 (by
            dsimp only; rw [Finset.sum_insert hc0nP, Finset.sum_insert ha0Q]; linear_combination -hPQ_sum)
          obtain ⟨p, hpP⟩ := Finset.card_pos.1 (by rw [(Finset.mem_powersetCard.1 hP).2]; omega)
          have hpinQ : p ∈ insert a0 Q := h3eq ▸ Finset.mem_insert_of_mem hpP
          rw [Finset.mem_insert] at hpinQ
          rcases hpinQ with hpa0 | hpQ
          · obtain ⟨p2, hp2p, hPeq⟩ := pair_eq_of_mem_of_card_two (Finset.mem_powersetCard.1 hP).2 hpP
            have hp2in : p2 ∈ insert a0 Q := h3eq ▸ Finset.mem_insert_of_mem (by rw [hPeq]; simp)
            rw [Finset.mem_insert] at hp2in
            rcases hp2in with h | hp2Q
            · exact hp2p (h.trans hpa0.symm)
            · exact Finset.disjoint_left.1 hdisj (by rw [hPeq]; simp) hp2Q
          · exact Finset.disjoint_left.1 hdisj hpP hpQ
      have ha0Q : a0 ∈ Q := by
        by_contra ha0nQ
        have hQ3 : insert a0 Q ∈ A.powersetCard 3 := by
          rw [Finset.mem_powersetCard]
          exact ⟨Finset.insert_subset ha0 (Finset.mem_powersetCard.1 hQ).1,
            by rw [Finset.card_insert_of_notMem ha0nQ, (Finset.mem_powersetCard.1 hQ).2]⟩
        obtain ⟨b, hbc, hPeq⟩ := pair_eq_of_mem_of_card_two (Finset.mem_powersetCard.1 hP).2 hc0P
        have hbA : b ∈ A := (Finset.mem_powersetCard.1 hP).1 (by rw [hPeq]; simp)
        apply no_two_plus_one_eq_three hv hc0 hbA hQ3
        rw [Finset.sum_insert ha0nQ]
        rw [hPeq, Finset.sum_pair hbc.symm] at hPQ_sum
        linear_combination -hPQ_sum
      obtain ⟨b, hbc, hPeq⟩ := pair_eq_of_mem_of_card_two (Finset.mem_powersetCard.1 hP).2 hc0P
      obtain ⟨d, hda, hQeq⟩ := pair_eq_of_mem_of_card_two (Finset.mem_powersetCard.1 hQ).2 ha0Q
      have hbA : b ∈ A := (Finset.mem_powersetCard.1 hP).1 (by rw [hPeq]; simp)
      have hdA : d ∈ A := (Finset.mem_powersetCard.1 hQ).1 (by rw [hQeq]; simp)
      rw [hPeq, hQeq, Finset.sum_pair hbc.symm, Finset.sum_pair hda.symm] at hPQ_sum
      refine ⟨d, hdA, b, hbA, by linear_combination -hPQ_sum, ?_⟩
      rw [hPeq, Finset.sum_pair hbc.symm]; ring
    rcases hmem_rem g1 hg1 with ⟨d1, hd1, b1, hb1, heq1, rfl⟩
    rcases hmem_rem g2 hg2 with ⟨d2, hd2, b2, hb2, heq2, rfl⟩
    have hd1b1 : d1 ≠ b1 := fun h => hca_ne (hinj2 hc0 ha0 (by rw [h] at heq1; linear_combination heq1))
    have hdi := diff_inj hv hinj2 hd1 hb1 hd2 hb2 hd1b1 (by rw [← heq1, ← heq2])
    rw [hdi.2]
  have hA2 : 2 ≤ #A := by
    rw [← Finset.card_pair hca_ne]
    exact Finset.card_le_card (fun x hx => by simp at hx; rcases hx with rfl | rfl <;> assumption)
  have hcu : #(S_z1 ∩ S_z2) ≤ #Sh + #Rem := by
    have hsub : S_z1 ∩ S_z2 ⊆ Sh ∪ Rem := by
      intro x hx; by_cases h : x ∈ Sh
      · exact Finset.mem_union_left _ h
      · exact Finset.mem_union_right _ (Finset.mem_sdiff.2 ⟨hx, h⟩)
    exact le_trans (Finset.card_le_card hsub) (Finset.card_union_le Sh Rem)
  change #(S_z1 ∩ S_z2) ≤ #A - 1
  omega

private lemma card_sum4_bound {N : ℕ} {A : Finset (ZMod N)} (hv : IsValidMod A)
    (hinj2 : Set.InjOn (fun x => 2 * x) (A : Set (ZMod N))) (hn5 : 5 ≤ #A) :
    6 * (#A + (#A).choose 2 + (#A).choose 3 + (#A).choose 4) +
      (#A - 5) * #(A.offDiag.filter fun p => ¬ ∃ u ∈ A, ∃ v ∈ A, 2 * (p.1 - p.2) = u - v) ≤
      6 * #(A + A + A + A) + 6 * #A := by
  classical
  let S : ZMod N → Finset (ZMod N) := fun z => (A.powersetCard 2).image (fun P => 2 * z + ∑ x ∈ P, x)
  let R4 := A.biUnion S
  let S4 := (A.powersetCard 4).image (fun P => ∑ x ∈ P, x)
  have hScard : ∀ z ∈ A, #(S z) = (#A).choose 2 := fun z _ => by
    rw [Finset.card_image_of_injOn]
    · exact Finset.card_powersetCard 2 A
    · intro P hP Q hQ heq; exact subset_sum_inj hv 2 hP hQ (by linear_combination heq)
  have hS1 : 4 * ∑ z ∈ A, #(S z) = 2 * #A * #A * (#A - 1) := by
    rw [Finset.sum_congr rfl hScard, Finset.sum_const, smul_eq_mul]
    have hch2 : 2 * (#A).choose 2 = #A * (#A - 1) := by
      rw [Nat.choose_two_right, Nat.mul_div_cancel']
      exact (Nat.even_mul_pred_self #A).two_dvd
    calc 4 * (#A * (#A).choose 2) = 2 * #A * (2 * (#A).choose 2) := by ring
      _ = 2 * #A * (#A * (#A - 1)) := by rw [hch2]
      _ = 2 * #A * #A * (#A - 1) := by ring
  let P_L : ZMod N × ZMod N → Prop := fun p => ∃ u ∈ A, ∃ v ∈ A, 2 * (p.1 - p.2) = u - v
  let L_ord := A.offDiag.filter P_L
  let U_ord := A.offDiag.filter (fun p => ¬ P_L p)
  have hLU : #L_ord + #U_ord = #A * (#A - 1) := by
    have h1 := Finset.card_filter_add_card_filter_not (s := A.offDiag) P_L
    change #L_ord + #U_ord = #A.offDiag at h1
    rw [Finset.offDiag_card, mul_self_sub_self] at h1
    exact h1
  have hS2_le : ∑ p ∈ A.offDiag, #(S p.1 ∩ S p.2) ≤ (#A - 1) * #L_ord + 4 * #U_ord := by
    have hsplit := Finset.sum_filter_add_sum_filter_not A.offDiag P_L
      (f := fun p => #(S p.1 ∩ S p.2))
    rw [← hsplit]
    have hLsum : ∑ p ∈ L_ord, #(S p.1 ∩ S p.2) ≤ (#A - 1) * #L_ord := by
      calc ∑ p ∈ L_ord, #(S p.1 ∩ S p.2)
          ≤ ∑ _p ∈ L_ord, (#A - 1) := by
            refine Finset.sum_le_sum fun p hp => ?_
            rcases Finset.mem_filter.1 hp with ⟨hpO, hL⟩
            rcases Finset.mem_offDiag.1 hpO with ⟨h1, h2, hne⟩
            exact card_inter_S_le_of_L hv hinj2 h1 h2 hne hL
        _ = (#A - 1) * #L_ord := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
    have hUsum : ∑ p ∈ U_ord, #(S p.1 ∩ S p.2) ≤ 4 * #U_ord := by
      calc ∑ p ∈ U_ord, #(S p.1 ∩ S p.2)
          ≤ ∑ _p ∈ U_ord, 4 := by
            refine Finset.sum_le_sum fun p hp => ?_
            rcases Finset.mem_filter.1 hp with ⟨hpO, hU⟩
            rcases Finset.mem_offDiag.1 hpO with ⟨h1, h2, hne⟩
            exact card_inter_S_le_of_U hv hinj2 h1 h2 hne hU
        _ = 4 * #U_ord := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
    exact Nat.add_le_add hLsum hUsum
  have hbon := bonferroni_k4 A S
  rw [hS1] at hbon
  have hdj : Disjoint R4 S4 := by
    rw [Finset.disjoint_left]
    intro g hg1 hg2
    rcases Finset.mem_biUnion.1 hg1 with ⟨z, hz, hgS⟩
    rcases Finset.mem_image.1 hgS with ⟨P, hP, rfl⟩
    rcases Finset.mem_image.1 hg2 with ⟨Q, hQ, hQsum⟩
    exact no_two_plus_two_eq_four hv hz hP hQ hQsum.symm
  have hsub : R4 ∪ S4 ⊆ A + A + A + A := by
    intro g hg
    rcases Finset.mem_union.1 hg with hg | hg
    · rcases Finset.mem_biUnion.1 hg with ⟨z, hz, hgS⟩
      rcases Finset.mem_image.1 hgS with ⟨P, hP, rfl⟩
      obtain ⟨u, huP⟩ := Finset.card_pos.1 (by rw [(Finset.mem_powersetCard.1 hP).2]; omega)
      obtain ⟨v, hvu, hPeq⟩ := pair_eq_of_mem_of_card_two (Finset.mem_powersetCard.1 hP).2 huP
      have huA : u ∈ A := (Finset.mem_powersetCard.1 hP).1 huP
      have hvA : v ∈ A := (Finset.mem_powersetCard.1 hP).1 (by rw [hPeq]; simp)
      rw [hPeq, Finset.sum_pair hvu.symm]
      have h1 : z + z ∈ A + A := Finset.mem_add.2 ⟨z, hz, z, hz, rfl⟩
      have h2 : z + z + u ∈ A + A + A := Finset.mem_add.2 ⟨z + z, h1, u, huA, rfl⟩
      exact Finset.mem_add.2 ⟨z + z + u, h2, v, hvA, by ring⟩
    · rcases Finset.mem_image.1 hg with ⟨Q, hQ, rfl⟩
      rw [Finset.mem_powersetCard] at hQ
      obtain ⟨a1, ha1⟩ := Finset.card_pos.1 (by omega : 0 < #Q)
      have hQ1 : #(Q.erase a1) = 3 := by rw [Finset.card_erase_of_mem ha1, hQ.2]
      obtain ⟨a2, ha2⟩ := Finset.card_pos.1 (by omega : 0 < #(Q.erase a1))
      have hQ2 : #((Q.erase a1).erase a2) = 2 := by
        rw [Finset.card_erase_of_mem ha2, hQ1]
      obtain ⟨a3, ha3⟩ := Finset.card_pos.1 (by omega : 0 < #((Q.erase a1).erase a2))
      obtain ⟨a4, h43, hQ2eq⟩ := pair_eq_of_mem_of_card_two hQ2 ha3
      have h21 : a2 ≠ a1 := (Finset.mem_erase.1 ha2).1
      have h32 : a3 ≠ a2 := (Finset.mem_erase.1 ha3).1
      have h31 : a3 ≠ a1 := (Finset.mem_erase.1 (Finset.mem_erase.1 ha3).2).1
      have ha4m : a4 ∈ (Q.erase a1).erase a2 := by rw [hQ2eq]; simp
      have h42 : a4 ≠ a2 := (Finset.mem_erase.1 ha4m).1
      have h41 : a4 ≠ a1 := (Finset.mem_erase.1 (Finset.mem_erase.1 ha4m).2).1
      have hQeq : Q = insert a1 (insert a2 {a3, a4}) := by
        rw [← hQ2eq, Finset.insert_erase ha2, Finset.insert_erase ha1]
      have hsumQ : ∑ x ∈ Q, x = a1 + a2 + a3 + a4 := by
        rw [hQeq, Finset.sum_insert (by simp [h21.symm, h31.symm, h41.symm]),
          Finset.sum_insert (by simp [h32.symm, h42.symm]), Finset.sum_pair h43.symm]
        ring
      rw [hsumQ]
      have hA1 : a1 ∈ A := hQ.1 ha1
      have hA2 : a2 ∈ A := hQ.1 (Finset.mem_erase.1 ha2).2
      have hA3 : a3 ∈ A := hQ.1 (Finset.mem_erase.1 (Finset.mem_erase.1 ha3).2).2
      have hA4 : a4 ∈ A := hQ.1 (Finset.mem_erase.1 (Finset.mem_erase.1 ha4m).2).2
      exact Finset.mem_add.2 ⟨a1 + a2 + a3,
        Finset.mem_add.2 ⟨a1 + a2, Finset.mem_add.2 ⟨a1, hA1, a2, hA2, rfl⟩, a3, hA3, rfl⟩,
        a4, hA4, rfl⟩
  have h4A : #R4 + (#A).choose 4 ≤ #(A + A + A + A) := by
    rw [← card_powersetCard_sum hv 4]
    change #R4 + #S4 ≤ #(A + A + A + A)
    rw [← Finset.card_union_of_disjoint hdj]
    exact Finset.card_le_card hsub
  have hch2 : 2 * (#A).choose 2 = #A * (#A - 1) := by
    rw [Nat.choose_two_right, Nat.mul_div_cancel']
    exact (Nat.even_mul_pred_self #A).two_dvd
  have hch3 : 6 * (#A).choose 3 = #A * (#A - 1) * (#A - 2) := by
    have h := Nat.choose_succ_right_eq #A 2
    have h2 := hch2
    nlinarith
  obtain ⟨m, hm⟩ : ∃ m, #A = m + 5 := ⟨#A - 5, by omega⟩
  rw [hm] at hLU hS2_le hbon h4A hch2 hch3 ⊢
  have h1 : m + 5 - 1 = m + 4 := by omega
  have h2 : m + 5 - 2 = m + 3 := by omega
  have h5 : m + 5 - 5 = m := by omega
  rw [h1] at hLU hS2_le hbon hch2 hch3
  rw [h2] at hch3
  rw [h5]
  nlinarith

end Sum3AndSum4

section BalancedUEdges

private lemma zmod_two_mul_val_mod_two {M : ℕ} (hM : 0 < M) (a b : ZMod (2 * M)) :
    (a + b).val % 2 = (a.val + b.val) % 2 := by
  have : NeZero (2 * M) := ⟨by omega⟩
  rw [ZMod.val_add, Nat.mod_mod_of_dvd _ (dvd_mul_right 2 M)]

private lemma zmod_two_mul_parity_zero {M : ℕ} (hM : 0 < M) (x : ZMod (2 * M)) :
    (2 * x).val % 2 = 0 := by
  have : 2 * x = x + x := two_mul x
  rw [this, zmod_two_mul_val_mod_two hM]
  omega

private lemma zmod_two_mul_M_eq_zero {M : ℕ} : (2 : ZMod (2 * M)) * (M : ZMod (2 * M)) = 0 := by
  calc (2 : ZMod (2 * M)) * (M : ZMod (2 * M))
      = ((2 * M : ℕ) : ZMod (2 * M)) := by push_cast; rfl
    _ = 0 := ZMod.natCast_self (2 * M)

private lemma zmod_two_mul_eq_iff {M : ℕ} (hM : 0 < M) (x y : ZMod (2 * M)) :
    2 * x = 2 * y ↔ x = y ∨ x = y + (M : ZMod (2 * M)) := by
  have : NeZero (2 * M) := ⟨by omega⟩
  constructor
  · intro h
    have hz : (2 : ZMod (2 * M)) * (x - y) = 0 := by linear_combination h
    have hv0 : ((2 * (x - y).val : ℕ) : ZMod (2 * M)) = 0 := by
      rw [Nat.cast_mul, Nat.cast_ofNat, ZMod.natCast_zmod_val]; exact hz
    have hdvd : 2 * M ∣ 2 * (x - y).val := (ZMod.natCast_eq_zero_iff _ _).1 hv0
    have hMdvd : M ∣ (x - y).val := (Nat.mul_dvd_mul_iff_left (by omega : 0 < 2)).1 hdvd
    have hlt : (x - y).val < 2 * M := ZMod.val_lt (x - y)
    rcases hMdvd with ⟨k, hk⟩
    have hk2 : k = 0 ∨ k = 1 := by
      rcases k with _ | _ | k
      · left; rfl
      · right; rfl
      · exfalso; nlinarith
    rcases hk2 with rfl | rfl
    · left
      have h0 : x - y = 0 := by
        apply ZMod.val_injective; simp [hk]
      linear_combination h0
    · right
      have hMval : (M : ZMod (2 * M)).val = M := by
        rw [ZMod.val_natCast, Nat.mod_eq_of_lt (by omega)]
      have h1 : x - y = (M : ZMod (2 * M)) := by
        apply ZMod.val_injective; rw [hk, mul_one, hMval]
      linear_combination h1
  · rintro (rfl | rfl)
    · rfl
    · linear_combination zmod_two_mul_M_eq_zero (M := M)

private lemma zmod_M_ne_zero {M : ℕ} (hM : 0 < M) : (M : ZMod (2 * M)) ≠ 0 := by
  intro h
  have hd := (ZMod.natCast_eq_zero_iff M (2 * M)).1 h
  have hle := Nat.le_of_dvd hM hd
  omega

private lemma even_card_of_swap_inv {N : ℕ} [NeZero N] (S : Finset (ZMod N × ZMod N))
    (hinv : ∀ p ∈ S, p.swap ∈ S ∧ p.swap ≠ p) : Even #S := by
  classical
  let S1 := S.filter fun p => p.1.val < p.2.val
  let S2 := S.filter fun p => p.2.val < p.1.val
  have hdj : Disjoint S1 S2 := by
    rw [Finset.disjoint_left]; intro p h1 h2
    have a1 := (Finset.mem_filter.1 h1).2; have a2 := (Finset.mem_filter.1 h2).2; omega
  have hcov : S1 ∪ S2 = S := by
    ext p; simp only [Finset.mem_union, Finset.mem_filter, S1, S2]
    constructor
    · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
    · intro hp
      have hne : p.1 ≠ p.2 := fun heq => (hinv p hp).2 (Prod.ext heq.symm heq)
      have hvne : p.1.val ≠ p.2.val := fun hv => hne (ZMod.val_injective N hv)
      rcases lt_or_gt_of_ne hvne with hlt | hgt
      · exact Or.inl ⟨hp, hlt⟩
      · exact Or.inr ⟨hp, hgt⟩
  have heq : S2 = S1.image Prod.swap := by
    ext ⟨a, b⟩; simp only [Finset.mem_filter, Finset.mem_image, S1, S2]
    constructor
    · rintro ⟨hab, hlt⟩; exact ⟨(b, a), ⟨(hinv (a, b) hab).1, hlt⟩, rfl⟩
    · rintro ⟨⟨x, y⟩, ⟨⟨hxy, hlt⟩, hsw⟩⟩
      rcases Prod.mk.inj hsw with ⟨rfl, rfl⟩
      exact ⟨(hinv (x, y) hxy).1, hlt⟩
  refine ⟨#S1, ?_⟩
  rw [← hcov, Finset.card_union_of_disjoint hdj, heq,
    Finset.card_image_of_injective S1 Prod.swap_injective]

/-- Any intersecting family of 2-subsets of a finite set either has cardinality <= 3 (triangle)
or all its members share a common vertex (star). -/
private lemma intersecting_pairs_star_or_le_three {α : Type*} [DecidableEq α]
    (F : Finset (Finset α)) (h2 : ∀ E ∈ F, #E = 2)
    (hint : ∀ E1 ∈ F, ∀ E2 ∈ F, ¬ Disjoint E1 E2) :
    #F ≤ 3 ∨ ∃ w : α, ∀ E ∈ F, w ∈ E := by
  classical
  by_cases hle : #F ≤ 3
  · exact Or.inl hle
  right
  obtain ⟨E1, hE1, E2, hE2, h12⟩ := Finset.one_lt_card.1 (by omega : 1 < #F)
  rcases Finset.not_disjoint_iff.1 (hint E1 hE1 E2 hE2) with ⟨w, hw1, hw2⟩
  obtain ⟨x1, hx1w, hE1eq⟩ := pair_eq_of_mem_of_card_two (h2 E1 hE1) hw1
  obtain ⟨x2, hx2w, hE2eq⟩ := pair_eq_of_mem_of_card_two (h2 E2 hE2) hw2
  have hx12 : x1 ≠ x2 := fun h => h12 (by rw [hE1eq, hE2eq, h])
  refine ⟨w, fun E hE => ?_⟩
  by_contra hwnE
  -- Since w ∉ E, E meets {w, x1} at x1 and {w, x2} at x2, so E = {x1, x2}
  have hx1E : x1 ∈ E := by
    rcases Finset.not_disjoint_iff.1 (hint E hE E1 hE1) with ⟨z, hzE, hz1⟩
    rw [hE1eq] at hz1; simp at hz1
    rcases hz1 with rfl | rfl
    · exact absurd hzE hwnE
    · exact hzE
  have hx2E : x2 ∈ E := by
    rcases Finset.not_disjoint_iff.1 (hint E hE E2 hE2) with ⟨z, hzE, hz2⟩
    rw [hE2eq] at hz2; simp at hz2
    rcases hz2 with rfl | rfl
    · exact absurd hzE hwnE
    · exact hzE
  have hEeq : E = {x1, x2} := by
    symm; apply Finset.eq_of_subset_of_card_le
    · intro z hz; simp at hz; rcases hz with rfl | rfl <;> assumption
    · rw [Finset.card_pair hx12, h2 E hE]
  -- Now every member of F must meet {w, x1}, {w, x2}, {x1, x2}, so lies in {E1, E2, E}
  have hsub : F ⊆ {E1, E2, E} := by
    intro G hG
    simp only [Finset.mem_insert, Finset.mem_singleton]
    by_cases hwG : w ∈ G
    · rcases Finset.not_disjoint_iff.1 (hint G hG E hE) with ⟨z, hzG, hzE⟩
      rw [hEeq] at hzE; simp at hzE
      rcases hzE with rfl | rfl
      · left; rw [hE1eq]; symm; apply Finset.eq_of_subset_of_card_le
        · intro t ht; simp at ht; rcases ht with rfl | rfl <;> assumption
        · rw [Finset.card_pair hx1w.symm, h2 G hG]
      · right; left; rw [hE2eq]; symm; apply Finset.eq_of_subset_of_card_le
        · intro t ht; simp at ht; rcases ht with rfl | rfl <;> assumption
        · rw [Finset.card_pair hx2w.symm, h2 G hG]
    · right; right
      have hx1G : x1 ∈ G := by
        rcases Finset.not_disjoint_iff.1 (hint G hG E1 hE1) with ⟨z, hzG, hz1⟩
        rw [hE1eq] at hz1; simp at hz1
        rcases hz1 with rfl | rfl; exact absurd hzG hwG; exact hzG
      have hx2G : x2 ∈ G := by
        rcases Finset.not_disjoint_iff.1 (hint G hG E2 hE2) with ⟨z, hzG, hz2⟩
        rw [hE2eq] at hz2; simp at hz2
        rcases hz2 with rfl | rfl; exact absurd hzG hwG; exact hzG
      rw [hEeq]; symm; apply Finset.eq_of_subset_of_card_le
      · intro t ht; simp at ht; rcases ht with rfl | rfl <;> assumption
      · rw [Finset.card_pair hx12, h2 G hG]
  have hle3 : #F ≤ 3 := le_trans (Finset.card_le_card hsub) (by
    calc #({E1, E2, E} : Finset _) ≤ #({E2, E} : Finset _) + 1 := Finset.card_insert_le _ _
      _ ≤ 2 + 1 := Nat.add_le_add_right Finset.card_le_two 1
      _ = 3 := rfl)
  omega

/-- Any intersecting family of 2-subsets each meeting two disjoint 2-sets P, Q has size <= 2. -/
private lemma intersecting_k22_le_two {α : Type*} [DecidableEq α]
    (F : Finset (Finset α)) (P Q : Finset α) (hP : #P = 2) (hQ : #Q = 2) (hdjPQ : Disjoint P Q)
    (h2 : ∀ E ∈ F, #E = 2)
    (hmeets : ∀ E ∈ F, ¬ Disjoint E P ∧ ¬ Disjoint E Q)
    (hint : ∀ E1 ∈ F, ∀ E2 ∈ F, ¬ Disjoint E1 E2) :
    #F ≤ 2 := by
  classical
  by_contra hgt
  obtain ⟨E1, hE1, E2, hE2, h12⟩ := Finset.one_lt_card.1 (by omega : 1 < #F)
  obtain ⟨E3, hE3⟩ := Finset.card_pos.1 (by
    have : #((F.erase E1).erase E2) = #F - 2 := by
      rw [Finset.card_erase_of_mem (Finset.mem_erase.2 ⟨h12.symm, hE2⟩),
        Finset.card_erase_of_mem hE1]; omega
    omega : 0 < #((F.erase E1).erase E2))
  have h32 : E3 ≠ E2 := (Finset.mem_erase.1 hE3).1
  have h31 : E3 ≠ E1 := (Finset.mem_erase.1 (Finset.mem_erase.1 hE3).2).1
  have hE3M : E3 ∈ F := (Finset.mem_erase.1 (Finset.mem_erase.1 hE3).2).2
  have hshape : ∀ E0 ∈ F, ∃ p ∈ P, ∃ q ∈ Q, E0 = {p, q} := by
    intro E0 hE0
    rcases Finset.not_disjoint_iff.1 (hmeets E0 hE0).1 with ⟨p, hpE, hpP⟩
    rcases Finset.not_disjoint_iff.1 (hmeets E0 hE0).2 with ⟨q, hqE, hqQ⟩
    have hpq : p ≠ q := fun h => Finset.disjoint_left.1 hdjPQ hpP (h ▸ hqQ)
    refine ⟨p, hpP, q, hqQ, ?_⟩
    symm; apply Finset.eq_of_subset_of_card_le
    · intro x hx; simp at hx; rcases hx with rfl | rfl <;> assumption
    · rw [Finset.card_pair hpq, h2 E0 hE0]
  obtain ⟨p1, hp1, q1, hq1, hE1eq⟩ := hshape E1 hE1
  obtain ⟨p2, hp2, q2, hq2, hE2eq⟩ := hshape E2 hE2
  obtain ⟨p3, hp3, q3, hq3, hE3eq⟩ := hshape E3 hE3M
  have hmeet : ∀ {pa qa pb qb}, pa ∈ P → qa ∈ Q → pb ∈ P → qb ∈ Q →
      ¬ Disjoint ({pa, qa} : Finset _) ({pb, qb} : Finset _) → pa = pb ∨ qa = qb := by
    intro pa qa pb qb hpa hqa hpb hqb hnd
    rcases Finset.not_disjoint_iff.1 hnd with ⟨x, hx1, hx2⟩
    simp at hx1 hx2
    rcases hx1 with rfl | rfl <;> rcases hx2 with rfl | rfl
    · exact Or.inl rfl
    · exact absurd hqb (Finset.disjoint_left.1 hdjPQ hpa)
    · exact absurd hqa (Finset.disjoint_left.1 hdjPQ hpb)
    · exact Or.inr rfl
  have m12 := hmeet hp1 hq1 hp2 hq2 (hE1eq ▸ hE2eq ▸ hint E1 hE1 E2 hE2)
  have m13 := hmeet hp1 hq1 hp3 hq3 (hE1eq ▸ hE3eq ▸ hint E1 hE1 E3 hE3M)
  have m23 := hmeet hp2 hq2 hp3 hq3 (hE2eq ▸ hE3eq ▸ hint E2 hE2 E3 hE3M)
  have h3in2 : ∀ {S : Finset α}, #S = 2 →
      ∀ x ∈ S, ∀ y ∈ S, ∀ z ∈ S, x = y ∨ x = z ∨ y = z := by
    intro S hS x hx y hy z hz
    obtain ⟨w, _, hSeq⟩ := pair_eq_of_mem_of_card_two hS hx
    rw [hSeq] at hy hz; simp at hy hz
    rcases hy with rfl | rfl <;> rcases hz with rfl | rfl <;> tauto
  rcases m12 with hp12 | hq12
  · have hq12_ne : q1 ≠ q2 := fun h => h12 (by rw [hE1eq, hE2eq, hp12, h])
    rcases h3in2 hQ q1 hq1 q2 hq2 q3 hq3 with h | h | h
    · exact hq12_ne h
    · have hp31 : p3 ≠ p1 := fun hp => h31 (by rw [hE3eq, hE1eq, hp, h])
      rcases m23 with hp23 | hq23
      · exact hp31 (hp23.symm.trans hp12.symm)
      · exact hq12_ne (h.trans hq23.symm)
    · have hp32 : p3 ≠ p2 := fun hp => h32 (by rw [hE3eq, hE2eq, hp, h])
      rcases m13 with hp13 | hq13
      · exact hp32 (hp13.symm.trans hp12)
      · exact hq12_ne (hq13.trans h.symm)
  · have hp12_ne : p1 ≠ p2 := fun h => h12 (by rw [hE1eq, hE2eq, h, hq12])
    rcases h3in2 hP p1 hp1 p2 hp2 p3 hp3 with h | h | h
    · exact hp12_ne h
    · have hq31 : q3 ≠ q1 := fun hq => h31 (by rw [hE3eq, hE1eq, h, hq])
      rcases m23 with hp23 | hq23
      · exact hp12_ne (h.trans hp23.symm)
      · exact hq31 (hq23.symm.trans hq12.symm)
    · have hq32 : q3 ≠ q2 := fun hq => h32 (by rw [hE3eq, hE2eq, h, hq])
      rcases m13 with hp13 | hq13
      · exact hp12_ne (hp13.trans h.symm)
      · exact hq32 (hq13.symm.trans hq12)

private lemma nat_balanced_comb_bound (e o : ℕ) (he : 2 ≤ e) (heo : e ≤ o) (h6 : 6 ≤ e + o) :
    (e + o) * (e + o - 1) = e * (e - 1) + o * (o - 1) + 2 * e * o ∧
      max 9 (2 * o + 1) + (2 * (e + o) - 5) ≤ 2 * e * o := by
  constructor
  · have h1 : e * (e - 1) + e = e * e := by
      cases e with | zero => simp | succ k => simp [Nat.mul_succ]
    have h2 : o * (o - 1) + o = o * o := by
      cases o with | zero => simp | succ k => simp [Nat.mul_succ]
    have h3 : (e + o) * (e + o - 1) + (e + o) = (e + o) * (e + o) := by
      cases h : e + o with | zero => simp | succ k => simp [Nat.mul_succ]
    nlinarith
  · by_cases he2 : e = 2
    · subst he2
      have ho4 : 4 ≤ o := by omega
      rw [max_eq_right (by omega : 9 ≤ 2 * o + 1)]
      omega
    · have he3 : 3 ≤ e := by omega
      have ho3 : 3 ≤ o := by omega
      have hprod : 3 * o ≤ e * o := Nat.mul_le_mul_right o he3
      have hprod2 : 2 * e * o ≥ 2 * o + 2 * e + 2 * o := by nlinarith
      rcases le_total 9 (2 * o + 1) with h | h
      · rw [max_eq_right h]; omega
      · rw [max_eq_left h]; omega

/-- Balanced parity U-edge lower bound: every balanced antipodal-free valid n-set (n >= 6)
modulo an even N = 2M has U_ord >= 2n - 4. -/
private lemma balanced_U_ord_lower_bound {M : ℕ} (hM : 0 < M) {A : Finset (ZMod (2 * M))}
    (hv : IsValidMod A) (hinj2 : Set.InjOn (fun x => 2 * x) (A : Set (ZMod (2 * M))))
    (hn6 : 6 ≤ #A)
    (he2 : 2 ≤ #(A.filter fun a => a.val % 2 = 0))
    (ho2 : 2 ≤ #(A.filter fun a => a.val % 2 = 1)) :
    2 * #A - 4 ≤ #(A.offDiag.filter fun p => ¬ ∃ u ∈ A, ∃ v ∈ A, 2 * (p.1 - p.2) = u - v) := by
  classical
  have : NeZero (2 * M) := ⟨by omega⟩
  -- WLOG #(even) ≤ #(odd) by translating by 1 if needed
  wlog hle_eo : #(A.filter fun a => a.val % 2 = 0) ≤ #(A.filter fun a => a.val % 2 = 1) generalizing A
  · let A' := A.image (fun x => x + (1 : ZMod (2 * M)))
    have hinj1 : Function.Injective (fun x : ZMod (2 * M) => x + 1) := fun a b h => by linear_combination h
    have hcard' : #A' = #A := Finset.card_image_of_injective A hinj1
    have hv' : IsValidMod A' := isValidMod_translate hv 1
    have hinj2' : Set.InjOn (fun x => 2 * x) (A' : Set (ZMod (2 * M))) := by
      intro x hx y hy hxy
      rcases Finset.mem_image.1 hx with ⟨a, ha, rfl⟩
      rcases Finset.mem_image.1 hy with ⟨b, hb, rfl⟩
      have hab := hinj2 ha hb (by linear_combination hxy)
      rw [hab]
    have hval1 : (1 : ZMod (2 * M)).val % 2 = 1 := by
      rw [ZMod.val_one_eq_one_mod, Nat.mod_eq_of_lt (by omega : 1 < 2 * M)]
    have hsw0 : #(A'.filter fun a => a.val % 2 = 0) = #(A.filter fun a => a.val % 2 = 1) := by
      have : A'.filter (fun a => a.val % 2 = 0) = (A.filter fun a => a.val % 2 = 1).image (· + 1) := by
        ext x; simp only [Finset.mem_filter, Finset.mem_image, A']
        constructor
        · rintro ⟨⟨a, ha, rfl⟩, hx0⟩
          refine ⟨a, ⟨ha, ?_⟩, rfl⟩
          rw [zmod_two_mul_val_mod_two hM] at hx0; omega
        · rintro ⟨a, ⟨ha, ha1⟩, rfl⟩
          refine ⟨⟨a, ha, rfl⟩, ?_⟩
          rw [zmod_two_mul_val_mod_two hM]; omega
      rw [this, Finset.card_image_of_injective _ hinj1]
    have hsw1 : #(A'.filter fun a => a.val % 2 = 1) = #(A.filter fun a => a.val % 2 = 0) := by
      have : A'.filter (fun a => a.val % 2 = 1) = (A.filter fun a => a.val % 2 = 0).image (· + 1) := by
        ext x; simp only [Finset.mem_filter, Finset.mem_image, A']
        constructor
        · rintro ⟨⟨a, ha, rfl⟩, hx1⟩
          refine ⟨a, ⟨ha, ?_⟩, rfl⟩
          rw [zmod_two_mul_val_mod_two hM] at hx1; omega
        · rintro ⟨a, ⟨ha, ha0⟩, rfl⟩
          refine ⟨⟨a, ha, rfl⟩, ?_⟩
          rw [zmod_two_mul_val_mod_two hM]; omega
      rw [this, Finset.card_image_of_injective _ hinj1]
    have hUeq : #(A'.offDiag.filter fun p => ¬ ∃ u ∈ A', ∃ v ∈ A', 2 * (p.1 - p.2) = u - v) =
        #(A.offDiag.filter fun p => ¬ ∃ u ∈ A, ∃ v ∈ A, 2 * (p.1 - p.2) = u - v) := by
      have hbi : (A'.offDiag.filter fun p => ¬ ∃ u ∈ A', ∃ v ∈ A', 2 * (p.1 - p.2) = u - v) =
          (A.offDiag.filter fun p => ¬ ∃ u ∈ A, ∃ v ∈ A, 2 * (p.1 - p.2) = u - v).image
            (fun p => (p.1 + 1, p.2 + 1)) := by
        ext ⟨x, y⟩; simp only [Finset.mem_filter, Finset.mem_offDiag, Finset.mem_image, A']
        constructor
        · rintro ⟨⟨⟨a, ha, rfl⟩, ⟨b, hb, rfl⟩, hne⟩, hU⟩
          refine ⟨(a, b), ⟨⟨ha, hb, fun h => hne (by dsimp at h; rw [h])⟩, ?_⟩, rfl⟩
          rintro ⟨u, hu, v, hvA, heq⟩
          exact hU ⟨u + 1, ⟨u, hu, rfl⟩, v + 1, ⟨v, hvA, rfl⟩, by linear_combination heq⟩
        · rintro ⟨⟨a, b⟩, ⟨⟨ha, hb, hne⟩, hU⟩, heq⟩
          rcases Prod.mk.inj heq with ⟨rfl, rfl⟩
          refine ⟨⟨⟨a, ha, rfl⟩, ⟨b, hb, rfl⟩, fun h => hne (hinj1 h)⟩, ?_⟩
          rintro ⟨u, ⟨u0, hu0, rfl⟩, v, ⟨v0, hv0, rfl⟩, heq2⟩
          exact hU ⟨u0, hu0, v0, hv0, by linear_combination heq2⟩
      rw [hbi, Finset.card_image_of_injective _ (fun p q h =>
        Prod.ext (hinj1 (Prod.mk.inj h).1) (hinj1 (Prod.mk.inj h).2))]
    have hres := this hv' hinj2' (by omega) (by omega) (by omega) (by omega)
    rw [hcard', hUeq] at hres
    exact hres
  let E := A.filter fun a => a.val % 2 = 0
  let O := A.filter fun a => a.val % 2 = 1
  have hEO_dj : Disjoint E O := by
    rw [Finset.disjoint_left]; intro x h1 h2
    have a1 := (Finset.mem_filter.1 h1).2; have a2 := (Finset.mem_filter.1 h2).2; omega
  have hEO_cov : E ∪ O = A := by
    ext x; simp only [Finset.mem_union, Finset.mem_filter, E, O]
    constructor
    · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
    · intro hx; rcases Nat.mod_two_eq_zero_or_one x.val with h | h
      · exact Or.inl ⟨hx, h⟩
      · exact Or.inr ⟨hx, h⟩
  have hEO_sum : #E + #O = #A := by rw [← Finset.card_union_of_disjoint hEO_dj, hEO_cov]
  let P_L : ZMod (2 * M) × ZMod (2 * M) → Prop :=
    fun p => ∃ u ∈ A, ∃ v ∈ A, 2 * (p.1 - p.2) = u - v
  let L_ord := A.offDiag.filter P_L
  let U_ord := A.offDiag.filter (fun p => ¬ P_L p)
  have hLU : #L_ord + #U_ord = #A * (#A - 1) := by
    have h1 := Finset.card_filter_add_card_filter_not (s := A.offDiag) P_L
    change #L_ord + #U_ord = #A.offDiag at h1
    rw [Finset.offDiag_card, mul_self_sub_self] at h1
    exact h1
  -- Even nonzero differences D_even = (E.offDiag ∪ O.offDiag).image (fun p => p.1 - p.2)
  let SameP := E.offDiag ∪ O.offDiag
  let D_even := SameP.image (fun p => p.1 - p.2)
  have hDeven_card : #D_even ≤ #E * (#E - 1) + #O * (#O - 1) := by
    calc #D_even ≤ #SameP := Finset.card_image_le
      _ ≤ #E.offDiag + #O.offDiag := Finset.card_union_le _ _
      _ = #E * (#E - 1) + #O * (#O - 1) := by
        rw [Finset.offDiag_card, Finset.offDiag_card]
        have h1 : #E * #E - #E = #E * (#E - 1) := by
          cases h : #E with
          | zero => simp
          | succ k => simp [Nat.mul_succ]
        have h2 : #O * #O - #O = #O * (#O - 1) := by
          cases h : #O with
          | zero => simp
          | succ k => simp [Nat.mul_succ]
        rw [h1, h2]
  -- Every p ∈ L_ord maps under f(p) = 2 * (p.1 - p.2) into D_even
  let f : ZMod (2 * M) × ZMod (2 * M) → ZMod (2 * M) := fun p => 2 * (p.1 - p.2)
  have hf_maps : ∀ p ∈ L_ord, f p ∈ D_even := by
    intro p hp
    rcases Finset.mem_filter.1 hp with ⟨hpO, ⟨u, hu, v, hvA, heq⟩⟩
    rcases Finset.mem_offDiag.1 hpO with ⟨hp1, hp2, hne⟩
    have huv : u ≠ v := by
      intro h; subst h; exact hne (hinj2 hp1 hp2 (by linear_combination heq))
    have hpar : u.val % 2 = v.val % 2 := by
      have h1 : u = v + 2 * (p.1 - p.2) := by linear_combination -heq
      have h2 := zmod_two_mul_val_mod_two hM v (2 * (p.1 - p.2))
      have h3 := zmod_two_mul_parity_zero hM (p.1 - p.2)
      rw [← h1] at h2; omega
    refine Finset.mem_image.2 ⟨(u, v), ?_, heq.symm⟩
    rcases Nat.mod_two_eq_zero_or_one u.val with h0 | h1
    · exact Finset.mem_union_left _ (Finset.mem_offDiag.2
        ⟨Finset.mem_filter.2 ⟨hu, h0⟩, Finset.mem_filter.2 ⟨hvA, hpar.symm.trans h0⟩, huv⟩)
    · exact Finset.mem_union_right _ (Finset.mem_offDiag.2
        ⟨Finset.mem_filter.2 ⟨hu, h1⟩, Finset.mem_filter.2 ⟨hvA, hpar.symm.trans h1⟩, huv⟩)
  -- Each fiber of f on L_ord has size ≤ 2
  have hfib_le2 : ∀ d ∈ D_even, #(L_ord.filter fun p => f p = d) ≤ 2 := by
    intro d _
    let Fib := L_ord.filter fun p => f p = d
    change #Fib ≤ 2
    by_contra hgt
    obtain ⟨p1, hp1, p2, hp2, h12⟩ := Finset.one_lt_card.1 (by omega : 1 < #Fib)
    obtain ⟨p3, hp3⟩ := Finset.card_pos.1 (by
      have : #((Fib.erase p1).erase p2) = #Fib - 2 := by
        rw [Finset.card_erase_of_mem (Finset.mem_erase.2 ⟨h12.symm, hp2⟩),
          Finset.card_erase_of_mem hp1]; omega
      omega : 0 < #((Fib.erase p1).erase p2))
    have h32 : p3 ≠ p2 := (Finset.mem_erase.1 hp3).1
    have h31 : p3 ≠ p1 := (Finset.mem_erase.1 (Finset.mem_erase.1 hp3).2).1
    have hp3F : p3 ∈ Fib := (Finset.mem_erase.1 (Finset.mem_erase.1 hp3).2).2
    have hdiff_ne : ∀ q1 q2 : ZMod (2 * M) × ZMod (2 * M), q1 ∈ Fib → q2 ∈ Fib → q1 ≠ q2 →
        q1.1 - q1.2 ≠ q2.1 - q2.2 := by
      intro q1 q2 hq1 hq2 hne heq
      have o1 := Finset.mem_offDiag.1 (Finset.mem_filter.1 (Finset.mem_filter.1 hq1).1).1
      have o2 := Finset.mem_offDiag.1 (Finset.mem_filter.1 (Finset.mem_filter.1 hq2).1).1
      have hdi := diff_inj hv hinj2 o1.1 o1.2.1 o2.1 o2.2.1 o1.2.2 heq
      exact hne (Prod.ext hdi.1 hdi.2)
    have hf1 : f p1 = d := (Finset.mem_filter.1 hp1).2
    have hf2 : f p2 = d := (Finset.mem_filter.1 hp2).2
    have hf3 : f p3 = d := (Finset.mem_filter.1 hp3F).2
    have h12M : p2.1 - p2.2 = p1.1 - p1.2 + (M : ZMod (2 * M)) :=
      ((zmod_two_mul_eq_iff hM _ _).1 (hf2.trans hf1.symm)).resolve_left (hdiff_ne p2 p1 hp2 hp1 h12.symm)
    have h13M : p3.1 - p3.2 = p1.1 - p1.2 + (M : ZMod (2 * M)) :=
      ((zmod_two_mul_eq_iff hM _ _).1 (hf3.trans hf1.symm)).resolve_left (hdiff_ne p3 p1 hp3F hp1 h31)
    exact hdiff_ne p2 p3 hp2 hp3F h32.symm (h12M.trans h13M.symm)
  let T2 := D_even.filter fun d => #(L_ord.filter fun p => f p = d) = 2
  have hL_le_Deven_T2 : #L_ord ≤ #D_even + #T2 := by
    have hpart : #L_ord = ∑ d ∈ D_even, #(L_ord.filter fun p => f p = d) := by
      rw [← Finset.card_biUnion]
      · congr 1; ext p; simp only [Finset.mem_biUnion, Finset.mem_filter]
        exact ⟨fun hp => ⟨f p, hf_maps p hp, hp, rfl⟩, fun ⟨_, _, hp, _⟩ => hp⟩
      · intro d1 _ d2 _ hne
        rw [Function.onFun, Finset.disjoint_left]; intro p h1 h2
        exact hne ((Finset.mem_filter.1 h1).2.symm.trans (Finset.mem_filter.1 h2).2)
    rw [hpart]
    have hle_sum : ∑ d ∈ D_even, #(L_ord.filter fun p => f p = d) ≤
        ∑ d ∈ D_even, (1 + if #(L_ord.filter fun p => f p = d) = 2 then (1 : ℕ) else 0) := by
      refine Finset.sum_le_sum fun d hd => ?_
      have := hfib_le2 d hd
      split_ifs <;> omega
    calc ∑ d ∈ D_even, #(L_ord.filter fun p => f p = d)
        ≤ ∑ d ∈ D_even, (1 + if #(L_ord.filter fun p => f p = d) = 2 then (1 : ℕ) else 0) := hle_sum
      _ = #D_even + #T2 := by
        rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, mul_one,
          ← Finset.sum_filter, Finset.sum_const, smul_eq_mul, mul_one]
  -- Define Q_M = { (p1, p2) ∈ A.offDiag × A.offDiag : p1.1 + p2.2 = p2.1 + p1.2 + M }
  let Q_M := (A.offDiag ×ˢ A.offDiag).filter fun pq =>
    pq.1.1 + pq.2.2 = pq.2.1 + pq.1.2 + (M : ZMod (2 * M))
  have h2T2_le_QM : 2 * #T2 ≤ #Q_M := by
    let FibPairs : ZMod (2 * M) → Finset ((ZMod (2 * M) × ZMod (2 * M)) × (ZMod (2 * M) × ZMod (2 * M))) :=
      fun d => (L_ord.filter fun p => f p = d).offDiag
    have hcard_fp : ∀ d ∈ T2, #(FibPairs d) = 2 := by
      intro d hd
      have h2 : #(L_ord.filter fun p => f p = d) = 2 := (Finset.mem_filter.1 hd).2
      dsimp [FibPairs]; rw [Finset.offDiag_card, h2]
    have hdj_fp : Set.PairwiseDisjoint (T2 : Set (ZMod (2 * M))) FibPairs := by
      intro d1 _ d2 _ hne
      rw [Function.onFun, Finset.disjoint_left]
      intro pq h1 h2
      have hf1 : f pq.1 = d1 := (Finset.mem_filter.1 (Finset.mem_offDiag.1 h1).1).2
      have hf2 : f pq.1 = d2 := (Finset.mem_filter.1 (Finset.mem_offDiag.1 h2).1).2
      exact hne (hf1.symm.trans hf2)
    have hsub_qm : T2.biUnion FibPairs ⊆ Q_M := by
      intro pq hpq
      rcases Finset.mem_biUnion.1 hpq with ⟨d, _, hmem⟩
      rcases Finset.mem_offDiag.1 hmem with ⟨hp1, hp2, hne⟩
      have h1O := (Finset.mem_filter.1 (Finset.mem_filter.1 hp1).1).1
      have h2O := (Finset.mem_filter.1 (Finset.mem_filter.1 hp2).1).1
      have hf1 : f pq.1 = d := (Finset.mem_filter.1 hp1).2
      have hf2 : f pq.2 = d := (Finset.mem_filter.1 hp2).2
      have hdiff_ne : pq.1.1 - pq.1.2 ≠ pq.2.1 - pq.2.2 := by
        intro heq
        have o1 := Finset.mem_offDiag.1 h1O
        have o2 := Finset.mem_offDiag.1 h2O
        have hdi := diff_inj hv hinj2 o1.1 o1.2.1 o2.1 o2.2.1 o1.2.2 heq
        exact hne (Prod.ext hdi.1 hdi.2)
      have hMdiff := ((zmod_two_mul_eq_iff hM _ _).1 (hf1.trans hf2.symm)).resolve_left hdiff_ne
      exact Finset.mem_filter.2 ⟨Finset.mem_product.2 ⟨h1O, h2O⟩, by linear_combination hMdiff⟩
    calc 2 * #T2 = ∑ _d ∈ T2, 2 := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
      _ = ∑ d ∈ T2, #(FibPairs d) := (Finset.sum_congr rfl hcard_fp).symm
      _ = #(T2.biUnion FibPairs) := (Finset.card_biUnion hdj_fp).symm
      _ ≤ #Q_M := Finset.card_le_card hsub_qm
  -- Partition Q_M into Q0 (p1=q2 ∧ p2=q1), Q1a (p1=q2 ∧ p2≠q1), Q1b (p1≠q2 ∧ p2=q1), Q2 (p1≠q2 ∧ p2≠q1)
  let Q0 := Q_M.filter fun pq => pq.1.1 = pq.2.2 ∧ pq.2.1 = pq.1.2
  let Q1a := Q_M.filter fun pq => pq.1.1 = pq.2.2 ∧ pq.2.1 ≠ pq.1.2
  let Q1b := Q_M.filter fun pq => pq.1.1 ≠ pq.2.2 ∧ pq.2.1 = pq.1.2
  let Q2 := Q_M.filter fun pq => pq.1.1 ≠ pq.2.2 ∧ pq.2.1 ≠ pq.1.2
  have hQM_part : #Q_M = #Q0 + #Q1a + #Q1b + #Q2 := by
    have h1 := Finset.card_filter_add_card_filter_not (s := Q_M) (fun pq => pq.1.1 = pq.2.2)
    have h2 := Finset.card_filter_add_card_filter_not
      (s := Q_M.filter fun pq => pq.1.1 = pq.2.2) (fun pq => pq.2.1 = pq.1.2)
    have h3 := Finset.card_filter_add_card_filter_not
      (s := Q_M.filter fun pq => pq.1.1 ≠ pq.2.2) (fun pq => pq.2.1 = pq.1.2)
    have e0 : ((Q_M.filter fun pq => pq.1.1 = pq.2.2).filter fun pq => pq.2.1 = pq.1.2) = Q0 := by
      ext pq; simp [Q0, and_assoc]
    have e1a : ((Q_M.filter fun pq => pq.1.1 = pq.2.2).filter fun pq => ¬ pq.2.1 = pq.1.2) = Q1a := by
      ext pq; simp [Q1a, and_assoc]
    have e1b : ((Q_M.filter fun pq => pq.1.1 ≠ pq.2.2).filter fun pq => pq.2.1 = pq.1.2) = Q1b := by
      ext pq; simp [Q1b, and_assoc]
    have e2 : ((Q_M.filter fun pq => pq.1.1 ≠ pq.2.2).filter fun pq => ¬ pq.2.1 = pq.1.2) = Q2 := by
      ext pq; simp [Q2, and_assoc]
    change #(Q_M.filter fun pq => pq.1.1 = pq.2.2) + #(Q_M.filter fun pq => pq.1.1 ≠ pq.2.2) = #Q_M at h1
    rw [e0, e1a] at h2; rw [e1b, e2] at h3; omega
  -- Bound #Q0 ≤ 2
  have hQ0_le2 : #Q0 ≤ 2 := by
    by_cases h0e : Q0 = ∅
    · simp [h0e]
    obtain ⟨r0, hr0⟩ := Finset.nonempty_iff_ne_empty.2 h0e
    have hsub : Q0 ⊆ {r0, (r0.2, r0.1)} := by
      intro r hr
      simp only [Finset.mem_insert, Finset.mem_singleton]
      have h0eq := (Finset.mem_filter.1 (Finset.mem_filter.1 hr0).1).2
      have h0c := (Finset.mem_filter.1 hr0).2
      have h1eq := (Finset.mem_filter.1 (Finset.mem_filter.1 hr).1).2
      have h1c := (Finset.mem_filter.1 hr).2
      have h2eq : 2 * (r.1.1 - r.1.2) = 2 * (r0.1.1 - r0.1.2) := by
        rw [← h0c.1, h0c.2] at h0eq; rw [← h1c.1, h1c.2] at h1eq
        linear_combination h1eq - h0eq
      have hrO := Finset.mem_offDiag.1 (Finset.mem_product.1 (Finset.mem_filter.1 (Finset.mem_filter.1 hr).1).1).1
      have hr0O := Finset.mem_offDiag.1 (Finset.mem_product.1 (Finset.mem_filter.1 (Finset.mem_filter.1 hr0).1).1).1
      rcases (zmod_two_mul_eq_iff hM _ _).1 h2eq with heq | heq
      · left
        have hdi := diff_inj hv hinj2 hrO.1 hrO.2.1 hr0O.1 hr0O.2.1 hrO.2.2 heq
        exact Prod.ext (Prod.ext hdi.1 hdi.2)
          (Prod.ext (by rw [h1c.2, h0c.2, hdi.2]) (by rw [← h1c.1, ← h0c.1, hdi.1]))
      · right
        have hrev : r.1.1 - r.1.2 = r0.1.2 - r0.1.1 := by
          rw [← h0c.1, h0c.2] at h0eq
          linear_combination heq + h0eq + zmod_two_mul_M_eq_zero (M := M)
        have hdi := diff_inj hv hinj2 hrO.1 hrO.2.1 hr0O.2.1 hr0O.1 hrO.2.2 hrev
        exact Prod.ext
          (Prod.ext (by dsimp; rw [h0c.2]; exact hdi.1) (by dsimp; rw [← h0c.1]; exact hdi.2))
          (Prod.ext (by dsimp; rw [h1c.2]; exact hdi.2) (by dsimp; rw [← h1c.1]; exact hdi.1))
    exact le_trans (Finset.card_le_card hsub) Finset.card_le_two
  -- Define MAP_E = { E ∈ A.powersetCard 2 : ∃ y ∈ A, y ∉ E ∧ 2 * y = ∑ x ∈ E, x + M }
  let MAP_E := (A.powersetCard 2).filter fun E => ∃ y ∈ A, y ∉ E ∧ 2 * y = ∑ x ∈ E, x + (M : ZMod (2 * M))
  -- #Q1a = #Q1b ≤ 2 * #MAP_E
  have hQ1a_le : #Q1a ≤ 2 * #MAP_E := by
    have hmap : ∀ pq ∈ Q1a, ({pq.2.1, pq.1.2} : Finset (ZMod (2 * M))) ∈ MAP_E := by
      intro pq hpq
      rcases Finset.mem_filter.1 hpq with ⟨hQM, heq1, hne2⟩
      rcases Finset.mem_filter.1 hQM with ⟨hprod, hsum⟩
      rcases Finset.mem_product.1 hprod with ⟨hO1, hO2⟩
      rcases Finset.mem_offDiag.1 hO1 with ⟨hp1, hq1, hne1⟩
      rcases Finset.mem_offDiag.1 hO2 with ⟨hp2, hq2, hne2'⟩
      refine Finset.mem_filter.2 ⟨Finset.mem_powersetCard.2 ⟨?_, Finset.card_pair hne2⟩,
        pq.1.1, hp1, ?_, ?_⟩
      · intro x hx; simp at hx; rcases hx with rfl | rfl <;> assumption
      · simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
        exact ⟨by rw [heq1]; exact hne2'.symm, hne1⟩
      · rw [Finset.sum_pair hne2]; rw [← heq1] at hsum; linear_combination hsum
    have hpart : #Q1a = ∑ E ∈ MAP_E, #(Q1a.filter fun pq => ({pq.2.1, pq.1.2} : Finset _) = E) := by
      rw [← Finset.card_biUnion]
      · congr 1; ext pq; simp only [Finset.mem_biUnion, Finset.mem_filter]
        exact ⟨fun h => ⟨{pq.2.1, pq.1.2}, hmap pq h, h, rfl⟩, fun ⟨_, _, h, _⟩ => h⟩
      · intro E1 _ E2 _ hne
        rw [Function.onFun, Finset.disjoint_left]; intro pq h1 h2
        exact hne ((Finset.mem_filter.1 h1).2.symm.trans (Finset.mem_filter.1 h2).2)
    rw [hpart]
    calc ∑ E ∈ MAP_E, #(Q1a.filter fun pq => ({pq.2.1, pq.1.2} : Finset _) = E)
        ≤ ∑ _E ∈ MAP_E, 2 := by
          refine Finset.sum_le_sum fun E hE => ?_
          rcases Finset.mem_filter.1 hE with ⟨hE2, y0, hy0A, _, hy0eq⟩
          obtain ⟨u1, hu1⟩ := Finset.card_pos.1 (by rw [(Finset.mem_powersetCard.1 hE2).2]; omega)
          obtain ⟨u2, hu21, hEeq⟩ := pair_eq_of_mem_of_card_two (Finset.mem_powersetCard.1 hE2).2 hu1
          have hsub : (Q1a.filter fun pq => ({pq.2.1, pq.1.2} : Finset _) = E) ⊆
              {((y0, u1), (u2, y0)), ((y0, u2), (u1, y0))} := by
            intro pq hpq
            rcases Finset.mem_filter.1 hpq with ⟨hQ1, hpair⟩
            rcases Finset.mem_filter.1 hQ1 with ⟨hQM, heq1, hne2⟩
            rcases Finset.mem_filter.1 hQM with ⟨hprod, hsum⟩
            have hp1A : pq.1.1 ∈ A := (Finset.mem_offDiag.1 (Finset.mem_product.1 hprod).1).1
            have hy_eq : pq.1.1 = y0 := by
              apply hinj2 hp1A hy0A
              rw [← heq1] at hsum
              have hsp : ∑ x ∈ E, x = pq.2.1 + pq.1.2 := by rw [← hpair, Finset.sum_pair hne2]
              linear_combination hsum - hsp - hy0eq
            have hm1 : pq.2.1 ∈ E := by rw [← hpair]; simp
            have hm2 : pq.1.2 ∈ E := by rw [← hpair]; simp
            rw [hEeq] at hm1 hm2; simp only [Finset.mem_insert, Finset.mem_singleton] at hm1 hm2
            simp only [Finset.mem_insert, Finset.mem_singleton]
            rcases hm1 with hm1 | hm1 <;> rcases hm2 with hm2 | hm2
            · exact absurd (hm1.trans hm2.symm) hne2
            · right; exact Prod.ext (Prod.ext hy_eq hm2) (Prod.ext hm1 (heq1.symm.trans hy_eq))
            · left; exact Prod.ext (Prod.ext hy_eq hm2) (Prod.ext hm1 (heq1.symm.trans hy_eq))
            · exact absurd (hm1.trans hm2.symm) hne2
          exact le_trans (Finset.card_le_card hsub) Finset.card_le_two
      _ = 2 * #MAP_E := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
  have hQ1b_eq : #Q1b = #Q1a := by
    have hsw : Q1b = Q1a.image Prod.swap := by
      ext ⟨p1, p2⟩
      simp only [Finset.mem_filter, Finset.mem_image, Finset.mem_product, Q1b, Q1a, Q_M]
      constructor
      · rintro ⟨⟨⟨h1, h2⟩, hsum⟩, hne1, heq2⟩
        refine ⟨(p2, p1), ⟨⟨⟨h2, h1⟩, ?_⟩, heq2, hne1⟩, rfl⟩
        linear_combination -hsum - zmod_two_mul_M_eq_zero (M := M)
      · rintro ⟨⟨q1, q2⟩, ⟨⟨⟨h1, h2⟩, hsum⟩, heq1, hne2⟩, hsw'⟩
        rcases Prod.mk.inj hsw' with ⟨rfl, rfl⟩
        refine ⟨⟨⟨h2, h1⟩, ?_⟩, hne2, heq1⟩
        linear_combination -hsum - zmod_two_mul_M_eq_zero (M := M)
    rw [hsw, Finset.card_image_of_injective Q1a Prod.swap_injective]
  -- Define MPairs = { (P, Q) ∈ A.powersetCard 2 × A.powersetCard 2 : Disjoint P Q ∧ ∑ Q - ∑ P = M }
  let MPairs := ((A.powersetCard 2) ×ˢ (A.powersetCard 2)).filter fun pq =>
    Disjoint pq.1 pq.2 ∧ ∑ x ∈ pq.2, x - ∑ x ∈ pq.1, x = (M : ZMod (2 * M))
  have hMP_le2 : #MPairs ≤ 2 :=
    u_pair_le_two_of_two_mul_zero hv hinj2 (zmod_two_mul_M_eq_zero (M := M)) MPairs (fun pq hpq => by
      rcases Finset.mem_filter.1 hpq with ⟨hprod, hdj, hsum⟩
      rcases Finset.mem_product.1 hprod with ⟨h1, h2⟩
      exact ⟨h1, h2, hdj, hsum⟩)
  -- Each pq ∈ Q2 maps to ({pq.2.1, pq.1.2}, {pq.1.1, pq.2.2}) ∈ MPairs, at most 4 per element of MPairs!
  have hQ2_le : #Q2 ≤ 4 * #MPairs := by
    have hmap : ∀ pq ∈ Q2, (({pq.2.1, pq.1.2} : Finset (ZMod (2 * M))),
        ({pq.1.1, pq.2.2} : Finset (ZMod (2 * M)))) ∈ MPairs := by
      intro pq hpq
      rcases Finset.mem_filter.1 hpq with ⟨hQM, hne1, hne2⟩
      rcases Finset.mem_filter.1 hQM with ⟨hprod, hsum⟩
      rcases Finset.mem_product.1 hprod with ⟨hO1, hO2⟩
      rcases Finset.mem_offDiag.1 hO1 with ⟨hp1, hq1, hne_1⟩
      rcases Finset.mem_offDiag.1 hO2 with ⟨hp2, hq2, hne_2⟩
      have hP : ({pq.2.1, pq.1.2} : Finset _) ∈ A.powersetCard 2 :=
        Finset.mem_powersetCard.2 ⟨fun x hx => by simp at hx; rcases hx with rfl | rfl <;> assumption,
          Finset.card_pair hne2⟩
      have hQ : ({pq.1.1, pq.2.2} : Finset _) ∈ A.powersetCard 2 :=
        Finset.mem_powersetCard.2 ⟨fun x hx => by simp at hx; rcases hx with rfl | rfl <;> assumption,
          Finset.card_pair hne1⟩
      have hdiff : ∑ x ∈ ({pq.1.1, pq.2.2} : Finset _), x - ∑ x ∈ ({pq.2.1, pq.1.2} : Finset _), x =
          (M : ZMod (2 * M)) := by
        rw [Finset.sum_pair hne1, Finset.sum_pair hne2]; linear_combination hsum
      have hdj : Disjoint ({pq.2.1, pq.1.2} : Finset _) ({pq.1.1, pq.2.2} : Finset _) := by
        rw [Finset.disjoint_left]; intro x hx1 hx2
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx1 hx2
        rcases hx1 with rfl | rfl <;> rcases hx2 with h | h
        · have heq : pq.2.2 = pq.1.2 + (M : ZMod (2 * M)) := by rw [← h] at hsum; linear_combination hsum
          have h2eq : 2 * pq.2.2 = 2 * pq.1.2 := by
            linear_combination 2 * heq + zmod_two_mul_M_eq_zero (M := M)
          exact zmod_M_ne_zero hM (by rw [hinj2 hq2 hq1 h2eq] at heq; linear_combination -heq)
        · exact hne_2 h
        · exact hne_1 h.symm
        · have heq : pq.1.1 = pq.2.1 + (M : ZMod (2 * M)) := by rw [← h] at hsum; linear_combination hsum
          have h2eq : 2 * pq.1.1 = 2 * pq.2.1 := by
            linear_combination 2 * heq + zmod_two_mul_M_eq_zero (M := M)
          exact zmod_M_ne_zero hM (by rw [hinj2 hp1 hp2 h2eq] at heq; linear_combination -heq)
      exact Finset.mem_filter.2 ⟨Finset.mem_product.2 ⟨hP, hQ⟩, hdj, hdiff⟩
    have hpart : #Q2 = ∑ PQ ∈ MPairs,
        #(Q2.filter fun pq => (({pq.2.1, pq.1.2} : Finset _), ({pq.1.1, pq.2.2} : Finset _)) = PQ) := by
      rw [← Finset.card_biUnion]
      · congr 1; ext pq; simp only [Finset.mem_biUnion, Finset.mem_filter]
        exact ⟨fun h => ⟨({pq.2.1, pq.1.2}, {pq.1.1, pq.2.2}), hmap pq h, h, rfl⟩, fun ⟨_, _, h, _⟩ => h⟩
      · intro a _ b _ hne
        rw [Function.onFun, Finset.disjoint_left]; intro pq h1 h2
        exact hne ((Finset.mem_filter.1 h1).2.symm.trans (Finset.mem_filter.1 h2).2)
    rw [hpart]
    calc ∑ PQ ∈ MPairs, #(Q2.filter fun pq => (({pq.2.1, pq.1.2} : Finset _), ({pq.1.1, pq.2.2} : Finset _)) = PQ)
        ≤ ∑ _PQ ∈ MPairs, 4 := by
          refine Finset.sum_le_sum fun PQ hPQ => ?_
          rcases Finset.mem_filter.1 hPQ with ⟨hprod, _, _⟩
          rcases Finset.mem_product.1 hprod with ⟨hP, hQ⟩
          obtain ⟨a1, ha1⟩ := Finset.card_pos.1 (by rw [(Finset.mem_powersetCard.1 hP).2]; omega)
          obtain ⟨a2, _, hPeq⟩ := pair_eq_of_mem_of_card_two (Finset.mem_powersetCard.1 hP).2 ha1
          obtain ⟨b1, hb1⟩ := Finset.card_pos.1 (by rw [(Finset.mem_powersetCard.1 hQ).2]; omega)
          obtain ⟨b2, _, hQeq⟩ := pair_eq_of_mem_of_card_two (Finset.mem_powersetCard.1 hQ).2 hb1
          have hsub : (Q2.filter fun pq => (({pq.2.1, pq.1.2} : Finset _), ({pq.1.1, pq.2.2} : Finset _)) = PQ) ⊆
              {((b1, a1), (a2, b2)), ((b1, a2), (a1, b2)), ((b2, a1), (a2, b1)), ((b2, a2), (a1, b1))} := by
            intro pq hpq
            rcases Finset.mem_filter.1 hpq with ⟨hQ2m, hpeq⟩
            rcases Finset.mem_filter.1 hQ2m with ⟨_, hne1, hne2⟩
            have h1 := (Prod.mk.inj hpeq).1
            have h2 := (Prod.mk.inj hpeq).2
            have ha_21 : pq.2.1 ∈ PQ.1 := by rw [← h1]; simp
            have ha_12 : pq.1.2 ∈ PQ.1 := by rw [← h1]; simp
            have hb_11 : pq.1.1 ∈ PQ.2 := by rw [← h2]; simp
            have hb_22 : pq.2.2 ∈ PQ.2 := by rw [← h2]; simp
            rw [hPeq] at ha_21 ha_12; rw [hQeq] at hb_11 hb_22
            simp only [Finset.mem_insert, Finset.mem_singleton] at ha_21 ha_12 hb_11 hb_22 ⊢
            rcases hb_11 with hb11 | hb11 <;> rcases hb_22 with hb22 | hb22
            · exact absurd (hb11.trans hb22.symm) hne1
            · rcases ha_12 with ha12 | ha12 <;> rcases ha_21 with ha21 | ha21
              · exact absurd (ha21.trans ha12.symm) hne2
              · left; exact Prod.ext (Prod.ext hb11 ha12) (Prod.ext ha21 hb22)
              · right; left; exact Prod.ext (Prod.ext hb11 ha12) (Prod.ext ha21 hb22)
              · exact absurd (ha21.trans ha12.symm) hne2
            · rcases ha_12 with ha12 | ha12 <;> rcases ha_21 with ha21 | ha21
              · exact absurd (ha21.trans ha12.symm) hne2
              · right; right; left; exact Prod.ext (Prod.ext hb11 ha12) (Prod.ext ha21 hb22)
              · right; right; right; exact Prod.ext (Prod.ext hb11 ha12) (Prod.ext ha21 hb22)
              · exact absurd (ha21.trans ha12.symm) hne2
            · exact absurd (hb11.trans hb22.symm) hne1
          exact le_trans (Finset.card_le_card hsub) (by
            calc #({((b1, a1), (a2, b2)), ((b1, a2), (a1, b2)), ((b2, a1), (a2, b1)), ((b2, a2), (a1, b1))} : Finset _)
                ≤ #({((b1, a2), (a1, b2)), ((b2, a1), (a2, b1)), ((b2, a2), (a1, b1))} : Finset _) + 1 := Finset.card_insert_le _ _
              _ ≤ #({((b2, a1), (a2, b1)), ((b2, a2), (a1, b1))} : Finset _) + 1 + 1 := Nat.add_le_add_right (Finset.card_insert_le _ _) 1
              _ ≤ 2 + 1 + 1 := Nat.add_le_add_right (Nat.add_le_add_right Finset.card_le_two 1) 1
              _ = 4 := rfl)
      _ = 4 * #MPairs := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
  -- MAP_E is an intersecting family of 2-subsets!
  have hMAP_int : ∀ E1 ∈ MAP_E, ∀ E2 ∈ MAP_E, ¬ Disjoint E1 E2 := by
    intro E1 hE1 E2 hE2 hdj
    rcases Finset.mem_filter.1 hE1 with ⟨hE1_2, y1, hy1, _, heq1⟩
    rcases Finset.mem_filter.1 hE2 with ⟨hE2_2, y2, hy2, _, heq2⟩
    have hU4 : E1 ∪ E2 ∈ A.powersetCard 4 := by
      rw [Finset.mem_powersetCard]
      exact ⟨Finset.union_subset (Finset.mem_powersetCard.1 hE1_2).1 (Finset.mem_powersetCard.1 hE2_2).1,
        by rw [Finset.card_union_of_disjoint hdj, (Finset.mem_powersetCard.1 hE1_2).2,
          (Finset.mem_powersetCard.1 hE2_2).2]⟩
    apply no_two_plus_two_pair_eq_four hv hy1 hy2 hU4
    rw [Finset.sum_union hdj]
    linear_combination heq1 + heq2 + zmod_two_mul_M_eq_zero (M := M)
  have hO3 : 3 ≤ #O := by
    change #E ≤ #O at hle_eo
    omega
  -- Bound #Q_M ≤ max 18 (2 + 4 * #O)
  have hQM_le : #Q_M ≤ max 18 (2 + 4 * #O) := by
    by_cases hMP0 : #MPairs = 0
    · -- Case B: MPairs = ∅, so #Q2 = 0; bound #MAP_E ≤ #O using intersecting_pairs_star_or_le_three
      have hQ2_0 : #Q2 = 0 := by omega
      have hMAP_le_O : #MAP_E ≤ #O := by
        rcases intersecting_pairs_star_or_le_three MAP_E
            (fun E hE => (Finset.mem_powersetCard.1 (Finset.mem_filter.1 hE).1).2) hMAP_int with
          hle3 | ⟨w, hw⟩
        · omega
        · -- Every E ∈ MAP_E is {w, z} with z.val % 2 = (w.val + M) % 2
          let S_par := A.filter fun z => z.val % 2 = (w.val + M) % 2
          have hSpar_le : #S_par ≤ #O := by
            rcases Nat.mod_two_eq_zero_or_one (w.val + M) with h0 | h1
            · have : S_par = E := by ext z; simp [S_par, E, h0]
              rw [this]; exact hle_eo
            · have : S_par = O := by ext z; simp [S_par, O, h1]
              rw [this]
          have hsub : MAP_E ⊆ S_par.image (fun z => ({w, z} : Finset (ZMod (2 * M)))) := by
            intro E0 hE0
            rcases Finset.mem_filter.1 hE0 with ⟨hE0_2, y, _, _, heq⟩
            obtain ⟨z, hzw, hEeq⟩ := pair_eq_of_mem_of_card_two
              (Finset.mem_powersetCard.1 hE0_2).2 (hw E0 hE0)
            have hzA : z ∈ A := (Finset.mem_powersetCard.1 hE0_2).1 (by rw [hEeq]; simp)
            rw [hEeq, Finset.sum_pair hzw.symm] at heq
            have hpar : z.val % 2 = (w.val + M) % 2 := by
              have h0 := zmod_two_mul_parity_zero hM y
              rw [heq, zmod_two_mul_val_mod_two hM] at h0
              have h1 := zmod_two_mul_val_mod_two hM w z
              have hMval : (M : ZMod (2 * M)).val = M := by
                rw [ZMod.val_natCast, Nat.mod_eq_of_lt (by omega)]
              rw [hMval] at h0; omega
            exact Finset.mem_image.2 ⟨z, Finset.mem_filter.2 ⟨hzA, hpar⟩, hEeq.symm⟩
          calc #MAP_E ≤ #(S_par.image fun z => ({w, z} : Finset _)) := Finset.card_le_card hsub
            _ ≤ #S_par := Finset.card_image_le
            _ ≤ #O := hSpar_le
      have : #Q_M ≤ 2 + 4 * #O := by omega
      exact le_trans this (le_max_right _ _)
    · -- Case A: MPairs nonempty → #MAP_E ≤ 2 → #Q_M ≤ 2 + 8 + 8 = 18!
      obtain ⟨PQ, hPQ⟩ := Finset.card_pos.1 (by omega : 0 < #MPairs)
      rcases Finset.mem_filter.1 hPQ with ⟨hprod, hdjPQ, hsumPQ⟩
      rcases Finset.mem_product.1 hprod with ⟨hP2, hQ2'⟩
      have hMAP_meets : ∀ E0 ∈ MAP_E, ¬ Disjoint E0 PQ.1 ∧ ¬ Disjoint E0 PQ.2 := by
        intro E0 hE0
        rcases Finset.mem_filter.1 hE0 with ⟨hE0_2, y, hyA, _, heq⟩
        constructor
        · intro hdj
          have hU4 : E0 ∪ PQ.1 ∈ A.powersetCard 4 := by
            rw [Finset.mem_powersetCard]
            exact ⟨Finset.union_subset (Finset.mem_powersetCard.1 hE0_2).1 (Finset.mem_powersetCard.1 hP2).1,
              by rw [Finset.card_union_of_disjoint hdj, (Finset.mem_powersetCard.1 hE0_2).2,
                (Finset.mem_powersetCard.1 hP2).2]⟩
          apply no_two_plus_two_eq_four hv hyA hQ2' hU4
          rw [Finset.sum_union hdj]
          linear_combination heq + hsumPQ + zmod_two_mul_M_eq_zero (M := M)
        · intro hdj
          have hU4 : E0 ∪ PQ.2 ∈ A.powersetCard 4 := by
            rw [Finset.mem_powersetCard]
            exact ⟨Finset.union_subset (Finset.mem_powersetCard.1 hE0_2).1 (Finset.mem_powersetCard.1 hQ2').1,
              by rw [Finset.card_union_of_disjoint hdj, (Finset.mem_powersetCard.1 hE0_2).2,
                (Finset.mem_powersetCard.1 hQ2').2]⟩
          apply no_two_plus_two_eq_four hv hyA hP2 hU4
          rw [Finset.sum_union hdj]
          linear_combination heq - hsumPQ
      have hMAP_le2 : #MAP_E ≤ 2 :=
        intersecting_k22_le_two MAP_E PQ.1 PQ.2
          (Finset.mem_powersetCard.1 hP2).2 (Finset.mem_powersetCard.1 hQ2').2 hdjPQ
          (fun E hE => (Finset.mem_powersetCard.1 (Finset.mem_filter.1 hE).1).2)
          hMAP_meets hMAP_int
      have : #Q_M ≤ 18 := by omega
      exact le_trans this (le_max_left _ _)
  -- Now #T2 ≤ max 9 (2 * #O + 1), so #U_ord ≥ 2 * #E * #O - max 9 (2 * #O + 1) ≥ 2 * #A - 5!
  have hT2_le : #T2 ≤ max 9 (2 * #O + 1) := by
    have : 2 * #T2 ≤ max 18 (2 + 4 * #O) := le_trans h2T2_le_QM hQM_le
    rcases le_total 18 (2 + 4 * #O) with h | h
    · rw [max_eq_right h] at this
      have : #T2 ≤ 2 * #O + 1 := by omega
      exact le_trans this (le_max_right _ _)
    · rw [max_eq_left h] at this
      have : #T2 ≤ 9 := by omega
      exact le_trans this (le_max_left _ _)
  have hU_ge_odd : 2 * #A - 5 ≤ #U_ord := by
    have hnb := nat_balanced_comb_bound #E #O (by exact he2) (by exact hle_eo) (by omega)
    rw [hEO_sum] at hnb
    omega
  -- Finally, U_ord is even, so 2 * #A - 5 ≤ #U_ord implies 2 * #A - 4 ≤ #U_ord!
  have hU_even : Even #U_ord := by
    apply even_card_of_swap_inv
    rintro ⟨a, b⟩ hp
    rcases Finset.mem_filter.1 hp with ⟨hpO, hUa⟩
    rcases Finset.mem_offDiag.1 hpO with ⟨h1, h2, hne⟩
    refine ⟨Finset.mem_filter.2 ⟨Finset.mem_offDiag.2 ⟨h2, h1, hne.symm⟩, ?_⟩, ?_⟩
    · rintro ⟨u, hu, v, hvA, heq⟩
      exact hUa ⟨v, hvA, u, hu, by dsimp [Prod.swap] at heq; linear_combination -heq⟩
    · intro h; exact hne (Prod.mk.inj h).1.symm
  rcases hU_even with ⟨k, hk⟩
  change #U_ord = k + k at hk
  change 2 * #A - 4 ≤ #U_ord
  omega

end BalancedUEdges

end OMA.MinModulusEvenH1

open Finset Arxiv.«2607.08366» OMA.MinModulusEvenH1 in
theorem OMA.solution : OMA.R_Arxiv_2607_08366_min_modulus_R2_H2_R1_H3_R1.H1 := by
  intro N hN92 hN124 hNev A hA7 hinj2 he2 ho2 hv
  obtain ⟨M, rfl⟩ : ∃ M, N = 2 * M := ⟨N / 2, by omega⟩
  have hM : 0 < M := by omega
  have hU := OMA.MinModulusEvenH1.balanced_U_ord_lower_bound hM hv hinj2 (by omega) he2 ho2
  have h3A := OMA.MinModulusEvenH1.card_sum3_bound hv hinj2
  have h4A := OMA.MinModulusEvenH1.card_sum4_bound hv hinj2 (by omega)
  have h1 := OMA.MinModulusEvenH1.self_multiset_repr A
  have h2 := OMA.MinModulusEvenH1.add_multiset_repr h1 h1
  have h3 := OMA.MinModulusEvenH1.add_multiset_repr h2 h1
  have h4 := OMA.MinModulusEvenH1.add_multiset_repr h3 h1
  have hc := OMA.MinModulusEvenH1.complement_inter_le (by omega) hv (by omega : 3 + 4 = #A) h3 h4
  rw [hA7] at hU h3A h4A hc
  norm_num [Nat.choose] at hU h3A h4A hc
  omega
