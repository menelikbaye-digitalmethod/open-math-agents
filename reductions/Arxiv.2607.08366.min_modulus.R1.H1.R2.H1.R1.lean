import OMAReductions.R_Arxiv_2607_08366_min_modulus_R1_H1_R2

/-!
# Reduction of `R2.H1` (`n ∈ {9, 10}`, `|5A| ≥ ∑_{j=1}^5 C(n, j)`)

Proves the disjoint `5`-sumset decomposition `R5 ⊔ S5 ⊆ 5A` (where `S5 = A^{(5)}` sums and
`R5 = ⋃_{z ∈ A} (2z + A^{(3)})`), establishes second-moment Bonferroni lower bounds on `|R5|`
at `n = 9` (`k = 2, 3` line) and `n = 10` (`k = 3, 4` line), closes all instances with pairwise
`S_3` intersection sum `≤ 1494` (for `n = 9`) or `≤ 2580` (for `n = 10`), and reduces `R2.H1`
to the high-intersection `n = 9` and `n = 10` cases.
-/

namespace OMA.R_Arxiv_2607_08366_min_modulus_R1_H1_R2_H1_R1

open Finset Arxiv.«2607.08366»
open scoped Pointwise

section

private lemma finset_val_sum {α : Type*} [AddCommMonoid α] (s : Finset α) :
    s.val.sum = ∑ x ∈ s, x :=
  Finset.sum_val s

private lemma pair_eq_of_mem_of_card_two {α : Type*} [DecidableEq α] {P : Finset α} {a : α}
    (hP : #P = 2) (ha : a ∈ P) : ∃ b, b ≠ a ∧ P = {a, b} := by
  obtain ⟨b, hb, hba⟩ := Finset.exists_mem_ne (by omega : 1 < #P) a
  refine ⟨b, hba, ?_⟩
  symm
  apply Finset.eq_of_subset_of_card_le
  · intro x hx; simp at hx; rcases hx with rfl | rfl <;> assumption
  · rw [Finset.card_pair hba.symm, hP]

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

/-- Distinct `k`-subset sums of a valid set `A`. -/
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

/-- Second-moment Bonferroni inequality tight at multiplicities `m ∈ {2, 3}` (for `n = 9`). -/
private lemma bonferroni_23 {α β : Type*} [DecidableEq α] [DecidableEq β]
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

/-- Second-moment Bonferroni inequality tight at multiplicities `m ∈ {3, 4}` (for `n = 10`). -/
private lemma bonferroni_34 {α β : Type*} [DecidableEq α] [DecidableEq β]
    (A : Finset α) (F : α → Finset β) :
    6 * ∑ z ∈ A, #(F z) ≤ 12 * #(A.biUnion F) + ∑ p ∈ A.offDiag, #(F p.1 ∩ F p.2) := by
  classical
  rw [sum_card_eq_sum_deg, sum_offDiag_inter_eq_sum_deg_mul, Finset.mul_sum]
  have h12U : 12 * #(A.biUnion F) = ∑ _g ∈ A.biUnion F, 12 := by
    rw [Finset.sum_const, smul_eq_mul, mul_comm]
  rw [h12U, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun g _ => ?_
  set m := #(A.filter fun z => g ∈ F z)
  rcases m with _ | m
  · simp
  · rcases m with _ | m
    · simp
    · rcases m with _ | m
      · simp
      · rcases m with _ | m
        · simp
        · simp only [Nat.add_sub_cancel]; nlinarith

/-- Decomposition `R5 ⊔ S5 ⊆ 5A`: `S5` (sums of 5-subsets of `A`, cardinality `C(#A, 5)`)
and `R5 = ⋃_{z ∈ A} (2z + A^{(3)})` are disjoint subsets of `A + A + A + A + A`. -/
private lemma card_R5_add_choose5_le {N : ℕ} {A : Finset (ZMod N)} (hv : IsValidMod A) :
    #(A.biUnion fun z => (A.powersetCard 3).image fun P => 2 * z + ∑ x ∈ P, x) +
      (#A).choose 5 ≤ #(A + A + A + A + A) := by
  classical
  let S3 : ZMod N → Finset (ZMod N) := fun z =>
    (A.powersetCard 3).image (fun P => 2 * z + ∑ x ∈ P, x)
  let R5 := A.biUnion S3
  let S5 := (A.powersetCard 5).image (fun Q => ∑ x ∈ Q, x)
  have hdj : Disjoint R5 S5 := by
    rw [Finset.disjoint_left]
    intro g hg1 hg2
    rcases Finset.mem_biUnion.1 hg1 with ⟨z, hz, hgS⟩
    rcases Finset.mem_image.1 hgS with ⟨P, hP, rfl⟩
    rcases Finset.mem_image.1 hg2 with ⟨Q, hQ, hQsum⟩
    rw [Finset.mem_powersetCard] at hP hQ
    let M : Multiset (ZMod N) := z ::ₘ z ::ₘ P.val
    have hMA : ∀ x ∈ M, x ∈ A := by
      intro x hx
      simp [M] at hx
      rcases hx with rfl | hx
      · exact hz
      · exact hP.1 hx
    have hmeq := multiset_eq_of_valid hv M hMA Q hQ.1
      (by simp [M, hP.2, hQ.2])
      (by simp [M]; linear_combination -hQsum)
    have hcnt : M.count z = Q.val.count z := by rw [hmeq]
    have h1 : 2 ≤ M.count z := by simp [M]
    have h2 : Q.val.count z ≤ 1 := Multiset.nodup_iff_count_le_one.1 Q.nodup z
    omega
  have hsub : R5 ∪ S5 ⊆ A + A + A + A + A := by
    intro g hg
    rcases Finset.mem_union.1 hg with hg | hg
    · rcases Finset.mem_biUnion.1 hg with ⟨z, hz, hgS⟩
      rcases Finset.mem_image.1 hgS with ⟨P, hP, rfl⟩
      rw [Finset.mem_powersetCard] at hP
      obtain ⟨a, haP⟩ := Finset.card_pos.1 (by omega : 0 < #P)
      have hc1 : #(P.erase a) = 2 := by rw [Finset.card_erase_of_mem haP, hP.2]
      obtain ⟨b, hbP1⟩ := Finset.card_pos.1 (by omega : 0 < #(P.erase a))
      obtain ⟨c, hcb, hP1eq⟩ := pair_eq_of_mem_of_card_two hc1 hbP1
      have hPeq : P = insert a {b, c} := by rw [← hP1eq, Finset.insert_erase haP]
      have ha_not : a ∉ ({b, c} : Finset (ZMod N)) := by
        rw [← hP1eq]; exact Finset.notMem_erase a P
      rw [hPeq, Finset.sum_insert ha_not, Finset.sum_pair hcb.symm]
      have haA : a ∈ A := hP.1 haP
      have hbA : b ∈ A := hP.1 (Finset.mem_erase.1 hbP1).2
      have hcA : c ∈ A := hP.1 (Finset.mem_erase.1 (by rw [hP1eq]; simp)).2
      have hzz : z + z ∈ A + A := Finset.mem_add.2 ⟨z, hz, z, hz, rfl⟩
      have hzza : (z + z) + a ∈ A + A + A := Finset.mem_add.2 ⟨z + z, hzz, a, haA, rfl⟩
      have hzzab : ((z + z) + a) + b ∈ A + A + A + A :=
        Finset.mem_add.2 ⟨(z + z) + a, hzza, b, hbA, rfl⟩
      exact Finset.mem_add.2 ⟨((z + z) + a) + b, hzzab, c, hcA, by ring⟩
    · rcases Finset.mem_image.1 hg with ⟨Q, hQ, rfl⟩
      rw [Finset.mem_powersetCard] at hQ
      obtain ⟨a, haQ⟩ := Finset.card_pos.1 (by omega : 0 < #Q)
      have hc1 : #(Q.erase a) = 4 := by rw [Finset.card_erase_of_mem haQ, hQ.2]
      obtain ⟨b, hbQ1⟩ := Finset.card_pos.1 (by omega : 0 < #(Q.erase a))
      have hc2 : #((Q.erase a).erase b) = 3 := by rw [Finset.card_erase_of_mem hbQ1, hc1]
      obtain ⟨c, hcQ2⟩ := Finset.card_pos.1 (by omega : 0 < #((Q.erase a).erase b))
      have hc3 : #(((Q.erase a).erase b).erase c) = 2 := by rw [Finset.card_erase_of_mem hcQ2, hc2]
      obtain ⟨d, hdQ3⟩ := Finset.card_pos.1 (by omega : 0 < #(((Q.erase a).erase b).erase c))
      obtain ⟨e, hed, hQ3eq⟩ := pair_eq_of_mem_of_card_two hc3 hdQ3
      have hQ2eq : (Q.erase a).erase b = insert c {d, e} := by rw [← hQ3eq, Finset.insert_erase hcQ2]
      have hQ1eq : Q.erase a = insert b (insert c {d, e}) := by rw [← hQ2eq, Finset.insert_erase hbQ1]
      have hQeq : Q = insert a (insert b (insert c {d, e})) := by
        rw [← hQ1eq, Finset.insert_erase haQ]
      have hc_not : c ∉ ({d, e} : Finset (ZMod N)) := by
        rw [← hQ3eq]; exact Finset.notMem_erase c ((Q.erase a).erase b)
      have hb_not : b ∉ insert c ({d, e} : Finset (ZMod N)) := by
        rw [← hQ2eq]; exact Finset.notMem_erase b (Q.erase a)
      have ha_not : a ∉ insert b (insert c ({d, e} : Finset (ZMod N))) := by
        rw [← hQ1eq]; exact Finset.notMem_erase a Q
      rw [hQeq, Finset.sum_insert ha_not, Finset.sum_insert hb_not, Finset.sum_insert hc_not,
        Finset.sum_pair hed.symm]
      have haA : a ∈ A := hQ.1 haQ
      have hbA : b ∈ A := hQ.1 (Finset.mem_erase.1 hbQ1).2
      have hcA : c ∈ A := hQ.1 (Finset.mem_erase.1 (Finset.mem_erase.1 hcQ2).2).2
      have hdA : d ∈ A := hQ.1 (Finset.mem_erase.1 (Finset.mem_erase.1 (Finset.mem_erase.1 hdQ3).2).2).2
      have heA : e ∈ A :=
        hQ.1 (Finset.mem_erase.1 (Finset.mem_erase.1 (Finset.mem_erase.1 (by rw [hQ3eq]; simp)).2).2).2
      have hab : a + b ∈ A + A := Finset.mem_add.2 ⟨a, haA, b, hbA, rfl⟩
      have habc : (a + b) + c ∈ A + A + A := Finset.mem_add.2 ⟨a + b, hab, c, hcA, rfl⟩
      have habcd : ((a + b) + c) + d ∈ A + A + A + A :=
        Finset.mem_add.2 ⟨(a + b) + c, habc, d, hdA, rfl⟩
      exact Finset.mem_add.2 ⟨((a + b) + c) + d, habcd, e, heA, by ring⟩
  have hS5card : #S5 = (#A).choose 5 := card_powersetCard_sum hv 5
  calc #R5 + (#A).choose 5 = #R5 + #S5 := by rw [hS5card]
    _ = #(R5 ∪ S5) := (Finset.card_union_of_disjoint hdj).symm
    _ ≤ #(A + A + A + A + A) := Finset.card_le_card hsub

/-- Closes `n = 9` whenever the pairwise `S_3` intersection sum is at most `1494`. -/
private lemma bound_n9_of_inter_le {N : ℕ} {A : Finset (ZMod N)}
    (hA : #A = 9) (hv : IsValidMod A)
    (hinter : ∑ p ∈ A.offDiag,
      #(((A.powersetCard 3).image fun P => 2 * p.1 + ∑ x ∈ P, x) ∩
        ((A.powersetCard 3).image fun P => 2 * p.2 + ∑ x ∈ P, x)) ≤ 1494) :
    381 ≤ #(A + A + A + A + A) := by
  classical
  let S3 : ZMod N → Finset (ZMod N) := fun z =>
    (A.powersetCard 3).image (fun P => 2 * z + ∑ x ∈ P, x)
  have hS3card : ∀ z ∈ A, #(S3 z) = (#A).choose 3 := fun z _ => by
    rw [Finset.card_image_of_injOn]
    · exact Finset.card_powersetCard 3 A
    · intro P hP Q hQ heq
      exact subset_sum_inj hv 3 hP hQ (by linear_combination heq)
  have hsum : ∑ z ∈ A, #(S3 z) = 756 := by
    rw [Finset.sum_congr rfl hS3card, Finset.sum_const, smul_eq_mul, hA]
    decide
  have hbon := bonferroni_23 A S3
  rw [hsum] at hbon
  change ∑ p ∈ A.offDiag, #(S3 p.1 ∩ S3 p.2) ≤ 1494 at hinter
  have hR5 : 255 ≤ #(A.biUnion S3) := by omega
  have h5A := card_R5_add_choose5_le hv
  have hch5 : (#A).choose 5 = 126 := by rw [hA]; decide
  change #(A.biUnion S3) + (#A).choose 5 ≤ #(A + A + A + A + A) at h5A
  omega

/-- Closes `n = 10` whenever the pairwise `S_3` intersection sum is at most `2580`. -/
private lemma bound_n10_of_inter_le {N : ℕ} {A : Finset (ZMod N)}
    (hA : #A = 10) (hv : IsValidMod A)
    (hinter : ∑ p ∈ A.offDiag,
      #(((A.powersetCard 3).image fun P => 2 * p.1 + ∑ x ∈ P, x) ∩
        ((A.powersetCard 3).image fun P => 2 * p.2 + ∑ x ∈ P, x)) ≤ 2580) :
    637 ≤ #(A + A + A + A + A) := by
  classical
  let S3 : ZMod N → Finset (ZMod N) := fun z =>
    (A.powersetCard 3).image (fun P => 2 * z + ∑ x ∈ P, x)
  have hS3card : ∀ z ∈ A, #(S3 z) = (#A).choose 3 := fun z _ => by
    rw [Finset.card_image_of_injOn]
    · exact Finset.card_powersetCard 3 A
    · intro P hP Q hQ heq
      exact subset_sum_inj hv 3 hP hQ (by linear_combination heq)
  have hsum : ∑ z ∈ A, #(S3 z) = 1200 := by
    rw [Finset.sum_congr rfl hS3card, Finset.sum_const, smul_eq_mul, hA]
    decide
  have hbon := bonferroni_34 A S3
  rw [hsum] at hbon
  change ∑ p ∈ A.offDiag, #(S3 p.1 ∩ S3 p.2) ≤ 2580 at hinter
  have hR5 : 385 ≤ #(A.biUnion S3) := by omega
  have h5A := card_R5_add_choose5_le hv
  have hch5 : (#A).choose 5 = 252 := by rw [hA]; decide
  change #(A.biUnion S3) + (#A).choose 5 ≤ #(A + A + A + A + A) at h5A
  omega

end

/-- Remaining `n = 9` case with high pairwise `S_3` intersection sum (`> 1494`). -/
def H1 : Prop :=
  ∀ N : ℕ, N % 2 = 1 → ∀ A : Finset (ZMod N), #A = 9 → IsValidMod A →
    1494 < ∑ p ∈ A.offDiag,
      #(((A.powersetCard 3).image fun P => 2 * p.1 + ∑ x ∈ P, x) ∩
        ((A.powersetCard 3).image fun P => 2 * p.2 + ∑ x ∈ P, x)) →
    381 ≤ #(A + A + A + A + A)

/-- Remaining `n = 10` case with high pairwise `S_3` intersection sum (`> 2580`). -/
def H2 : Prop :=
  ∀ N : ℕ, N % 2 = 1 → ∀ A : Finset (ZMod N), #A = 10 → IsValidMod A →
    2580 < ∑ p ∈ A.offDiag,
      #(((A.powersetCard 3).image fun P => 2 * p.1 + ∑ x ∈ P, x) ∩
        ((A.powersetCard 3).image fun P => 2 * p.2 + ∑ x ∈ P, x)) →
    637 ≤ #(A + A + A + A + A)

/-- Reduces `R2.H1` (`n ∈ {9, 10}`) to the high-intersection regimes `H1` (`n = 9`) and
`H2` (`n = 10`) using the `R5 ⊔ S5 ⊆ 5A` decomposition and Bonferroni bounds. -/
theorem main : H1 → H2 → OMA.R_Arxiv_2607_08366_min_modulus_R1_H1_R2.H1 := by
  intro hH1 hH2 n N hn hodd A hA hv
  rcases hn with rfl | rfl
  · have hI : ∑ j ∈ Finset.Icc 1 5, Nat.choose 9 j = 381 := by decide
    rw [hI]
    by_cases hinter : ∑ p ∈ A.offDiag,
        #(((A.powersetCard 3).image fun P => 2 * p.1 + ∑ x ∈ P, x) ∩
          ((A.powersetCard 3).image fun P => 2 * p.2 + ∑ x ∈ P, x)) ≤ 1494
    · exact bound_n9_of_inter_le hA hv hinter
    · exact hH1 N hodd A hA hv (by omega)
  · have hI : ∑ j ∈ Finset.Icc 1 5, Nat.choose 10 j = 637 := by decide
    rw [hI]
    by_cases hinter : ∑ p ∈ A.offDiag,
        #(((A.powersetCard 3).image fun P => 2 * p.1 + ∑ x ∈ P, x) ∩
          ((A.powersetCard 3).image fun P => 2 * p.2 + ∑ x ∈ P, x)) ≤ 2580
    · exact bound_n10_of_inter_le hA hv hinter
    · exact hH2 N hodd A hA hv (by omega)

end OMA.R_Arxiv_2607_08366_min_modulus_R1_H1_R2_H1_R1
