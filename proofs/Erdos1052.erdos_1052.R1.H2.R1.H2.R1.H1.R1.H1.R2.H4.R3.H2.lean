import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R2_H4_R3

/-!
  The 991 branch of #67798 is impossible.
  The finite-ledger/path estimates are adapted from the cited merged parent;
  the disjoint smooth-set doubling and improved donor bounds are new.
-/


namespace E1052ExactDonors


private theorem eq_dyadic_tag {m q : ℕ} (hm : m ≠ 0) (hq : q.Prime)
    (hq2 : q ≠ 2) (hd : q ∣ m) (hsq : ¬ q ^ 2 ∣ m)
    (hsmall : ∀ l : ℕ, l.Prime → l ∣ m → l = 2 ∨ l = q) :
    ∃ k : ℕ, m = 2 ^ k * q := by
  obtain ⟨k, b, hb, hmb⟩ := Nat.exists_eq_two_pow_mul_odd hm
  have hbd : b ∣ m := hmb ▸ dvd_mul_left b (2 ^ k)
  have hqbd : q ∣ b := by
    rw [hmb] at hd
    exact (hq.dvd_mul.mp hd).resolve_left
      (fun h => hq2 (Nat.prime_eq_prime_of_dvd_pow hq Nat.prime_two h))
  obtain ⟨c, hc⟩ := hqbd
  have hc1 : c = 1 := by
    by_contra hc1
    obtain ⟨l, hl, hld⟩ := Nat.exists_prime_and_dvd hc1
    have hlb : l ∣ b := hld.trans (hc ▸ dvd_mul_left c q)
    rcases hsmall l hl (hlb.trans hbd) with h2 | hq'
    · apply (Nat.not_even_iff_odd.mpr hb)
      exact (even_iff_two_dvd).mpr (h2 ▸ hlb)
    · apply hsq
      rw [hq'] at hld
      obtain ⟨d, hd'⟩ := hld
      exact (show q ^ 2 ∣ b from ⟨d, by rw [hc, hd', pow_two, Nat.mul_assoc]⟩).trans hbd
  exact ⟨k, by simpa [hc, hc1] using hmb⟩

private theorem euclid_high_tag {m q l : ℕ} (hm : 0 < m)
    (hq : q.Prime) (hq2 : q ≠ 2) (hl : l.Prime)
    (hl2 : l ≠ 2) (hlq : l ≠ q)
    (he : 2 ∣ m) (hd : q ∣ m) (hld : l ∣ m) :
    2 * q * l ≤ m := by
  have hbase : 2 * q ∣ m :=
    Nat.Prime.dvd_mul_of_dvd_ne (Ne.symm hq2) Nat.prime_two hq he hd
  have hn : ¬ l ∣ 2 * q := by
    intro h
    rcases hl.dvd_mul.mp h with h | h
    · exact hl2 ((Nat.prime_dvd_prime_iff_eq hl Nat.prime_two).mp h)
    · exact hlq ((Nat.prime_dvd_prime_iff_eq hl hq).mp h)
  exact Nat.le_of_dvd hm
    (((hl.coprime_iff_not_dvd.mpr hn).symm).mul_dvd_of_dvd_of_dvd hbase hld)

private theorem twoCoprime19 : Nat.Coprime 2 19 := by decide +kernel
private theorem thirtyEightCoprime991 : Nat.Coprime 38 991 := by decide +kernel
private theorem evenSucc (p : ℕ) (h : Odd p) : 2 ∣ p+1 :=
  (h.add_odd odd_one).two_dvd
private theorem combine38 (p : ℕ) (a : 2 ∣ p+1) (b : 19 ∣ p+1) : 38 ∣ p+1 := by
  have h := twoCoprime19.mul_dvd_of_dvd_of_dvd a b
  simpa only [Nat.reduceMul] using h
private theorem combine37658 (p : ℕ) (a : 38 ∣ p+1) (b : 991 ∣ p+1) :
    37658 ∣ p+1 := by
  have h := thirtyEightCoprime991.mul_dvd_of_dvd_of_dvd a b
  simpa only [Nat.reduceMul] using h
private theorem removeSucc37658 (p : ℕ) (a : 37658 ∣ p+1) : 37657 ≤ p := by
  have h := Nat.le_of_dvd (Nat.succ_pos p) a
  exact Nat.le_of_succ_le_succ h

theorem jointLower {p : ℕ} (hodd : Odd p) (h19 : 19 ∣ p + 1) (h991 : 991 ∣ p + 1) :
    37657 ≤ p :=
  removeSucc37658 p (combine37658 p (combine38 p (evenSucc p hodd) h19) h991)

set_option maxHeartbeats 1200000 in
set_option maxRecDepth 6000 in
theorem nineteenOnlyLower {p : ℕ} (hp : p.Prime) (hodd : Odd p) (hthree : p % 3 = 1)
    (h19 : 19 ∣ p + 1) (h991 : ¬ 991 ∣ p + 1) (h1919 : ¬ (19 : ℕ)^2 ∣ p + 1)
    (h37 : p ≠ 37) (h151 : p ≠ 151) (h607 : p ≠ 607)
    (hroster : ∀ l : ℕ, l.Prime → l ≠ 2 → l ∣ p + 1 → l = 19 ∨ l = 991 ∨ 2100 ≤ l) :
    79799 ≤ p := by
  by_contra! hh
  have he : 2 ∣ p + 1 := (hodd.add_odd odd_one).two_dvd
  have hs (l : ℕ) (hl : l.Prime) (hld : l ∣ p+1) : l = 2 ∨ l = 19 := by
    by_cases hl2 : l = 2
    · exact Or.inl hl2
    rcases hroster l hl hl2 hld with h | h | h
    · exact Or.inr h
    · exact False.elim (h991 (h ▸ hld))
    · have hl19 : l ≠ 19 := by omega
      have hb := euclid_high_tag (by omega : 0 < p+1)
        (by norm_num : Nat.Prime 19) (by decide : (19 : ℕ) ≠ 2) hl hl2 hl19 he h19 hld
      omega
  obtain ⟨k, hk⟩ := eq_dyadic_tag (by omega : p+1 ≠ 0)
    (by norm_num : Nat.Prime 19) (by decide : (19 : ℕ) ≠ 2) h19 h1919 hs
  have hkle : k ≤ 12 := by
    by_contra! hkl
    have ht := Nat.pow_le_pow_right (by decide : 0 < (2 : ℕ)) (show 13 ≤ k by omega)
    change 8192 ≤ 2^k at ht
    omega
  have hcases : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 ∨ k = 8 ∨ k = 9 ∨
      k = 10 ∨ k = 11 ∨ k = 12 := by omega
  rcases hcases with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp only [Nat.reducePow, Nat.reduceMul] at hk
  all_goals try omega
  · have heq : p = 2431 := by omega
    subst p
    have hx := hp.eq_one_or_self_of_dvd 11 (show 11 ∣ (2431:ℕ) from ⟨221,rfl⟩)
    omega
  · have heq : p = 9727 := by omega
    subst p
    have hx := hp.eq_one_or_self_of_dvd 71 (show 71 ∣ (9727:ℕ) from ⟨137,rfl⟩)
    omega
  · have heq : p = 38911 := by omega
    subst p
    have hx := hp.eq_one_or_self_of_dvd 167 (show 167 ∣ (38911:ℕ) from ⟨233,rfl⟩)
    omega

set_option maxHeartbeats 1200000 in
set_option maxRecDepth 6000 in
theorem nineNineOneLower {p : ℕ} (hp : p.Prime) (hodd : Odd p) (hthree : p % 3 = 1)
    (h991 : 991 ∣ p + 1) (h991991 : ¬ (991 : ℕ)^2 ∣ p + 1)
    (hroster : ∀ l : ℕ, l.Prime → l ≠ 2 → l ∣ p + 1 → l = 19 ∨ l = 991 ∨ 2100 ≤ l) :
    7927 ≤ p := by
  by_contra! hh
  have he : 2 ∣ p + 1 := (hodd.add_odd odd_one).two_dvd
  have hs (l : ℕ) (hl : l.Prime) (hld : l ∣ p+1) : l = 2 ∨ l = 991 := by
    by_cases hl2 : l = 2
    · exact Or.inl hl2
    rcases hroster l hl hl2 hld with h | h | h
    · have hb := jointLower hodd (h ▸ hld) h991
      omega
    · exact Or.inr h
    · have hl991 : l ≠ 991 := by omega
      have hb := euclid_high_tag (by omega : 0 < p+1)
        (by norm_num : Nat.Prime 991) (by decide : (991 : ℕ) ≠ 2) hl hl2 hl991 he h991 hld
      omega
  obtain ⟨k, hk⟩ := eq_dyadic_tag (by omega : p+1 ≠ 0)
    (by norm_num : Nat.Prime 991) (by decide : (991 : ℕ) ≠ 2) h991 h991991 hs
  have hkle : k ≤ 2 := by
    by_contra! hkl
    have ht := Nat.pow_le_pow_right (by decide : 0 < (2 : ℕ)) (show 3 ≤ k by omega)
    change 8 ≤ 2^k at ht
    omega
  have hcases : k = 0 ∨ k = 1 ∨ k = 2 := by omega
  rcases hcases with rfl|rfl|rfl <;> simp only [Nat.reducePow, Nat.reduceMul] at hk
  all_goals try omega
  have heq : p = 1981 := by omega
  subst p
  have hx := hp.eq_one_or_self_of_dvd 7 (show 7 ∣ (1981:ℕ) from ⟨283,rfl⟩)
  omega

end E1052ExactDonors


namespace ParityTerminals
open Finset
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R2_H4_R3 hiding H1 H2 main

private lemma complement_bound {ι : Type*} (s : Finset ι) (f : ι → ℝ)
    (range : ∀i ∈ s, 0 ≤ f i ∧ f i ≤ 1) :
    1-∑i ∈ s,f i ≤ ∏i ∈ s,(1-f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    have hr := range i (mem_insert_self _ _)
    have hs (j : ι) (hj : j ∈ s) := range j (mem_insert_of_mem hj)
    have hn := Finset.sum_nonneg (fun j hj => (hs j hj).1)
    have hmul := mul_le_mul_of_nonneg_left (ih hs) (sub_nonneg.mpr hr.2)
    rw [sum_insert hi,prod_insert hi]
    nlinarith [mul_nonneg hr.1 hn]

private lemma first_order {ι : Type*} (A : Finset ι) (f : ι → ℝ) (h : ∀i ∈ A,0 ≤ f i) :
    1+∑i ∈ A,f i ≤ ∏i ∈ A,(1+f i) := by
  classical
  induction A using Finset.induction_on with
  | empty => simp
  | @insert i A hi ih =>
    have h0 := h i (mem_insert_self _ _)
    have r (j : ι) (hj : j ∈ A) := h j (mem_insert_of_mem hj)
    have nonneg := Finset.sum_nonneg r
    have hmul := mul_le_mul_of_nonneg_left (ih r) (show 0 ≤ 1+f i by linarith)
    rw [sum_insert hi,prod_insert hi]
    nlinarith [mul_nonneg h0 nonneg]

/-- Use the parent's unsieved terminal product on two disjoint sizes. -/
theorem terminal_product (L S : Finset ℕ) (ps : ∀s ∈ S,s.Prime) (two : 2 ∉ S)
    (ts : ∑s ∈ S,(s:ℝ)⁻¹ ≤ 4/10485)
    (hl : ∀p ∈ L, Odd p ∧ 3 ≤ p ∧ (p+1)/2 ∈ Nat.factoredNumbers (insert 2 S) ∧
      ∃s ∈ S,s ∣ (p+1)/2) (hpmod : ∀p ∈ L,p%3 = 1) :
    (∏p ∈ L,((p:ℝ)+1)/((p:ℝ)-1)) ≤ 150000/149923 := by
  classical
  let f (p : ℕ) : ℕ := 2*p+1
  let L' := L.image f
  let Y := L ∪ L'
  have fi : Set.InjOn f (↑L) := by
    intro x hx y hy h
    dsimp [f] at h
    omega
  have disj : Disjoint L L' := Finset.disjoint_left.mpr (by
    intro p hp h'
    obtain ⟨q,hq,hqp⟩ := Finset.mem_image.mp h'
    have hm := hpmod p hp
    have hm' := hpmod q hq
    dsimp [f] at hqp
    omega)
  have spec (p : ℕ) (h : p ∈ Y) : Odd p ∧ 3 ≤ p ∧
      (p+1)/2 ∈ Nat.factoredNumbers (insert 2 S) ∧ ∃s ∈ S,s ∣ (p+1)/2 := by
    rcases Finset.mem_union.mp h with hL | hL'
    · exact hl p hL
    obtain ⟨q,hq,rfl⟩ := Finset.mem_image.mp hL'
    obtain ⟨odd,ge,hsm,s,hs,hd⟩ := hl q hq
    have hqhalf : (f q+1)/2 = 2*((q+1)/2) := by
      obtain ⟨k,hk⟩ := odd
      dsimp [f]
      omega
    refine ⟨⟨q, by simp [f, two_mul]⟩, by dsimp [f]; omega, ?_, ?_⟩
    · rw [hqhalf]
      obtain ⟨nz,sub⟩ := Nat.mem_factoredNumbers_iff_primeFactors_subset.mp hsm
      refine Nat.mem_factoredNumbers_iff_primeFactors_subset.mpr ⟨Nat.mul_ne_zero (by decide) nz, ?_⟩
      intro l hl
      obtain ⟨lp,ld,_⟩ := Nat.mem_primeFactors.mp hl
      rcases lp.dvd_mul.mp ld with ltwo | lhalf
      · have eq := (Nat.prime_dvd_prime_iff_eq lp Nat.prime_two).mp ltwo
        simp [eq]
      · exact sub (Nat.mem_primeFactors.mpr ⟨lp,lhalf,nz⟩)
    · refine ⟨s,hs,?_⟩
      rw [hqhalf]
      exact hd.mul_left 2
  have upperY := SmoothTerminalMass.terminal_product Y S ps two ts spec
  let u (p : ℕ) : ℝ := 2 / ((p:ℝ)+1)
  have uscale (p : ℕ) : u (f p) = u p / 2 := by
    simp only [u, f, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat]
    have hpos : (p:ℝ)+1 ≠ 0 := by positivity
    have hpos₂ : (2:ℝ) * (p:ℝ) + 1 + 1 ≠ 0 := by positivity
    field_simp [hpos, hpos₂]
    <;> ring
  have usumY : ∑p ∈ Y,u p = (3/2:ℝ)*∑p ∈ L,u p := by
    rw [show Y = L ∪ L' from rfl, Finset.sum_union disj]
    have hy : ∑p ∈ L',u p = (∑p ∈ L,u p)/2 := by
      rw [show L' = L.image f from rfl, Finset.sum_image fi, Finset.sum_div]
      exact Finset.sum_congr rfl (fun p _ => uscale p)
    rw [hy]
    ring
  have urange (p : ℕ) (hp : p ∈ Y) : 0 ≤ u p ∧ u p < 1 := by
    have h := (spec p hp).2.1
    have hr : (3:ℝ) ≤ p := by exact_mod_cast h
    exact ⟨by dsimp [u]; positivity, by
      dsimp [u]
      exact (div_lt_iff₀ (by positivity)).mpr (by linarith)⟩
  have reciprocal (p : ℕ) (h : (3:ℕ) ≤ p) :
      ((p:ℝ)+1)/((p:ℝ)-1) = (1-u p)⁻¹ := by
    have hr : (3:ℝ) ≤ p := by exact_mod_cast h
    dsimp [u]
    field_simp
    <;> ring
  have lowerY : 1 + ∑p ∈ Y,u p ≤ ∏p ∈ Y,((p:ℝ)+1)/((p:ℝ)-1) := by
    refine (first_order Y u (fun p h => (urange p h).1)).trans ?_
    refine Finset.prod_le_prod (fun p h => by have := (urange p h).1; linarith) ?_
    intro p h
    rw [reciprocal p (spec p h).2.1, ← one_div, le_div_iff₀ (sub_pos.mpr (urange p h).2)]
    nlinarith [sq_nonneg (u p)]
  have amount : ∑p ∈ L,u p ≤ 77/150000 := by
    have h := lowerY.trans upperY
    rw [usumY] at h
    linarith
  have comp := complement_bound L u (fun p h =>
    have hr := urange p (Finset.mem_union_left _ h)
    ⟨hr.1,hr.2.le⟩)
  have EqL : (∏p ∈ L,((p:ℝ)+1)/((p:ℝ)-1)) = (∏p ∈ L,(1-u p))⁻¹ := by
    rw [←Finset.prod_inv_distrib]
    exact Finset.prod_congr rfl (fun p h => reciprocal p (hl p h).2.1)
  rw [EqL]
  have hk : (149923/150000:ℝ) ≤ ∏p ∈ L,(1-u p) := by linarith
  exact (inv_anti₀ (by norm_num) hk).trans (by norm_num)
theorem nonmersenne_leaves {L S : Finset ℕ} (ps : ∀s ∈ S,s.Prime) (two : 2 ∉ S)
    (ts : ∑s ∈ S,(s:ℝ)⁻¹ ≤ 4/10485)
    (pr : ∀p ∈ L,p.Prime ∧ p ≠ 2) (non : ∀p ∈ L,¬∃j : ℕ,p+1 = 2^j)
    (leaf : ∀p ∈ L,∀s : ℕ,s.Prime → s ≠ 2 → s ∣ p+1 → s ∈ S) (hpmod : ∀p ∈ L,p%3 = 1) :
    (∏p ∈ L,((p:ℚ)+1)/((p:ℚ)-1)) ≤ 150000/149923 := by
  classical
  have spec (p : ℕ) (hp : p ∈ L) : Odd p ∧ 3 ≤ p ∧ (p+1)/2 ∈ Nat.factoredNumbers (insert 2 S) ∧
      ∃s ∈ S,s ∣ (p+1)/2 := by
    obtain ⟨pp,p2⟩ := pr p hp
    have po := pp.odd_of_ne_two p2
    have pe : 2 ∣ p+1 := by obtain ⟨q,hq⟩ := po; omega
    have ph := Nat.mul_div_cancel' pe
    have pos : 0 < (p+1)/2 := by have := pp.two_le; omega
    have sub : (p+1).primeFactors ⊆ insert 2 S := by
      intro t ht; obtain ⟨tp,td,_⟩ := Nat.mem_primeFactors.mp ht
      by_cases eq : t = 2
      · simp [eq]
      · exact Finset.mem_insert_of_mem (leaf p hp t tp eq td)
    have half : (p+1)/2 ∈ Nat.factoredNumbers (insert 2 S) :=
      Nat.mem_factoredNumbers_iff_primeFactors_subset.mpr ⟨pos.ne',(Nat.primeFactors_mono (Nat.div_dvd_of_dvd pe) (by omega)).trans sub⟩
    refine ⟨po,by have := pp.two_le; omega,half,?_⟩
    by_contra! none
    have supp : (p+1).primeFactors = {2} := by
      ext t; rw [Finset.mem_singleton]
      constructor
      · intro ht
        by_contra ne
        obtain ⟨tp,td,_⟩ := Nat.mem_primeFactors.mp ht
        have hmul : t ∣ 2*((p+1)/2) := by rwa [ph]
        have ht' := (tp.dvd_mul.mp hmul).resolve_left ((Nat.prime_dvd_prime_iff_eq tp Nat.prime_two).not.mpr ne)
        exact none t (leaf p hp t tp ne td) ht'
      · rintro rfl; exact Nat.mem_primeFactors.mpr ⟨Nat.prime_two,pe,by omega⟩
    have hrep := Nat.prod_primeFactors_pow_factorization (by omega : p+1 ≠ 0)
    rw [supp,Finset.prod_singleton] at hrep
    exact non p hp ⟨_,hrep⟩
  apply (Rat.cast_le (K:=ℝ)).mp
  push_cast
  exact terminal_product L S ps two ts spec hpmod

end ParityTerminals

namespace OMA.ExactR2H4R3H2
open Finset
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1 hiding H1 H2 main
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1 hiding H1 H2 H3 main
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R2_H4_R3 hiding H1 H2 main

private theorem master_gen {m K K' : ℕ} {N P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (hK : ∀ c : ℕ, c.Prime → c ∣ K → c ∈ N) (hK0 : 0 < K)
    (E : (2 ^ m + 1) * K' * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * K * ∏ p ∈ P, p)
    (β : ℕ → ℚ)
    (hB : ∀ p ∈ P, 1 + 1 / (p : ℚ) ≤ β p ∧ β p ≤ ((p : ℚ) + 1) / ((p : ℚ) - 1))
    (h4 : ∀ p ∈ P, ∀ c ∈ P, c ∣ p + 1 →
        (∀ c' : ℕ, c'.Prime → c' ≠ 2 → c' ∉ N → c' ∣ p + 1 → c ≤ c') →
        β c ≠ ((c : ℚ) + 1) / ((c : ℚ) - 1) → (1 + 1 / (c : ℚ)) * β p ≤ β c) :
    ∃ L : Finset ℕ, L ⊆ P ∧ (∀ q ∈ L, ∀ c : ℕ, c.Prime → c ≠ 2 → c ∣ q + 1 → c ∈ N) ∧
      (2 : ℚ) ≤ (1 + 1 / (2 : ℚ) ^ m) * ((K' : ℚ) / K) * ∏ q ∈ L, β q := by
  obtain ⟨S1, -, S2, -, -, -, -, -⟩ := facts hP hK E
  obtain ⟨g, hg⟩ := exists_child N
  have hpos : ∀ p ∈ P, 0 < p := fun p hp => (hP p hp).1.pos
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
  have hleaf : ∀ q ∈ P.filter (fun q => g q ∉ P),
      ∀ c : ℕ, c.Prime → c ≠ 2 → c ∣ q + 1 → c ∈ N := fun q hq => by
    obtain ⟨hqP, hgq⟩ := Finset.mem_filter.mp hq
    by_cases h : g q = 1
    · exact (hg q).2.1 h
    · exact absurd (hgP q hqP h) hgq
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
  refine ⟨P.filter (fun q => g q ∉ P), Finset.filter_subset _ _, hleaf, ?_⟩
  have hfac : (0 : ℚ) ≤ (1 + 1 / (2 : ℚ) ^ m) * ((K' : ℚ) / K) :=
    mul_nonneg (by positivity) (div_nonneg (Nat.cast_nonneg _) hKq.le)
  calc (2 : ℚ) = (1 + 1 / (2 : ℚ) ^ m) * ((K' : ℚ) / K) * ∏ p ∈ P, (1 + 1 / (p : ℚ)) := hEq.symm
    _ ≤ _ := mul_le_mul_of_nonneg_left hpath hfac


private theorem nonmersenne_master {m K K' : ℕ} {N P : Finset ℕ} (hP : ∀p ∈ P,p.Prime ∧ p ≠ 2)
    (hK : ∀c : ℕ,c.Prime → c ∣ K → c ∈ N) (hK0 : 0 < K)
    (E : (2^m+1)*K'*(∏p ∈ P,(p+1)) = 2^(m+1)*K*(∏p ∈ P,p))
    (hm : 16 ≤ m) (pN : ∀s ∈ N,s.Prime) (nt : 2 ∉ N) (card : 2 ≤ N.card) (large : ∀s ∈ N,N.card+3 ≤ s)
    (adm : ∏s ∈ N,((s:ℚ)+1)/((s:ℚ)-2-N.card) ≤ 2101/2097)
    (ratio : (K':ℚ)/K ≤ 1000001/1000000) (β : ℕ → ℚ)
    (hB : ∀p ∈ P,1+1/(p:ℚ) ≤ β p ∧ β p ≤ ((p:ℚ)+1)/((p:ℚ)-1))
    (step : ∀p ∈ P,∀c ∈ P,c ∣ p+1 →
      (∀c' : ℕ,c'.Prime → c' ≠ 2 → c' ∉ N → c' ∣ p+1 → c ≤ c') →
      β c ≠ ((c:ℚ)+1)/((c:ℚ)-1) → (1+1/(c:ℚ))*β p ≤ β c)
    (T3 : ∀ p ∈ P, 3 ∣ p+1 → p = 5) (threeNotMem : 3 ∉ N)
    (pos : 1 ≤ β 3 ∧ 1 ≤ β 7 ∧ 1 ≤ β 31 ∧ 1 ≤ β 127)
    (num : (65537/65536:ℚ)*(1000001/1000000)*((β 3*β 7*β 31*β 127)*
        ((8192/8190)*(32768/32767)))*(150000/149923) < 2) : False := by
  classical
  obtain ⟨L,sub,leaf,mass⟩ := master_gen hP hK hK0 E β hB step
  let M := L.filter (fun p => ∃j : ℕ,p+1 = 2^j)
  let T := L.filter (fun p => ¬∃j : ℕ,p+1 = 2^j)
  have Lp (p : ℕ) (hp : p ∈ L) : p.Prime ∧ p ≠ 2 := hP p (sub hp)
  have bp (p : ℕ) (hp : p ∈ L) : 0 < β p := (show 0 < 1+1/(p:ℚ) by positivity).trans_le (hB p (sub hp)).1
  have Ms : M ⊆ L := Finset.filter_subset _ _
  have Ts : T ⊆ L := Finset.filter_subset _ _
  have hM := SmoothMersenne.mersenne_bound β M (fun p hp => (Lp p (Ms hp)).1)
    (fun _ hp => (Finset.mem_filter.mp hp).2) (fun p hp => ⟨bp p (Ms hp),(hB p (sub (Ms hp))).2⟩) pos
  have hpmod (p : ℕ) (hp : p ∈ T) : p%3 = 1 := by
    have np3 : p ≠ 3 := by
      intro ep
      subst p
      exact (Finset.mem_filter.mp hp).2 ⟨2, by decide⟩
    have np5 : p ≠ 5 := by
      intro ep
      subst p
      exact threeNotMem (leaf 5 (Ts hp) 3 (by decide) (by decide) (by decide))
    have ndp : ¬3 ∣ p := fun d => np3
      ((Nat.prime_dvd_prime_iff_eq Nat.prime_three (Lp p (Ts hp)).1).mp d).symm
    have nds : ¬3 ∣ p+1 := fun d => np5 (T3 p (sub (Ts hp)) d)
    rw [Nat.dvd_iff_mod_eq_zero] at ndp nds
    omega
  have admR : ∏ s ∈ N, ((s:ℝ)+1)/((s:ℝ)-2-N.card) ≤ 2101/2097 := by
    have hh := (Rat.cast_le (K:=ℝ)).mpr adm
    push_cast at hh
    exact hh
  have ts := SmoothTerminalMass.admissible_reciprocals N card large admR
  have hT := ParityTerminals.nonmersenne_leaves pN nt ts (fun p hp => Lp p (Ts hp))
    (fun _ hp => (Finset.mem_filter.mp hp).2) (fun p hp => leaf p (Ts hp)) hpmod
  have hTb := (Finset.prod_le_prod (fun p hp => (bp p (Ts hp)).le) (fun p hp => (hB p (sub (Ts hp))).2)).trans hT
  have hsplit := Finset.prod_filter_mul_prod_filter_not L (fun p => ∃j : ℕ,p+1 = 2^j) β
  change (∏p ∈ M,β p)*(∏p ∈ T,β p) = ∏p ∈ L,β p at hsplit
  have hpow : (65536:ℚ) ≤ 2^m := (show (65536:ℚ) = 2^16 by norm_num) ▸ pow_le_pow_right₀ (by norm_num) hm
  have hbin : (1+1/(2:ℚ)^m) ≤ 65537/65536 := by
    have := one_div_le_one_div_of_le (by norm_num : (0:ℚ) < 65536) hpow
    linarith
  have m0 := Finset.prod_nonneg (fun p hp => (bp p (Ms hp)).le)
  have t0 := Finset.prod_nonneg (fun p hp => (bp p (Ts hp)).le)
  rw [←hsplit,←mul_assoc] at mass
  have h1 := mul_le_mul hbin ratio (by positivity) (by norm_num : (0:ℚ) ≤ 65537/65536)
  have h2 := mul_le_mul h1 hM m0 (by norm_num : (0:ℚ) ≤ 65537/65536*(1000001/1000000))
  have h3 := mul_le_mul h2 hTb t0 (by have := hM.trans' m0; positivity)
  exact (not_lt_of_ge (mass.trans h3)) num


private def H (q : ℕ) : ℚ := ((q : ℚ) + 1) / ((q : ℚ) - 1)

private def weight (shared : Bool) (q : ℕ) : ℚ :=
  let extra19 := H (if shared then 37657 else 79799)
  let extra991 := if shared then 1 else H 7927
  if q = 3 then 4/3 * (6/5 * (20/19 * extra19))
  else if q = 5 then 6/5 * (20/19 * extra19)
  else if q = 19 then 20/19 * extra19
  else if q = 7 then 8/7 * (224/223)
  else if q = 31 then 32/31 * (992/991 * extra991)
  else if q = 223 then 224/223
  else if q = 991 then 992/991 * extra991
  else if q = 127 then 1
  else H q

private theorem finishAbundance {m K K' : ℕ} {N P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hN : ∀ z ∈ N, z.Prime ∧ 128 ≤ z ∧ N.card + 3 ≤ z)
    (hK : ∀ c : ℕ, c.Prime → c ∣ K → c ∈ N) (hK0 : 0 < K)
    (two : 2 ∉ N) (card : 2 ≤ N.card)
    (adm : ∏ s ∈ N, ((s : ℚ) + 1) / ((s : ℚ) - 2 - N.card) ≤ 2101/2097)
    (ratio : (K' : ℚ) / K ≤ 1000001/1000000)
    (E : (2^m+1)*K'*(∏ p ∈ P,(p+1)) = 2^(m+1)*K*(∏ p ∈ P,p))
    (hm : 16 ≤ m) (threeNotMem : 3 ∉ N) (no127 : 127 ∉ P)
    (T3 : ∀ p ∈ P, 3 ∣ p+1 → p = 5) (T5 : ∀ p ∈ P, 5 ∣ p+1 → p = 19)
    (T7 : ∀ p ∈ P, 7 ∣ p+1 → p = 223) (T31 : ∀ p ∈ P, 31 ∣ p+1 → p = 991)
    (T223 : ∀ p ∈ P, ¬223 ∣ p+1)
    (shared : Bool)
    (D19 : ∀ p ∈ P, 19 ∣ p+1 → (if shared then 37657 else 79799) ≤ p)
    (D991 : ∀ p ∈ P, 991 ∣ p+1 →
      (∀ c' : ℕ, c'.Prime → c' ≠ 2 → c' ∉ N → c' ∣ p+1 → 991 ≤ c') →
      (if shared then False else 7927 ≤ p)) : False := by
  have hB : ∀ p ∈ P, 1 + 1/(p:ℚ) ≤ weight shared p ∧ weight shared p ≤ H p := by
    intro p hp
    by_cases hp3 : p = 3
    · subst p; cases shared <;> norm_num [weight, H]
    by_cases hp5 : p = 5
    · subst p; cases shared <;> norm_num [weight, H]
    by_cases hp19 : p = 19
    · subst p; cases shared <;> norm_num [weight, H]
    by_cases hp7 : p = 7
    · subst p; cases shared <;> norm_num [weight, H]
    by_cases hp31 : p = 31
    · subst p; cases shared <;> norm_num [weight, H]
    by_cases hp223 : p = 223
    · subst p; cases shared <;> norm_num [weight, H]
    by_cases hp991 : p = 991
    · subst p; cases shared <;> norm_num [weight, H]
    by_cases hp127 : p = 127
    · subst p; exact False.elim (no127 hp)
    simpa only [H, weight, hp3, hp5, hp19, hp7, hp31, hp223, hp991, hp127, if_false]
      using And.intro (one_add_le_B (hP p hp).1.two_le) (le_refl (H p))
  refine nonmersenne_master hP hK hK0 E hm (fun s hs => (hN s hs).1)
    two card (fun s hs => (hN s hs).2.2) adm ratio (weight shared) hB
    ?_ T3 threeNotMem ?_ ?_
  · intro p hp c hc hd hmin hne
    by_cases ec3 : c = 3
    · subst c
      obtain rfl : p = 5 := T3 p hp hd
      cases shared <;> norm_num [weight, H]
    by_cases ec5 : c = 5
    · subst c
      obtain rfl : p = 19 := T5 p hp hd
      cases shared <;> norm_num [weight, H]
    by_cases ec7 : c = 7
    · subst c
      obtain rfl : p = 223 := T7 p hp hd
      cases shared <;> norm_num [weight, H]
    by_cases ec31 : c = 31
    · subst c
      obtain rfl : p = 991 := T31 p hp hd
      cases shared <;> norm_num [weight, H]
    by_cases ec223 : c = 223
    · subst c
      exact False.elim (T223 p hp hd)
    by_cases ec19 : c = 19
    · subst c
      cases shared with
      | false =>
        have large : 79799 ≤ p := by simpa using D19 p hp hd
        rw [show weight false 19 = 20/19*(79800/79798) by norm_num [weight, H]]
        exact step_ge (t:=79799) (by decide) large (hB p hp).2 (by norm_num)
      | true =>
        have large : 37657 ≤ p := by simpa using D19 p hp hd
        rw [show weight true 19 = 20/19*(37658/37656) by norm_num [weight, H]]
        exact step_ge (t:=37657) (by decide) large (hB p hp).2 (by norm_num)
    by_cases ec991 : c = 991
    · subst c
      cases shared with
      | false =>
        have large : 7927 ≤ p := by simpa using D991 p hp hd hmin
        rw [show weight false 991 = 992/991*(7928/7926) by norm_num [weight, H]]
        exact step_ge (t:=7927) (by decide) large (hB p hp).2 (by norm_num)
      | true =>
        exact False.elim (by simpa using D991 p hp hd hmin)
    by_cases ec127 : c = 127
    · subst c
      exact False.elim (no127 hc)
    exfalso
    exact hne (by simp [weight, H, ec3, ec5, ec19, ec7, ec31, ec223, ec991, ec127])
  · cases shared <;> norm_num [weight, H]
  · cases shared <;> norm_num [weight, H]

private theorem smallDonorImpossible {p : ℕ}
    (hp : p ∈ ([2,3,5,7,19,31,223,991] : List ℕ)) :
    ¬ (19 ∣ p+1 ∨ 991 ∣ p+1) := by
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  simp only [Nat.dvd_iff_mod_eq_zero]
  rcases hp with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide +kernel

private theorem restrictDonorChild {q l : ℕ} (high : 2100 ≤ q) (l2 : l ≠ 2) (ld : l ∣ q+1)
    (small : l ∈ ([2,3,5,7,19,31,223,991] : List ℕ))
    (T3 : 3 ∣ q+1 → q = 5) (T5 : 5 ∣ q+1 → q = 19)
    (T7 : 7 ∣ q+1 → q = 223) (T31 : 31 ∣ q+1 → q = 991)
    (T223 : ¬ 223 ∣ q+1) : l = 19 ∨ l = 991 := by
  simp only [List.mem_cons,List.not_mem_nil,or_false] at small
  rcases small with e|e|e|e|e|e|e|e
  · exact (l2 e).elim
  · have eq := T3 (by simpa only [e] using ld)
    exact ((by norm_num : ¬ (2100:ℕ) ≤ 5) (eq ▸ high)).elim
  · have eq := T5 (by simpa only [e] using ld)
    exact ((by norm_num : ¬ (2100:ℕ) ≤ 19) (eq ▸ high)).elim
  · have eq := T7 (by simpa only [e] using ld)
    exact ((by norm_num : ¬ (2100:ℕ) ≤ 223) (eq ▸ high)).elim
  · exact Or.inl e
  · have eq := T31 (by simpa only [e] using ld)
    exact ((by norm_num : ¬ (2100:ℕ) ≤ 991) (eq ▸ high)).elim
  · exact (T223 (by simpa only [e] using ld)).elim
  · exact Or.inr e

private theorem different_of_high {q r : ℕ} (high : 2100 ≤ q) (low : r < 2100) : q ≠ r :=
  fun e => not_lt_of_ge (e ▸ high) low

set_option maxHeartbeats 1500000 in
theorem exactH2 : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R2_H4_R3.H2 := by
  refine ⟨0, ?_⟩
  intro n hn hns S hS ha hb h4 h3 h5 h7 h19 hres h16 h64 h31 hlo h223 special h991 rosterN
  exfalso
  classical
  have nz := hn.2.ne'
  have hN : ∀ t ∈ S, t.Prime ∧ 128 ≤ t ∧ S.card+3 ≤ t :=
    fun t ht => ⟨((hS t).mp ht).1,ha t ht⟩
  have big := adm_ge_2100 hN hb
  have no3S : 3 ∉ S := big_notMem big (by decide)
  have three : n.factorization 3 = 1 := by
    have pos := Nat.prime_three.factorization_pos_of_dvd nz h3
    have low : ¬2 ≤ n.factorization 3 := fun high => no3S ((hS 3).mpr
      ⟨Nat.prime_three,by decide,(Nat.prime_three.pow_dvd_iff_le_factorization nz).mpr high⟩)
    clear * - pos low
    omega
  have in3 := Nat.mem_primeFactors.mpr ⟨Nat.prime_three,h3,nz⟩
  have dv := Finset.dvd_prod_of_mem (fun q : ℕ => 1+q^n.factorization q) in3
  rw [OMA.R_Erdos1052_erdos_1052_R1.prod_eq_two_mul hn, three] at dv
  have twoN : 2 ∣ n := by norm_num at dv; clear * - dv; omega
  have hm : 16 ≤ padicValNat 2 n := by
    have pos := Nat.prime_two.factorization_pos_of_dvd nz twoN
    rw [Nat.factorization_def _ Nat.prime_two] at pos
    exact Nat.le_of_dvd pos h16
  obtain ⟨z,zS,_,z3⟩ := (hres S subset_rfl hN hb).1
  obtain ⟨p,⟨pm,d223,_,_⟩,pbig,pmod,plinear,_,_⟩ := special
  have pp := Nat.prime_of_mem_primeFactors pm
  have pexp : 2 ≤ n.factorization p := by
    have pos := pp.factorization_pos_of_dvd nz (Nat.dvd_of_mem_primeFactors pm)
    by_contra! short
    have one : n.factorization p = 1 := by clear * - pos short; omega
    exact plinear (by simpa [one] using d223)
  have pS := (hS p).mpr ⟨pp,by clear * - pbig; omega,(pp.pow_dvd_iff_le_factorization nz).mpr pexp⟩
  have card : 2 ≤ S.card := Finset.one_lt_card.mpr ⟨p,pS,z,zS,fun e => by
    subst e
    clear * - pmod z3
    omega⟩
  let P := (n.primeFactors.erase 2).filter (fun t => t ∉ S)
  let K := ∏ t ∈ S, t^n.factorization t
  let K' := ∏ t ∈ S, (1+t^n.factorization t)
  have mem {t : ℕ} : t ∈ P ↔ t.Prime ∧ t ≠ 2 ∧ t ∣ n ∧ t ∉ S := by
    simp only [P, Finset.mem_filter, Finset.mem_erase, Nat.mem_primeFactors]
    constructor
    · rintro ⟨⟨t2,tp,td,_⟩,ts⟩
      exact ⟨tp,t2,td,ts⟩
    · rintro ⟨tp,t2,td,ts⟩
      exact ⟨⟨t2,tp,td,nz⟩,ts⟩
  have hP : ∀ t ∈ P, t.Prime ∧ t ≠ 2 := fun t ht => ⟨(mem.mp ht).1,(mem.mp ht).2.1⟩
  have hsimple : ∀ t ∈ n.primeFactors, t ≠ 2 → t ∉ S → n.factorization t = 1 := by
    intro t ht t2 tS
    have tp := Nat.prime_of_mem_primeFactors ht
    have pos := tp.factorization_pos_of_dvd nz (Nat.dvd_of_mem_primeFactors ht)
    have hnot : ¬2 ≤ n.factorization t := fun h => tS ((hS t).mpr
      ⟨tp,t2,(tp.pow_dvd_iff_le_factorization nz).mpr h⟩)
    clear * - pos hnot
    omega
  have eqS : (n.primeFactors.erase 2).filter (fun t => t ∈ S) = S := by
    ext t
    simp only [Finset.mem_filter, Finset.mem_erase, Nat.mem_primeFactors]
    constructor
    · exact And.right
    · intro ht
      obtain ⟨tp,t2,tsq⟩ := (hS t).mp ht
      exact ⟨⟨t2,tp,(dvd_pow_self t two_ne_zero).trans tsq,nz⟩,ht⟩
  have E := kernel_balance (N:=S) hn twoN hsimple
  rw [eqS,Nat.factorization_def _ Nat.prime_two] at E
  change (2^padicValNat 2 n+1)*K'*(∏ q ∈ P, (q+1)) =
    2^(padicValNat 2 n+1)*K*(∏ q ∈ P,q) at E
  have hK : ∀ t : ℕ, t.Prime → t ∣ K → t ∈ S := by
    intro t tp td
    obtain ⟨s,hs,ds⟩ := (tp.prime.dvd_finsetProd_iff _).mp td
    have e := (Nat.prime_dvd_prime_iff_eq tp ((hN s hs).1)).mp (tp.dvd_of_dvd_pow ds)
    rwa [e]
  have hK0 : 0 < K := Finset.prod_pos (fun t ht => pow_pos ((hN t ht).1.pos) _)
  have ratio := SmoothTerminalMass.repeated_ratio (e:=fun t=>n.factorization t)
    card big (fun t ht=>(ha t ht).2)
    (fun t ht=>(((hN t ht).1).pow_dvd_iff_le_factorization nz).mp ((hS t).mp ht).2.2) hb
  have dk223 : 223 ∣ K' := (by simpa only [Nat.add_comm 1] using d223 :
    223 ∣ 1+p^n.factorization p).trans (Finset.dvd_prod_of_mem _ pS)
  have addSmall {q : ℕ} (qp : q.Prime) (q2 : q ≠ 2) (ql : q < 2100) (qd : q ∣ n) : q ∈ P :=
    mem.mpr ⟨qp,q2,qd,big_notMem big ql⟩
  have in5 : 5 ∈ P := addSmall (by norm_num) (by decide) (by decide) h5
  have in19 : 19 ∈ P := addSmall (by norm_num) (by decide) (by decide) h19
  have in223 : 223 ∈ P := addSmall (by norm_num) (by decide) (by decide) h223
  have in991 : 991 ∈ P := addSmall (by norm_num) (by decide) (by decide) h991
  obtain ⟨source,_,uniq,_,_,noSq,_,external⟩ := facts hP hK E
  have T3 (q : ℕ) (hq : q ∈ P) (h : 3 ∣ q+1) : q = 5 :=
    uniq 3 (by norm_num) (by decide) no3S q hq 5 in5 h ⟨2,rfl⟩
  have T5 (q : ℕ) (hq : q ∈ P) (h : 5 ∣ q+1) : q = 19 :=
    uniq 5 (by norm_num) (by decide) (big_notMem big (by decide)) q hq 19 in19 h ⟨4,rfl⟩
  have T7 (q : ℕ) (hq : q ∈ P) (h : 7 ∣ q+1) : q = 223 :=
    uniq 7 (by norm_num) (by decide) (big_notMem big (by decide)) q hq 223 in223 h ⟨32,rfl⟩
  have T31 (q : ℕ) (hq : q ∈ P) (h : 31 ∣ q+1) : q = 991 :=
    uniq 31 (by norm_num) (by decide) (big_notMem big (by decide)) q hq 991 in991 h ⟨32,rfl⟩
  have T223 (q : ℕ) (hq : q ∈ P) : ¬223 ∣ q+1 :=
    external 223 (by norm_num) (by decide) (big_notMem big (by decide)) dk223 q hq
  have no127 : 127 ∉ P := by
    intro h
    have hf := mem.mp h
    have hs := rosterN 127 hf.1 hf.2.2.1 (by decide)
    exact (by decide : 127 ∉ ([2,3,5,7,19,31,223,991] : List ℕ)) hs
  have highDonor {q : ℕ} (hq : q ∈ P) (d : 19 ∣ q+1 ∨ 991 ∣ q+1) : 2100 ≤ q := by
    by_contra! h
    have qf := mem.mp hq
    exact smallDonorImpossible (rosterN q qf.1 qf.2.2.1 h) d
  have donorMod {q : ℕ} (hq : q ∈ P) (high : 2100 ≤ q) : q%3 = 1 := by
    have ndq : ¬3 ∣ q := by
      intro h
      have h' := (Nat.prime_dvd_prime_iff_eq Nat.prime_three (hP q hq).1).mp h
      clear * - high h'
      omega
    have nds : ¬3 ∣ q+1 := by intro h; have eq := T3 q hq h; clear * - high eq; omega
    rw [Nat.dvd_iff_mod_eq_zero] at ndq nds
    clear * - ndq nds
    omega
  have donorRoster {q : ℕ} (hq : q ∈ P) (high : 2100 ≤ q) :
      ∀ l : ℕ, l.Prime → l ≠ 2 → l ∣ q+1 → l = 19 ∨ l = 991 ∨ 2100 ≤ l := by
    intro l lp l2 ld
    by_cases lh : 2100 ≤ l
    · exact Or.inr (Or.inr lh)
    have ll : l < 2100 := lt_of_not_ge lh
    have lP := source l lp l2 (big_notMem big ll) q hq ld
    have small := rosterN l lp (mem.mp lP).2.2.1 ll
    rcases restrictDonorChild high l2 ld small (T3 q hq) (T5 q hq) (T7 q hq)
      (T31 q hq) (T223 q hq) with h | h
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
  have no2S : 2 ∉ S := big_notMem big (by decide)
  by_cases sharing : ∃ q ∈ P, 19 ∣ q+1 ∧ 991 ∣ q+1
  · obtain ⟨q,hq,qd19,qd991⟩ := sharing
    refine finishAbundance hP hN hK hK0 no2S card hb ratio E hm no3S no127
      T3 T5 T7 T31 T223 true ?_ ?_
    · intro u hu hd
      change 37657 ≤ u
      have eq := uniq 19 (by norm_num) (by decide) (big_notMem big (by decide))
        u hu q hq hd qd19
      have cap := E1052ExactDonors.jointLower ((hP q hq).1.odd_of_ne_two (hP q hq).2) qd19 qd991
      simpa only [eq] using cap
    · intro u hu hd hmin
      change False
      have eq := uniq 991 (by norm_num) (by decide) (big_notMem big (by decide))
        u hu q hq hd qd991
      have ud19 : 19 ∣ u+1 := by simpa only [eq] using qd19
      have impossible := hmin 19 (by norm_num) (by decide) (big_notMem big (by decide)) ud19
      exact (by decide : ¬ 991 ≤ 19) impossible
  · refine finishAbundance hP hN hK hK0 no2S card hb ratio E hm no3S no127
      T3 T5 T7 T31 T223 false ?_ ?_
    · intro q hq hd
      change 79799 ≤ q
      have high := highDonor hq (Or.inl hd)
      refine E1052ExactDonors.nineteenOnlyLower (hP q hq).1
        ((hP q hq).1.odd_of_ne_two (hP q hq).2) (donorMod hq high)
        hd (fun d=>sharing ⟨q,hq,hd,d⟩) ?_
        (different_of_high high (by norm_num)) (different_of_high high (by norm_num))
        (different_of_high high (by norm_num))
        (donorRoster hq high)
      simpa only [pow_two] using noSq 19 (by norm_num) (by decide)
        (big_notMem big (by decide)) q hq
    · intro q hq hd _
      change 7927 ≤ q
      have high := highDonor hq (Or.inr hd)
      refine E1052ExactDonors.nineNineOneLower (hP q hq).1
        ((hP q hq).1.odd_of_ne_two (hP q hq).2) (donorMod hq high) hd ?_
        (donorRoster hq high)
      simpa only [pow_two] using noSq 991 (by norm_num) (by decide)
        (big_notMem big (by decide)) q hq

end OMA.ExactR2H4R3H2

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R2_H4_R3.H2 := by
  exact OMA.ExactR2H4R3H2.exactH2
