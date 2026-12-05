import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R3_H2_R3_H1_R1_H1_R1_H2_R1

/-! A two-step injection into the support primes that are two modulo three. The unique-predecessor argument is adapted from our PR 94250. -/
open Finset
open scoped Classical

private theorem same_predecessor (S : Finset ℕ) (b u r x y : ℕ)
    (hSp : ∀ p ∈ S, p.Prime ∧ ¬ p ∣ b)
    (hbal : u * (∏ p ∈ S, (1 + p)) = 2 * b * ∏ p ∈ S, p)
    (hr : r ∈ S) (hr3 : 3 ≤ r) (hx : x ∈ S) (hy : y ∈ S)
    (hrx : r ∣ 1 + x) (hry : r ∣ 1 + y) : x = y := by
  classical
  by_contra hxy
  have hp := (hSp r hr).1
  have hb : b ≠ 0 := fun hz => (hSp r hr).2 (hz ▸ dvd_zero r)
  have hpos : ∀ p ∈ S, p ≠ 0 := fun p h => (hSp p h).1.ne_zero
  have htwo : ¬ r ∣ 2 := fun hd => by have := Nat.le_of_dvd (by decide : 0 < 2) hd; omega
  have hnot : ¬ r ∣ 2*b := fun hd => (hp.dvd_mul.mp hd).elim htwo (hSp r hr).2
  have hprod : (∏ p ∈ S, p).factorization r = 1 := by
    rw [Nat.factorization_prod_apply hpos, Finset.sum_eq_single_of_mem r hr]
    · exact hp.factorization_self
    · intro q hq hqr
      exact Nat.factorization_eq_zero_of_not_dvd (fun hd =>
        hqr (((Nat.prime_dvd_prime_iff_eq hp (hSp q hq).1).mp hd).symm))
  have hright : (2*b*(∏ p ∈ S,p)).factorization r = 1 := by
    rw [Nat.factorization_mul (Nat.mul_ne_zero (by decide) hb) (Finset.prod_ne_zero_iff.mpr hpos)]
    simp [Nat.factorization_eq_zero_of_not_dvd hnot, hprod]
  have hd : (∏ p ∈ S, (1+p)) ∣ 2*b*(∏ p ∈ S,p) := hbal ▸ dvd_mul_left _ _
  have hn : ∀ p ∈ S, 1+p ≠ 0 := fun p _ => by omega
  have hm := (Nat.factorization_le_iff_dvd (Finset.prod_ne_zero_iff.mpr hn)
    (Nat.mul_ne_zero (Nat.mul_ne_zero (by decide) hb) (Finset.prod_ne_zero_iff.mpr hpos))).2 hd r
  rw [Nat.factorization_prod_apply hn, hright] at hm
  have hsub : ({x,y} : Finset ℕ) ⊆ S := by
    intro z hz
    rcases Finset.mem_insert.mp hz with rfl | hz
    · exact hx
    · simpa only [Finset.mem_singleton.mp hz] using hy
  have hsum := Finset.sum_le_sum_of_subset hsub (f := fun z : ℕ => (1+z).factorization r)
  rw [Finset.sum_pair hxy] at hsum
  have hxpos := hp.factorization_pos_of_dvd (hn x hx) hrx
  have hypos := hp.factorization_pos_of_dvd (hn y hy) hry
  omega


private theorem terminal_count (c a u : ℕ) (S : Finset ℕ)
    (hc : c ≠ 0) (hS : ∀ p ∈ S, p.Prime)
    (hbal : u * (∏ p ∈ S, (1+p)) = 2*(2^a*c)*(∏ p ∈ S,p)) :
    (S.filter (fun r => r%3=2)).card ≤ c.factorization 3 + 1 := by
  classical
  let T := S.filter (fun r => r%3=2)
  have hleft : ∀ r ∈ S, 1+r ≠ 0 := by omega
  have hp : ∀ r ∈ S, r ≠ 0 := fun r hr => (hS r hr).ne_zero
  have hpow : (2:ℕ)^a ≠ 0 := pow_ne_zero _ (by decide)
  have hb : 2^a*c ≠ 0 := Nat.mul_ne_zero hpow hc
  have hprod : (∏ r ∈ S,r).factorization 3 ≤ 1 := by
    rw [Nat.factorization_prod_apply hp]
    by_cases hs : 3 ∈ S
    · rw [Finset.sum_eq_single_of_mem 3 hs]
      · exact Nat.prime_three.factorization_self.le
      · intro r hr hn
        exact Nat.factorization_eq_zero_of_not_dvd fun hd =>
          hn (((Nat.prime_dvd_prime_iff_eq Nat.prime_three (hS r hr)).mp hd).symm)
    · apply le_trans (b := 0)
      · apply le_of_eq
        apply Finset.sum_eq_zero
        intro r hr
        exact Nat.factorization_eq_zero_of_not_dvd fun hd =>
          hs (((Nat.prime_dvd_prime_iff_eq Nat.prime_three (hS r hr)).mp hd).symm ▸ hr)
      · decide
  have hd : (∏ p ∈ S,(1+p)) ∣ 2*(2^a*c)*(∏ p ∈ S,p) := hbal ▸ dvd_mul_left _ _
  have hv := (Nat.factorization_le_iff_dvd (Finset.prod_ne_zero_iff.mpr hleft)
    (Nat.mul_ne_zero (Nat.mul_ne_zero (by decide) hb) (Finset.prod_ne_zero_iff.mpr hp))).mpr hd 3
  rw [Nat.factorization_prod_apply hleft, Nat.factorization_mul (Nat.mul_ne_zero (by decide) hb)
    (Finset.prod_ne_zero_iff.mpr hp), Nat.factorization_mul (by decide : 2≠0) hb,
    Nat.factorization_mul hpow hc] at hv
  have ht : ¬ 3 ∣ 2^a := fun h => (by decide : ¬3∣2) (Nat.prime_three.dvd_of_dvd_pow h)
  simp only [Finsupp.add_apply, Nat.factorization_eq_zero_of_not_dvd ht,
    Nat.factorization_eq_zero_of_not_dvd (by decide : ¬3∣2), zero_add] at hv
  have hsmall : T.card ≤ ∑ r ∈ T, (1+r).factorization 3 := by
    calc
      T.card = ∑ _r ∈ T, 1 := by simp
      _ ≤ _ := Finset.sum_le_sum fun r hr => by
        have hmod := (Finset.mem_filter.mp hr).2
        exact Nat.prime_three.factorization_pos_of_dvd (by omega) (by omega)
  have hle := Finset.sum_le_sum_of_subset (Finset.filter_subset (fun r : ℕ => r%3=2) S)
    (f := fun r : ℕ => (1+r).factorization 3)
  change T.card ≤ _
  change (∑ r ∈ T, _) ≤ _ at hle
  omega

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H2_R3_H1_R1_H1_R1_H2_R1.H2 := by
  classical
  intro c hc _
  refine ⟨c.factorization 3 + 1, ?_⟩
  intro a S
  dsimp only
  intro _ _ hI hS hbal
  let f := fun p : ℕ => ordCompl[2] (1+(1+p)/2)
  have ht := terminal_count c a _ S (by obtain ⟨k,hk⟩ := hc; omega) (fun r hr => (hS r hr).1) hbal
  refine le_trans (Finset.card_le_card_of_injOn f ?_ ?_) ht
  · intro p hp
    obtain ⟨_,_,_,_,_,q,hq,hr,_,_,_,_,he,_,hm⟩ := Finset.mem_filter.mp hp
    have eq : (1+p)/2=q := by omega
    simpa [f,eq] using (Finset.mem_filter.mpr ⟨hr,hm⟩ : ordCompl[2] (1+q) ∈ S.filter (fun r => r%3=2))
  · intro p hp t ht heq
    obtain ⟨_,_,_,_,_,q,hq,hr,_,_,_,_,he,_,_⟩ := Finset.mem_filter.mp hp
    obtain ⟨_,_,_,_,_,z,hz,_,_,_,_,_,he',_,_⟩ := Finset.mem_filter.mp ht
    have eq : (1+p)/2=q := by omega
    have eq' : (1+t)/2=z := by omega
    change f p=f t at heq
    simp only [f,eq,eq'] at heq
    have hqz := same_predecessor S _ _ _ q z hS hbal hr (Finset.mem_Icc.mp (hI hr)).1 hq hz
      (Nat.ordCompl_dvd (1+q) 2) (heq ▸ Nat.ordCompl_dvd (1+z) 2)
    omega
