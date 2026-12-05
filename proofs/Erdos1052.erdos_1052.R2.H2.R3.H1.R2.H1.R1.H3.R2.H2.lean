import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R2_H1_R1_H3_R2
import Mathlib.Algebra.BigOperators.Associated
import Mathlib.Tactic.Linarith

/-! For p = 3 modulo 8 a prime divisor of the odd part of 1+p transfers the count to the 3-adic ledger. The uniqueness and terminal-count bounds build on PRs 94250 and 98881. -/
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

-- The following prime-factor lemma is from the merged OMA reduction Erdos1052.erdos_1052.R2.H2.R3.H2.R1.H2.R1.H1.R1.H2.R1.
private theorem exists_prime_mod3 : ∀ N : ℕ, N % 3 = 2 → ∃ p, p.Prime ∧ p ∣ N ∧ p % 3 = 2 := by
  intro N
  induction N using Nat.strong_induction_on with
  | _ N ih =>
    intro hN
    have hN1 : N ≠ 1 := by omega
    have hq := Nat.minFac_prime hN1
    have hqd := Nat.minFac_dvd N
    have h3 : N.minFac % 3 ≠ 0 := by
      intro h
      have : 3 ∣ N := (Nat.dvd_of_mod_eq_zero h).trans hqd
      omega
    by_cases h2 : N.minFac % 3 = 2
    · exact ⟨_, hq, hqd, h2⟩
    · have h1 : N.minFac % 3 = 1 := by omega
      obtain ⟨k, hk⟩ := hqd
      have hk2 : k % 3 = 2 := by
        have : (N.minFac * k) % 3 = 2 := by rw [← hk]; exact hN
        rw [Nat.mul_mod, h1] at this
        omega
      have hklt : k < N := by
        have := hq.two_le
        have hk0 : 0 < k := by omega
        calc k < N.minFac * k := by nlinarith
          _ = N := hk.symm
      obtain ⟨p, hp, hpd, hp2⟩ := ih k hklt hk2
      exact ⟨p, hp, hpd.trans (Dvd.intro_left _ hk.symm), hp2⟩


private theorem has_terminal {p a c u : ℕ} {S : Finset ℕ} (hc : c ≠ 0)
    (hS : ∀ r ∈ S, r.Prime) (hp : p ∈ S) (hp3 : p ≠ 3) (h8 : p%8=3)
    (hfree : ∀ r ∈ insert 3 c.primeFactors, ¬ r ∣ 1+p)
    (hb : u*(∏ q ∈ S,(1+q)) = 2*(2^a*c)*(∏ q ∈ S,q)) :
    ∃ r ∈ S, r%3=2 ∧ r ∣ 1+p := by
  classical
  have hnp : ¬ 3 ∣ p := fun h => hp3 (((Nat.prime_dvd_prime_iff_eq Nat.prime_three (hS p hp)).mp h).symm)
  have hn3 : ¬ 3 ∣ 1+p := hfree 3 (mem_insert_self ..)
  let w := (1+p)/4
  have hpag : 1+p = 4*w := by dsimp [w]; omega
  have hpm : p%3=1 := by omega
  have hs : (1+p)%3=2 := by rw [Nat.add_mod,hpm]
  rw [hpag,Nat.mul_mod] at hs
  have hw : w%3=2 := by simpa using hs
  obtain ⟨r,hr,hd,hmod⟩ := exists_prime_mod3 w hw
  have hodd : r ≠ 2 := by intro h; subst r; dsimp [w] at hd; omega
  have hd2 : ¬ r ∣ 2 := fun h => hodd ((Nat.prime_dvd_prime_iff_eq hr Nat.prime_two).mp h)
  have hdadd : r ∣ 1+p := hpag ▸ hd.trans (dvd_mul_left _ _)
  have hdc : ¬ r ∣ c := fun h => hfree r (mem_insert_of_mem (Nat.mem_primeFactors.mpr ⟨hr,h,hc⟩)) hdadd
  have hdall : r ∣ 2*(2^a*c)*(∏ q ∈ S,q) := by
    rw [← hb]
    exact (hdadd.trans (Finset.dvd_prod_of_mem (fun q : ℕ => 1+q) hp)).trans (dvd_mul_left _ _)
  have hdcore : ¬ r ∣ 2*(2^a*c) := fun h =>
    (hr.dvd_mul.mp h).elim hd2 (fun h' => (hr.dvd_mul.mp h').elim (fun hh => hd2 (hr.dvd_of_dvd_pow hh)) hdc)
  obtain ⟨q,hq,hqr⟩ := (Prime.dvd_finsetProd_iff hr.prime (fun v : ℕ => v)).mp ((hr.dvd_mul.mp hdall).resolve_left hdcore)
  exact ⟨r, ((Nat.prime_dvd_prime_iff_eq hr (hS q hq)).mp hqr) ▸ hq, hmod, hdadd⟩

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R2_H1_R1_H3_R2.H2 := by
  classical
  intro c hc _
  have hc0 : c ≠ 0 := by obtain ⟨k,hk⟩ := hc; omega
  let T := insert 3 c.primeFactors
  refine ⟨T,c.factorization 3 + 1,?_,?_⟩
  · intro r hr
    rcases mem_insert.mp hr with h|h
    · subst r; decide
    · refine ⟨Nat.prime_of_mem_primeFactors h, ?_⟩
      intro he; subst r
      have := Nat.dvd_of_mem_primeFactors h
      obtain ⟨k,hk⟩ := hc
      omega
  · intro a S
    dsimp only
    intro _ _ hI hS hbal
    have hbound := terminal_count c a _ S hc0 (fun r hr => (hS r hr).1) hbal
    let P := fun p : ℕ => ∃ r ∈ S, r%3=2 ∧ r ∣ 1+p
    let f := fun p : ℕ => if h : P p then Classical.choose h else 0
    have hf : ∀ p, P p → f p ∈ S ∧ f p%3=2 ∧ f p ∣ 1+p := by
      intro p hp
      simp only [f,dif_pos hp]
      exact Classical.choose_spec hp
    have hw : ∀ p ∈ S, (S.filter (fun q => 3 < q ∧ ordCompl[2] (1+q) = 1 ∧ q ∣ 1+p)).Nonempty →
          (∀ r ∈ T, ¬ r ∣ 1+p) → p%8=3 → P p := by
      intro p hp hq hfree hmod
      have h3 : p ≠ 3 := by
        intro he
        obtain ⟨q,hqq⟩ := hq
        obtain ⟨qs,qgt,_,hd⟩ := mem_filter.mp hqq
        rw [he] at hd
        have q2 := (hS q qs).1.dvd_of_dvd_pow (n := 2) (show q ∣ 2^2 by exact hd)
        have := Nat.le_of_dvd (by decide : 0<2) q2
        omega
      exact has_terminal hc0 (fun r hr => (hS r hr).1) hp h3 hmod hfree hbal
    refine le_trans (Finset.card_le_card_of_injOn f ?_ ?_) hbound
    · intro p hp
      obtain ⟨ps,hq,_,_,_,hfree,hmod,_⟩ := mem_filter.mp hp
      obtain ⟨hs,hm,_⟩ := hf p (hw p ps hq hfree hmod)
      exact mem_filter.mpr ⟨hs,hm⟩
    · intro p hp q hq he
      obtain ⟨ps,hp1,_,_,_,hp2,hp3,_⟩ := mem_filter.mp hp
      obtain ⟨qs,hq1,_,_,_,hq2,hq3,_⟩ := mem_filter.mp hq
      obtain ⟨rs,_,hr⟩ := hf p (hw p ps hp1 hp2 hp3)
      have hr' := (hf q (hw q qs hq1 hq2 hq3)).2.2
      exact same_predecessor S _ _ _ p q hS hbal rs (mem_Icc.mp (hI rs)).1 ps qs hr (he ▸ hr')
