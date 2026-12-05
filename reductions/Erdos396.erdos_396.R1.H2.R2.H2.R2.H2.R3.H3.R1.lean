import OMAReductions.R_Erdos396_erdos_396_R1_H2_R2_H2_R2_H2_R3

/-!
For a window of length k+1, the small-prime test below uses the exceptional
residue from epowell40's PR 55198. Its termwise valuation comparison is
adapted here to prove the factorial-times-binomial certificate required by
this target. For large primes we pay the full multiplicity with actual
Kummer carries, including propagated carries in the stripped cofactor.
The second-level test in the upper size range is related to PR 53630.
PR 57585 gives a complementary valuation identity for translated endpoints.
-/

namespace OMA.R_Erdos396_erdos_396_R1_H2_R2_H2_R2_H2_R3_H3_R1

open Finset

-- The valuation comparison below adapts epowell40's proof in PR 55198.
lemma sumVal (p L : ℕ) [Fact p.Prime] :
    ∑ i ∈ range L, padicValNat p (i + 1) = padicValNat p L.factorial := by
  induction L with
  | zero => simp
  | succ L ih =>
    rw [sum_range_succ, ih, Nat.factorial_succ,
      padicValNat.mul (Nat.succ_ne_zero L) (Nat.factorial_ne_zero L), add_comm]
lemma smaller_val {p L i : ℕ} [Fact p.Prime] (hp : p.Prime) (hi : i < L) (h2 : 2*p ≤ L) :
    padicValNat p (i+1) < padicValNat p L.factorial := by
  let j := if i+1 = p then 2*p-1 else p-1
  have hp2 := hp.two_le
  have hj : j < L := by dsimp [j]; split <;> omega
  have hne : i ≠ j := by dsimp [j]; split <;> omega
  have hd : p ∣ j+1 := by
    dsimp [j]
    split
    · rw [Nat.sub_add_cancel (by omega : 1 ≤ 2 * p)]
      exact dvd_mul_left _ _
    · rw [Nat.sub_add_cancel (by omega : 1 ≤ p)]
  have hpos : 1 ≤ padicValNat p (j+1) := one_le_padicValNat_of_dvd (Nat.succ_ne_zero j) hd
  have hs : ({i,j} : Finset ℕ) ⊆ range L := by
    intro x hx
    simp only [mem_insert, mem_singleton] at hx
    rcases hx with rfl | rfl <;> exact mem_range.mpr (by assumption)
  have he := Finset.sum_le_sum_of_subset_of_nonneg (f := fun r => padicValNat p (r+1)) hs
    (fun _ _ _ => Nat.zero_le _)
  rw [Finset.sum_pair hne, sumVal] at he
  omega

lemma sameVal {p x y : ℕ} [Fact p.Prime] (hx : 0 < x) (hy : 0 < y)
    (h : p ^ (padicValNat p y + 1) ∣ x+y) : padicValNat p x = padicValNat p y := by
  have hx0 : p ^ padicValNat p y ∣ x :=
    (Nat.dvd_add_left pow_padicValNat_dvd).mp ((pow_dvd_pow p (Nat.le_succ _)).trans h)
  have hlo := (padicValNat_dvd_iff_le hx.ne').mp hx0
  by_contra bad
  have hx1 := (padicValNat_dvd_iff_le hx.ne').mpr
    (show padicValNat p y + 1 ≤ padicValNat p x by omega)
  exact pow_succ_padicValNat_not_dvd hy.ne' ((Nat.dvd_add_right hx1).mp h)


theorem val_desc_sum {m n p : ℕ} [Fact p.Prime] (hm : m ≤ n) :
    padicValNat p (n.descFactorial m) = ∑ i ∈ range m, padicValNat p (n-i) := by
  induction m with
  | zero => simp
  | succ j ih =>
    have hj : j ≤ n := by omega
    rw [Nat.descFactorial_succ, padicValNat.mul (by omega)
      (Nat.descFactorial_pos.mpr hj).ne', ih hj, sum_range_succ, add_comm]

theorem smallCert {L n : ℕ} (hL : L ≤ n) (hf : L.factorial ∣ n+1)
    (except : ∀ p : ℕ, p.Prime → p ≤ L → L < 2*p → ¬ p^2 ∣ n+1-p) :
    ∃ E : ℕ → ℕ, ∀ p : ℕ, p.Prime → p ≤ L →
      p^(E p) ∣ n+1 ∧
        L.factorial.factorization p + (n.choose L).factorization p ≤ E p := by
  refine ⟨fun p => L.factorial.factorization p, ?_⟩
  intro p hp hpL
  have hex := except p hp hpL
  let : Fact p.Prime := ⟨hp⟩
  have hpF : p ∣ L.factorial := Nat.dvd_factorial hp.pos hpL
  have hpN := hpF.trans hf
  have hterms (i : ℕ) (hi : i ∈ range L) :
      padicValNat p (n-i) = padicValNat p (i+1) := by
    have hi' := mem_range.mp hi
    have hx : 0 < n-i := by omega
    have hsum : n-i+(i+1) = n+1 := by omega
    by_cases h2 : 2*p ≤ L
    · apply sameVal hx (Nat.succ_pos _)
      rw [hsum]
      exact ((pow_dvd_pow p (smaller_val hp hi' h2)).trans pow_padicValNat_dvd).trans hf
    by_cases hd : p ∣ i+1
    · obtain ⟨v, hv⟩ := (show p ∣ i+1 from hd)
      have he : i+1 = p := by
        rcases v with _ | v
        · simp at hv
        · cases v with
          | zero => simpa using hv
          | succ v => rw [Nat.mul_succ, Nat.mul_succ] at hv; omega
      have hd1 : p ∣ n-i := (Nat.dvd_add_left hd).mp (hsum ▸ hpN)
      have hlo := one_le_padicValNat_of_dvd hx.ne' hd1
      have hn : n-i = n+1-p := by omega
      have hhi : ¬ 2 ≤ padicValNat p (n-i) := by
        intro h
        exact hex (by omega) (hn ▸ (padicValNat_dvd_iff_le hx.ne').mpr h)
      rw [he, padicValNat_self]
      omega
    · have hnd : ¬ p ∣ n-i := fun h => hd ((Nat.dvd_add_right h).mp (hsum ▸ hpN))
      rw [padicValNat.eq_zero_of_not_dvd hnd, padicValNat.eq_zero_of_not_dvd hd]
  have he := val_desc_sum (p := p) hL
  rw [Finset.sum_congr rfl hterms, sumVal, Nat.descFactorial_eq_factorial_mul_choose,
    padicValNat.mul (Nat.factorial_ne_zero _) (Nat.choose_pos hL).ne'] at he
  refine ⟨(Nat.ordProj_dvd _ _).trans hf, ?_⟩
  simpa only [Nat.factorization_def _ hp] using he.le

lemma ep_above_cube_carry {p n i : ℕ}
    (hp : p.Prime) (hin : i < n) (hip : 2 * i < p) (hd : p ∣ n - i)
    (hcube : 2 * n < p ^ 3) :
    ((n - i).factorization p ≤
      ((Icc 1 (Nat.log p (2 * n))).filter fun j => p ^ j ≤ 2 * (n % p ^ j)).card) ↔
    p ^ 2 ≤ 2 * (n % p ^ 2) := by
  have hn : 0 < n - i := by omega
  have hlog := Nat.log_lt_of_lt_pow (by omega : 2*n ≠ 0) hcube
  have hs : n = (n - i) + i := by omega
  have hres (q : ℕ) (hdq : q ∣ n - i) (hiq : i < q) : n % q = i := by
    calc
      n % q = ((n-i) + i) % q := congrArg (fun x => x % q) hs
      _ = i := by simp [Nat.add_mod, Nat.mod_eq_zero_of_dvd hdq, Nat.mod_eq_of_lt hiq]
  have hr := hres p hd (by omega)
  constructor
  · intro hv
    obtain ⟨j, hj⟩ := Finset.card_pos.mp (lt_of_lt_of_le (hp.factorization_pos_of_dvd hn.ne' hd) hv)
    obtain ⟨hj, hc⟩ := Finset.mem_filter.mp hj
    obtain ⟨hlo, hhi⟩ := Finset.mem_Icc.mp hj
    have hh : j = 1 ∨ j = 2 := by omega
    rcases hh with rfl | rfl
    · simp [hr] at hc
      omega
    · exact hc
  · intro hc
    have hp2 : p ≤ p ^ 2 := by
      simpa using (Nat.pow_le_pow_right hp.pos (by decide : 1 ≤ 2))
    have hsmall : (n - i).factorization p ≤ 1 := by
      by_contra! hh
      have hd2 := (hp.pow_dvd_iff_le_factorization hn.ne').2 (show 2 ≤ (n-i).factorization p by omega)
      have hr2 := hres (p^2) hd2 (by omega)
      omega
    apply le_trans hsmall
    apply Finset.one_le_card.mpr
    have hmod := Nat.mod_le n (p^2)
    have hj : 2 ≤ Nat.log p (2*n) := Nat.le_log_of_pow_le hp.one_lt (by omega)
    exact ⟨2, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by decide, hj⟩, hc⟩⟩

/-- Carries of the stripped cofactor survive after a block of low digits is
inserted. The units column contributes a separate carry when it doubles past p. -/
def H1 : Prop :=
  ∀ p n i v c : ℕ, p.Prime → n = c * p ^ v + i → i < p → 0 < v →
    c.centralBinom.factorization p + (if p ≤ 2 * i then 1 else 0) ≤
      ((Icc 1 (Nat.log p (2 * n))).filter fun j => p ^ j ≤ 2 * (n % p ^ j)).card

/-- Search only the admissible residues for small primes. At a large prime
dividing a term, test one residue above the cube-root threshold, and use the
central binomial coefficient of the stripped cofactor in the remaining range. -/
def H2 : Prop :=
  ∀ k : ℕ, 5 ≤ k → ∃ n : ℕ, k + 1 ≤ n ∧ (k + 1).factorial ∣ n + 1 ∧
    (∀ p : ℕ, p.Prime → p ≤ k + 1 → k + 1 < 2 * p → ¬ p ^ 2 ∣ n + 1 - p) ∧
    (∀ i : ℕ, i ≤ k → ∀ p : ℕ, p.Prime → k + 1 < p → p ∣ n - i →
      if 2 * i < p ∧ 2 * n < p ^ 3 then p ^ 2 ≤ 2 * (n % p ^ 2)
      else let v := (n - i).factorization p
           let c := (n - i) / p ^ v
           v ≤ c.centralBinom.factorization p + (if p ≤ 2 * i then 1 else 0))

theorem main : H1 → H2 → OMA.R_Erdos396_erdos_396_R1_H2_R2_H2_R2_H2_R3.H3 := by
  intro lift hsearch _ _ k hk
  obtain ⟨n, hn, hf, hex, hprime⟩ := hsearch k hk
  refine ⟨n, hn, smallCert hn hf hex, ?_⟩
  intro p hp hkp i hi
  by_cases hd : p ∣ n - i
  · have htest := hprime i hi p hp hkp hd
    have hin : i < n := by omega
    by_cases hcut : 2 * i < p ∧ 2 * n < p ^ 3
    · rw [if_pos hcut] at htest
      exact (ep_above_cube_carry hp hin hcut.1 hd hcut.2).2 htest
    · rw [if_neg hcut] at htest
      let v := (n - i).factorization p
      let c := (n - i) / p ^ v
      have hv : 0 < v := hp.factorization_pos_of_dvd (by omega) hd
      have hc : c * p ^ v = n - i := Nat.div_mul_cancel (Nat.ordProj_dvd _ _)
      have hrepr : n = c * p ^ v + i := by omega
      exact htest.trans (lift p n i v c hp hrepr (by omega) hv)
  · rw [Nat.factorization_eq_zero_of_not_dvd hd]
    exact Nat.zero_le _

end OMA.R_Erdos396_erdos_396_R1_H2_R2_H2_R2_H2_R3_H3_R1
