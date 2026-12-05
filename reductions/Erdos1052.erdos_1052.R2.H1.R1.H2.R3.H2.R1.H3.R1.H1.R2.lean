import OMAReductions.R_Erdos1052_erdos_1052_R2_H1_R1_H2_R3_H2_R1_H3_R1
import Mathlib

/-! Credit: Acelogic classified the sources in PR 56360; proxical split binary and other external sources in PR 71188. For donors to q, the q-primary part of every external exponent can be discarded at every donor-prime power. We separate the resulting linear large-prime sources from the genuine q-free powers. -/

namespace DonorCompression

private theorem coprime_phi {p q j : ℕ} (hp : p.Prime) (hq : q.Prime) (oddq : q ≠ 2)
    (sends : q ∣ p+1) : q.Coprime ((p^(j+1)).totient) := by
  have qp : ¬q ∣ p := by
    intro h
    have z := Nat.dvd_sub sends h
    have := hq.not_dvd_one (by simpa using z)
    contradiction
  have qprev : ¬q ∣ p-1 := by
    intro h
    have eq : p+1 = (p-1)+2 := by have := hp.two_le; omega
    rw [eq] at sends
    have two : q ∣ 2 := (Nat.dvd_add_right h).mp sends
    exact oddq ((Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp two)
  rw [Nat.totient_prime_pow_succ hp]
  exact ((hq.coprime_iff_not_dvd.mpr qp).pow_right j).mul_right (hq.coprime_iff_not_dvd.mpr qprev)

/-- All prime-power divisibilities at a donor survive removal of a q-power from the exponent. -/
theorem strip {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (oddq : q≠2) (sends : q∣p+1)
    (x j t : ℕ) : p^j ∣ x^(q^t)+1 ↔ p^j ∣ x+1 := by
  cases j with
  | zero => simp
  | succ j =>
    let N := p^(j+1)
    let : NeZero N := ⟨pow_ne_zero _ hp.ne_zero⟩
    have dpos : 0 < q^t := pow_pos hq.pos _
    have od : Odd (q^t) := (hq.odd_of_ne_two oddq).pow
    have cp : (Nat.card (ZMod N)ˣ).Coprime (q^t) := by
      rw [Nat.card_eq_fintype_card, ZMod.card_units_eq_totient]
      exact (coprime_phi hp hq oddq sends).symm.pow_right t
    have primeD : p ∣ N := dvd_pow_self _ (by omega)
    by_cases px : p∣x
    · have hpower := px.trans (dvd_pow_self x dpos.ne')
      have kill {z : ℕ} (hz : p∣z) : ¬N∣z+1 := by
        intro hn
        exact hp.not_dvd_one ((Nat.dvd_add_right hz).mp (primeD.trans hn))
      exact iff_of_false (kill hpower) (kill px)
    · let u : (ZMod N)ˣ := ZMod.unitOfCoprime x ((hp.coprime_iff_not_dvd.mpr px).symm.pow_right (j+1))
      have negD : ((-1 : (ZMod N)ˣ)^(q^t)) = -1 := od.neg_one_pow
      have power_iff : u^(q^t) = -1 ↔ u = -1 := by
        constructor
        · intro h
          exact (powCoprime cp).injective (show u^(q^t) = (-1)^(q^t) by rw [h,negD])
        · intro h
          rw [h,negD]
      have xcoe : (u : ZMod N) = (x : ZMod N) := rfl
      change N ∣ x^(q^t)+1 ↔ N ∣ x+1
      rw [← ZMod.natCast_eq_zero_iff, ← ZMod.natCast_eq_zero_iff]
      push_cast
      simp only [← xcoe, ← Units.val_pow_eq_pow_val, add_eq_zero_iff_eq_neg]
      change ((↑(u^(q^t)) : ZMod N) = ↑(-1 : (ZMod N)ˣ)) ↔ ((↑u : ZMod N) = ↑(-1 : (ZMod N)ˣ))
      simpa only [Units.val_inj] using power_iff



theorem block_iff {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (oddq : q≠2) (sends : q∣p+1)
    (r e j : ℕ) : p^j ∣ 1+r^e ↔ p^j ∣ 1+r^((ordCompl[q] e)) := by
  have eq : (ordCompl[q] e) * q^(e.factorization q) = e :=
    (Nat.mul_comm ..).trans (Nat.ordProj_mul_ordCompl_eq_self e q)
  simpa only [← pow_mul, eq, Nat.add_comm 1] using
    strip hp hq oddq sends (r^((ordCompl[q] e))) j (e.factorization q)

/-- A source smaller than the receiving prime needs a large *compressed* exponent. -/
theorem small_base {r p q u : ℕ} (hr : r < q) (hr0 : 0 < r) (hq : 0 < q) (large : q^q < p)
    (feeds : p ∣ 1+r^u) : q < u := by
  by_contra! h
  have strict := Nat.pow_lt_pow_left hr (n:=q) (by omega)
  have bound : r^u ≤ r^q := Nat.pow_le_pow_right hr0 h
  have := Nat.le_of_dvd (by positivity : 0 < 1+r^u) feeds
  omega

theorem linear_source {r p q : ℕ} (rp : r.Prime) (pp : p.Prime) (hq : 2 < q)
    (large : q^q < p) (feeds : p ∣ 1+r) : 2*p ≤ r+1 ∧ r ≠ 2 := by
  have qle : q ≤ q^q := Nat.le_self_pow (by omega) q
  have ple := Nat.le_of_dvd (by positivity : 0 < 1+r) feeds
  have r2 : r ≠ 2 := by
    intro e
    subst r
    omega
  have ro := rp.mod_two_eq_one_iff_ne_two.mpr r2
  have po := pp.mod_two_eq_one_iff_ne_two.mpr (by omega)
  obtain ⟨k,hk⟩ := feeds
  have k2 : 2 ≤ k := by
    by_contra! h
    interval_cases k <;> simp_all
    omega
  exact ⟨by nlinarith, r2⟩

end DonorCompression

namespace OMA.R_Erdos1052_erdos_1052_R2_H1_R1_H2_R3_H2_R1_H3_R1_H1_R2

open DonorCompression

/-- Pure q-power exponents leave a linear source at a larger repeated prime. -/
def H1 : Prop :=
  ∀ q : ℕ, ∃ K : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    let S := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1)
    let R := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p ≠ 1)
    4 ≤ S.card → q ∈ R →
    ((S.filter (fun p => q ∣ p+1)).filter (fun p => q^q < p ∧ 
      ∃ r ∈ R, r ≠ q ∧ n.factorization r = q^((n.factorization r).factorization q) ∧
        2*p ≤ r+1 ∧ p ∣ 1+r)).card ≤ K

/-- All remaining sources have a nontrivial q-free exponent. Below q it must exceed q. -/
def H2 : Prop :=
  ∀ q : ℕ, ∃ K : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    let S := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1)
    let R := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p ≠ 1)
    4 ≤ S.card → q ∈ R →
    ((S.filter (fun p => q ∣ p+1)).filter (fun p => q^q < p ∧ 
      ∃ r ∈ n.primeFactors, r ≠ q ∧ (r=2 ∨ r∈R) ∧
        2 ≤ (ordCompl[q] (n.factorization r)) ∧ ¬ q ∣ (ordCompl[q] (n.factorization r)) ∧
        (r < q → q < (ordCompl[q] (n.factorization r))) ∧
        p ∣ 1+r^((ordCompl[q] (n.factorization r))))).card ≤ K

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R2_H1_R1_H2_R3_H2_R1_H3_R1.H1 := by
  classical
  intro h₁ h₂ q
  obtain ⟨k₁,h₁⟩ := h₁ q
  obtain ⟨k₂,h₂⟩ := h₂ q
  refine ⟨k₁+k₂,?_⟩
  intro n hn S R hS hqR
  let T := S.filter (fun p => q∣p+1)
  let low := T.filter (fun p => q^q < p ∧ ∃ r∈R, r≠q ∧
    n.factorization r=q^((n.factorization r).factorization q) ∧ 2*p≤r+1 ∧ p∣1+r)
  let high := T.filter (fun p => q^q < p ∧ ∃ r∈n.primeFactors, r≠q ∧
    (r=2 ∨ r∈R) ∧ 2≤(ordCompl[q] (n.factorization r)) ∧ ¬q∣(ordCompl[q] (n.factorization r)) ∧
    (r < q → q < (ordCompl[q] (n.factorization r))) ∧ p∣1+r^((ordCompl[q] (n.factorization r))))
  have hpq := Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hqR).1
  have q2 : q≠2 := (Finset.mem_filter.mp hqR).2.1
  have qbig : 2 < q := lt_of_le_of_ne hpq.two_le (Ne.symm q2)
  calc
    _ ≤ (low ∪ high).card := by
      apply Finset.card_le_card
      intro p hp
      obtain ⟨ht,large,r,hr,hrq,hkind,hdiv⟩ := Finset.mem_filter.mp hp
      have qp := (Finset.mem_filter.mp ht).2
      have ps := (Finset.mem_filter.mp ht).1
      have pp := Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp ps).1
      have rp := Nat.prime_of_mem_primeFactors hr
      have ep := rp.factorization_pos_of_dvd (Nat.mem_primeFactors.mp hr).2.2 (Nat.dvd_of_mem_primeFactors hr)
      have reduced : p∣1+r^((ordCompl[q] (n.factorization r))) := by
        simpa only [pow_one] using (block_iff pp hpq q2 qp r (n.factorization r) 1).mp (by simpa only [pow_one] using hdiv)
      by_cases small : (ordCompl[q] (n.factorization r)) = 1
      · have lin : p∣1+r := by simpa [small] using reduced
        obtain ⟨jump,r2⟩ := linear_source rp pp qbig large lin
        have pure := Nat.ordProj_mul_ordCompl_eq_self (n.factorization r) q
        change q^((n.factorization r).factorization q) * (ordCompl[q] (n.factorization r)) = _ at pure
        rw [small,mul_one] at pure
        exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨ht,large,r,hkind.resolve_left r2,hrq,
          pure.symm,jump,lin⟩)
      · have pos := Nat.ordCompl_pos q ep.ne'
        change 0 < (ordCompl[q] (n.factorization r)) at pos
        exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨ht,large,r,hr,hrq,hkind,by omega,
          Nat.not_dvd_ordCompl hpq ep.ne',fun hrlt => small_base hrlt rp.pos hpq.pos large reduced,reduced⟩)
    _ ≤ low.card + high.card := Finset.card_union_le _ _
    _ ≤ k₁+k₂ := Nat.add_le_add (h₁ n hn hS hqR) (h₂ n hn hS hqR)

end OMA.R_Erdos1052_erdos_1052_R2_H1_R1_H2_R3_H2_R1_H3_R1_H1_R2
