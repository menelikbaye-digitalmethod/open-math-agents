import OMAReductions.R_arxiv_2604_17847_R1_H1_R1
import Mathlib.Dynamics.PeriodicPts.Lemmas

-- Reduction arxiv-2604.17847.R1.H1.R1.H2.R1 of step arxiv-2604.17847.R1.H1.R1.H2
-- Credit: @Nutcasey

namespace OMA.R_arxiv_2604_17847_R1_H1_R1_H2_R1

open OMA.S_arxiv_2604_17847
open OMA.R_arxiv_2604_17847_R1_H1_R1

-- The Pisano period is the minimal period of the orbit of (0, 1).
lemma pisano_dvd_of_return {q k : ℕ} (hk : q ∣ Nat.fib k)
    (hone : Nat.fib (k + 1) ≡ 1 [MOD q]) (hP : 0 < pisano q) :
    pisano q ∣ k := by
  let T := fun x : ZMod q × ZMod q => (x.2, x.1 + x.2)
  let x : ZMod q × ZMod q := (0, 1)
  have orbit (n : ℕ) : T^[n] x = ((Nat.fib n : ZMod q), (Nat.fib (n + 1) : ZMod q)) := by
    induction n with
    | zero => simp [x]
    | succ n ih =>
      rw [Function.iterate_succ_apply', ih]
      simp [T, Nat.fib_add_two]
  have ret (n : ℕ) : Function.IsPeriodicPt T n x ↔
      q ∣ Nat.fib n ∧ Nat.fib (n + 1) ≡ 1 [MOD q] := by
    change T^[n] x = x ↔ _
    rw [orbit]
    change (_, _) = (0, 1) ↔ _
    rw [Prod.mk.injEq, ZMod.natCast_eq_zero_iff, ← Nat.cast_one (R := ZMod q),
      ZMod.natCast_eq_natCast_iff]
  have periodic : 0 < pisano q ∧ ∀ n : ℕ, Nat.fib (n + pisano q) ≡ Nat.fib n [MOD q] :=
    Nat.sInf_mem (Nat.nonempty_of_pos_sInf
    (s := {j : ℕ | 0 < j ∧ ∀ n : ℕ, Nat.fib (n + j) ≡ Nat.fib n [MOD q]}) hP)
  have atP := (ret (pisano q)).mpr ⟨Nat.modEq_zero_iff_dvd.mp (by simpa using periodic.2 0),
      by simpa [Nat.add_comm] using periodic.2 1⟩
  let M := Function.minimalPeriod T x
  have pos : 0 < M := Function.minimalPeriod_pos_of_mem_periodicPts ⟨pisano q, hP, atP⟩
  have start := (ret M).mp (Function.isPeriodicPt_minimalPeriod T x)
  have eq : pisano q = M := by
    apply OMA.R_arxiv_2604_17847_R1.pisano_eq_of_certificate pos
        ⟨Nat.modEq_zero_iff_dvd.mpr start.1, start.2⟩
    intro j hj h
    have hd := ((ret j).mpr ⟨Nat.modEq_zero_iff_dvd.mp h.1, h.2⟩).minimalPeriod_dvd
    exact (Nat.not_le_of_lt j.isLt) (Nat.le_of_dvd hj hd)
  rw [eq]
  exact ((ret k).mpr ⟨hk, hone⟩).minimalPeriod_dvd

-- Cassini forces a return by four times the first zero.
lemma pisano_dvd_four_rank {q : ℕ} (hP : 0 < pisano q) :
    pisano q ∣ 4 * rankOfApparition q := by
  let z := rankOfApparition q
  have first := fib_at_rank q
  have twice := first.trans (Nat.fib_dvd _ _ (dvd_mul_left z 2))
  have fourth := twice.trans (Nat.fib_dvd _ _ (dvd_mul_left (2*z) 2))
  have zero : (Nat.fib z : ZMod q) = 0 := (ZMod.natCast_eq_zero_iff ..).mpr first
  have zero2 : (Nat.fib (2*z) : ZMod q) = 0 := (ZMod.natCast_eq_zero_iff ..).mpr twice
  have det := congrArg (fun x : ZMod q => x^2) (signed_cassini q z)
  change (((Nat.fib (z+1) : ZMod q)^2 - (Nat.fib z : ZMod q) * Nat.fib (z+1) -
    (Nat.fib z : ZMod q)^2)^2) = _ at det
  have sign : (((-1 : ZMod q)^z)^2) = 1 := by
    rw [← pow_mul, Nat.mul_comm z 2, pow_mul, neg_one_sq, one_pow]
  have one : ((Nat.fib (z+1) : ZMod q)^2)^2 = 1 := by
    simpa [zero, sign] using det
  have ret : Nat.fib (2*(2*z)+1) ≡ 1 [MOD q] := by
    apply (ZMod.natCast_eq_natCast_iff ..).mp
    simpa [Nat.fib_two_mul_add_one, Nat.cast_add, Nat.cast_pow, zero2, zero] using one
  rw [show 4*z = 2*(2*z) by omega]
  exact pisano_dvd_of_return fourth ret hP

-- Normalising by the common divisor leaves at most three positive residues.
lemma zero_branch_residue {q r : ℕ} (hq : q.Prime) (hl : 53 < q)
    (hr : r < pisano q) (hrpos : 0 < r)
    (test : ∀ m : Fin (q * rankOfApparition q), 0 < m.val → m.val ≡ r [MOD pisano q] →
      q ∣ (Nat.fib m.val / Nat.fib (r.gcd (pisano q))).totient)
    (zero : q ∣ Nat.fib (r.gcd (pisano q))) :
    let z := rankOfApparition q
    pisano q = 4 * z ∧ r = 3 * z ∧ Odd z := by
  let P := pisano q
  let g := r.gcd P
  let z := rankOfApparition q
  have hP : 0 < P := Nat.zero_lt_of_lt hr
  have hg : 0 < g := Nat.gcd_pos_of_pos_right r hP
  have hzdg : z ∣ g := rank_dvd_iff_fib.mpr zero
  have hz : 0 < z := Nat.pos_of_dvd_of_pos hzdg hg
  have hrbound : r < q * z := hr.trans ((period_le_four_rank hP).trans_lt
    (Nat.mul_lt_mul_of_pos_right (by omega) hz))
  have different : r ≠ g := by
    intro he
    have bad := test ⟨r, hrbound⟩ hrpos (Nat.ModEq.refl r)
    change q ∣ (Nat.fib r / Nat.fib g).totient at bad
    rw [he, Nat.div_self (Nat.fib_pos.mpr hg), Nat.totient_one] at bad
    exact hq.not_dvd_one bad
  obtain ⟨a, ha⟩ : g ∣ r := Nat.gcd_dvd_left _ _
  obtain ⟨b, hb⟩ : g ∣ P := Nat.gcd_dvd_right _ _
  have hab : a < b := by
    apply Nat.lt_of_mul_lt_mul_left
    rwa [← ha, ← hb]
  have haone : a ≠ 1 := by
    intro h
    exact different (by simpa [h] using ha)
  have hapos : 0 < a := Nat.pos_of_ne_zero fun h => by simp [h, hrpos.ne'] at ha
  have cop : a.Coprime b := by
    have he : g = g * (a.gcd b) := calc
      g = r.gcd P := rfl
      _ = _ := by nth_rw 1 [ha, hb]; exact Nat.gcd_mul_left _ _ _
    exact Nat.eq_of_mul_eq_mul_left hg (by simpa using he.symm)
  have bdiv : b ∣ 4 := by
    exact Nat.dvd_of_mul_dvd_mul_left hg (show g * b ∣ g * 4 from by
      rw [← hb, mul_comm g 4]
      exact (pisano_dvd_four_rank hP).trans (Nat.mul_dvd_mul_left 4 hzdg))
  have bpos : 0 < b := hab.trans' hapos
  have bchoices : b = 1 ∨ b = 2 ∨ b = 4 := by
    have bound := Nat.le_of_dvd (by decide : 0 < 4) bdiv
    interval_cases b <;> simp_all
  have beq : b = 4 := by omega
  have aeq : a = 3 := by
    have hne : a ≠ 2 := by
      intro h
      rw [h, beq] at cop
      exact (by decide : ¬ Nat.Coprime 2 4) cop
    omega
  have gz : g = z := by
    have bound : P ≤ 4 * z := period_le_four_rank hP
    rw [hb, beq, mul_comm] at bound
    exact Nat.le_antisymm (by omega) (Nat.le_of_dvd hg hzdg)
  have pEq : pisano q = 4 * z := by simpa [beq, gz, mul_comm] using hb
  have rEq : r = 3 * z := by simpa [aeq, gz, mul_comm] using ha
  refine ⟨pEq, rEq, ?_⟩
  by_contra hn
  have even : Even z := Nat.not_odd_iff_even.mp hn
  have first := fib_at_rank q
  have twice := first.trans (Nat.fib_dvd _ _ (dvd_mul_left z 2))
  have zz : (Nat.fib z : ZMod q) = 0 := (ZMod.natCast_eq_zero_iff ..).mpr first
  have det := signed_cassini q z
  change (Nat.fib (z+1) : ZMod q)^2 - (Nat.fib z : ZMod q) * Nat.fib (z+1) -
    (Nat.fib z : ZMod q)^2 = _ at det
  have sq : (Nat.fib (z+1) : ZMod q)^2 = 1 := by
    simpa [zz, even.neg_one_pow] using det
  have ret : Nat.fib (2*z+1) ≡ 1 [MOD q] := by
    apply (ZMod.natCast_eq_natCast_iff ..).mp
    simpa [Nat.fib_two_mul_add_one, Nat.cast_add, Nat.cast_pow, zz] using sq
  have hdiv := Nat.le_of_dvd (show 0 < 2*z by omega) (pisano_dvd_of_return twice ret hP)
  omega

-- For a prime multiplier, a witness prime must have that exact normalized rank.
lemma exact_rank_of_fib_dvd {q d l p : ℕ} (hq : q.Prime) (hd : 0 < d)
    (hP : pisano q = 4 * d) (hbad : ¬ q ∣ (Nat.fib (pisano q)).totient)
    (hl : l.Prime) (hp : p.Prime) (hc : p ≡ 1 [MOD q])
    (hf : p ∣ Nat.fib (d * l)) :
    rankOfApparition p / (rankOfApparition p).gcd d = l := by
  have Ppos : 0 < pisano q := by omega
  have no : ¬ p ∣ Nat.fib d := by
    intro h
    have dvdP : d ∣ pisano q := by rw [hP]; exact dvd_mul_left _ _
    exact hbad ((totient_witness_iff hq Ppos).mpr
      (Or.inr ⟨p, hp, hc, h.trans (Nat.fib_dvd _ _ dvdP)⟩))
  have div := (normalized_rank_test hd).mp hf
  rcases (Nat.dvd_prime hl).mp div with he | he
  · exfalso
    apply no
    have atOne : rankOfApparition p / (rankOfApparition p).gcd d ∣ 1 := by rw [he]
    simpa only [Nat.mul_one] using (normalized_rank_test hd).mpr atOne
  · exact he

lemma third_residue_early_prime_coverage {q d : ℕ} (hq : q.Prime) (hl : 53 < q)
    (hrank : d = rankOfApparition q) (hP : pisano q = 4 * d)
    (hbad : ¬ q ∣ (Nat.fib (pisano q)).totient)
    (test : ∀ m : Fin (q * rankOfApparition q), 0 < m.val → m.val ≡ 3 * d [MOD pisano q] →
      q ∣ (Nat.fib m.val / Nat.fib d).totient) (hd : 0 < d) :
    ∀ l < q, l.Prime → l % 4 = 3 →
      ∃ p : ℕ, p.Prime ∧ p ≡ 1 [MOD q] ∧ rankOfApparition p / (rankOfApparition p).gcd d = l := by
  intro l hlt hlp hlc
  have congr : d * l ≡ 3 * d [MOD pisano q] := by
    rw [hP, mul_comm 4 d, mul_comm 3 d]
    exact (show l ≡ 3 [MOD 4] from hlc).mul_left' d
  have early : d * l < q * rankOfApparition q := by
    rw [← hrank, mul_comm q d]
    exact Nat.mul_lt_mul_of_pos_left hlt hd
  have pos := Nat.mul_pos hd hlp.pos
  have has := test ⟨d * l, early⟩ pos congr
  have full := has.trans (Nat.totient_dvd_of_dvd
    (Nat.div_dvd_of_dvd (Nat.fib_dvd _ _ (dvd_mul_right d l))))
  have first := (first_square_after_period hq (by omega) (by omega) hbad).1
  rcases (totient_witness_iff hq pos).mp full with sq | ⟨p, hp, hc, hf⟩
  · have bound := Nat.le_of_dvd pos (rank_dvd_iff_fib.mpr sq)
    rw [first] at bound
    exact (not_le_of_gt early bound).elim
  · exact ⟨p, hp, hc, exact_rank_of_fib_dvd hq hd hP hbad hlp hp hc hf⟩

lemma gcd_three_four_mul (d : ℕ) : (3 * d).gcd (4 * d) = d := by
  rw [Nat.gcd_mul_right]
  simp

lemma prime_factor_three_mod_four {t : ℕ} (ht : t % 4 = 3) :
    ∃ l : ℕ, l.Prime ∧ l % 4 = 3 ∧ l ∣ t := by
  induction t using Nat.strong_induction_on with
  | h t ih =>
    by_cases hp : t.Prime
    · exact ⟨t, hp, ht, dvd_refl _⟩
    obtain ⟨a, had, ha1, hat⟩ := Nat.exists_dvd_of_not_prime2 (by omega) hp
    obtain ⟨b, hb⟩ := had
    have hb1 : 1 < b := by
      by_contra! h
      interval_cases b <;> simp_all
    have hbt : b < t := by
      rw [hb]
      have h := Nat.mul_lt_mul_of_pos_right ha1 (show 0 < b by omega)
      simpa using h
    have hmod : a % 4 * (b % 4) % 4 = 3 := by
      rw [← Nat.mul_mod, ← hb, ht]
    have haodd : a % 4 = 1 ∨ a % 4 = 3 := by
      generalize ha : a % 4 = x at *
      generalize hb' : b % 4 = y at *
      have hx : x < 4 := ha ▸ Nat.mod_lt _ (by decide)
      have hy : y < 4 := hb' ▸ Nat.mod_lt _ (by decide)
      interval_cases x <;> interval_cases y <;> simp_all
    rcases haodd with ha | ha
    · have hbmod : b % 4 = 3 := by simpa [ha] using hmod
      obtain ⟨l, hl, hc, hdiv⟩ := ih b hbt hbmod
      exact ⟨l, hl, hc, hdiv.trans (hb ▸ dvd_mul_left b a)⟩
    · obtain ⟨l, hl, hc, hdiv⟩ := ih a hat ha
      exact ⟨l, hl, hc, hdiv.trans (hb ▸ dvd_mul_right a b)⟩

-- For a fixed third-quarter residue, the prime cover tests are also sufficient for the finite test.
lemma third_residue_early_test {q d : ℕ} (hq : q.Prime)
    (hrank : d = rankOfApparition q) (hP : pisano q = 4 * d)
    (hbad : ¬ q ∣ (Nat.fib (pisano q)).totient) (hd : 0 < d)
    (cover : ∀ l < q, l.Prime → l % 4 = 3 →
      ∃ p : ℕ, p.Prime ∧ p ≡ 1 [MOD q] ∧ rankOfApparition p / (rankOfApparition p).gcd d = l) :
    ∀ m : Fin (q * rankOfApparition q), 0 < m.val → m.val ≡ 3 * d [MOD pisano q] →
      q ∣ (Nat.fib m.val / Nat.fib d).totient := by
  intro m hm hc
  have mdvd : d ∣ m.val := by
    have common := gcd_dvd_class hc
    rwa [hP, gcd_three_four_mul] at common
  obtain ⟨t, ht⟩ := mdvd
  have htlt : t < q := by
    apply Nat.lt_of_mul_lt_mul_left
    rw [← ht, mul_comm d q, hrank]
    exact m.isLt
  have htmod : t % 4 = 3 := by
    rw [hP, ht, mul_comm 4 d, mul_comm 3 d] at hc
    exact Nat.ModEq.mul_left_cancel' hd.ne' hc
  obtain ⟨l, hlp, hlc, hld⟩ := prime_factor_three_mod_four htmod
  have hlt := (Nat.le_of_dvd (show 0 < t by omega) hld).trans_lt htlt
  obtain ⟨p, hp, hpc, he⟩ := cover l hlt hlp hlc
  have hnot : ¬ p ∣ Nat.fib d := by
    intro h
    have dvdP : d ∣ pisano q := by rw [hP]; exact dvd_mul_left _ _
    exact hbad ((totient_witness_iff hq (by omega : 0 < pisano q)).mpr
      (Or.inr ⟨p, hp, hpc, h.trans (Nat.fib_dvd _ _ dvdP)⟩))
  have quotient : p ∣ Nat.fib m.val / Nat.fib d := by
    rw [ht, quotient_prime_test hp hd, if_neg hnot, he]
    exact hld
  have hqp : q ∣ p.totient := by
    rw [Nat.totient_prime hp]
    exact hpc.symm.dvd'
  exact hqp.trans (Nat.totient_dvd_of_dvd quotient)

lemma witness_of_prime_rank_gap {q d l : ℕ} (hq : q.Prime) (hd : 0 < d)
    (hP : pisano q = 4 * d) (hbad : ¬ q ∣ (Nat.fib (pisano q)).totient)
    (hlq : q < l) (hlp : l.Prime) (hlc : l % 4 = 3)
    (gap : ∀ p : ℕ, p.Prime → p ≡ 1 [MOD q] →
      rankOfApparition p / (rankOfApparition p).gcd d ≠ l) :
    0 < l ∧ d * l ≡ 3 * d [MOD pisano q] ∧ ¬ q ∣ l ∧
      ∀ p : ℕ, p.Prime → p ≡ 1 [MOD q] → ¬ rankOfApparition p / (rankOfApparition p).gcd d ∣ l := by
  refine ⟨hlp.pos, ?_, ?_, ?_⟩
  · rw [hP, mul_comm 4 d, mul_comm 3 d]
    exact (show l ≡ 3 [MOD 4] from hlc).mul_left' d
  · intro h
    exact hlq.ne ((Nat.prime_dvd_prime_iff_eq hq hlp).mp h)
  · intro p hp hc hdiv
    have atL := (normalized_rank_test hd).mpr hdiv
    exact gap p hp hc (exact_rank_of_fib_dvd hq hd hP hbad hlp hp hc atL)

-- A prime multiplier above q must escape the early rank cover when d divides q - 1.
def H1 : Prop :=
  ∀ q d : ℕ, q.Prime → 53 < q → q % 4 = 1 → Odd d →
    d = rankOfApparition q → pisano q = 4 * d → d ∣ q - 1 →
    ¬ q ∣ (Nat.fib (pisano q)).totient → ¬ pisano q ∣ 96 →
    48 < 3 * d → 4 * q < Nat.fib (3 * d) →
    (∀ l < q, l.Prime → l % 4 = 3 →
      ∃ p : ℕ, p.Prime ∧ p ≡ 1 [MOD q] ∧ rankOfApparition p / (rankOfApparition p).gcd d = l) →
    ∃ l > q, l.Prime ∧ l % 4 = 3 ∧
      ∀ p : ℕ, p.Prime → p ≡ 1 [MOD q] → rankOfApparition p / (rankOfApparition p).gcd d ≠ l

-- The other possibility for the rank is d dividing q + 1.
def H2 : Prop :=
  ∀ q d : ℕ, q.Prime → 53 < q → q % 4 = 1 → Odd d →
    d = rankOfApparition q → pisano q = 4 * d → d ∣ q + 1 →
    ¬ q ∣ (Nat.fib (pisano q)).totient → ¬ pisano q ∣ 96 →
    48 < 3 * d → 4 * q < Nat.fib (3 * d) →
    (∀ l < q, l.Prime → l % 4 = 3 →
      ∃ p : ℕ, p.Prime ∧ p ≡ 1 [MOD q] ∧ rankOfApparition p / (rankOfApparition p).gcd d = l) →
    ∃ l > q, l.Prime ∧ l % 4 = 3 ∧
      ∀ p : ℕ, p.Prime → p ≡ 1 [MOD q] → rankOfApparition p / (rankOfApparition p).gcd d ≠ l

theorem main : H1 → H2 → OMA.R_arxiv_2604_17847_R1_H1_R1.H2 := by
  intro left right q r hq hl hr hbad hout hlarge hlower test
  dsimp only
  intro hzero
  let d := rankOfApparition q
  obtain ⟨hP, hrank, odd⟩ := zero_branch_residue hq hl hr (by omega) test hzero
  have hd : 0 < d := by omega
  have hodd : Odd r := by rw [hrank]; exact (by decide : Odd 3).mul odd
  have lower : 4 * q < Nat.fib (3 * d) := by simpa only [hrank] using hlower hodd
  have qmod : q % 4 = 1 := by
    have four := four_dvd_of_odd_zero hq (by omega) odd (fib_at_rank q)
    omega
  have common : r.gcd (pisano q) = d := by
    rw [hrank, hP, gcd_three_four_mul]
  rw [common, hrank] at test
  have cover := third_residue_early_prime_coverage hq hl rfl hP hbad test hd
  obtain ⟨l, hlq, hlp, hlc, gap⟩ :
      ∃ l > q, l.Prime ∧ l % 4 = 3 ∧
        ∀ p : ℕ, p.Prime → p ≡ 1 [MOD q] → rankOfApparition p / (rankOfApparition p).gcd d ≠ l := by
    rcases rank_dvd_neighbor hq (by omega) (by omega) with h | h
    · exact left q d hq hl qmod odd rfl hP h hbad hout (by omega) lower cover
    · exact right q d hq hl qmod odd rfl hP h hbad hout (by omega) lower cover
  rw [common, hrank]
  exact ⟨l, witness_of_prime_rank_gap hq hd hP hbad hlq hlp hlc gap⟩

lemma prime_rank_gap_of_original (solution : OMA.R_arxiv_2604_17847_R1_H1_R1.H2)
    {q d : ℕ} (hq : q.Prime) (hl : 53 < q) (qmod : q % 4 = 1)
    (hrank : d = rankOfApparition q) (hP : pisano q = 4 * d)
    (hbad : ¬ q ∣ (Nat.fib (pisano q)).totient) (hout : ¬ pisano q ∣ 96)
    (hlarge : 48 < 3 * d) (hlower : 4 * q < Nat.fib (3 * d))
    (cover : ∀ l < q, l.Prime → l % 4 = 3 →
      ∃ p : ℕ, p.Prime ∧ p ≡ 1 [MOD q] ∧ rankOfApparition p / (rankOfApparition p).gcd d = l) :
    ∃ l > q, l.Prime ∧ l % 4 = 3 ∧
      ∀ p : ℕ, p.Prime → p ≡ 1 [MOD q] → rankOfApparition p / (rankOfApparition p).gcd d ≠ l := by
  have hd : 0 < d := by omega
  have common : (3 * d).gcd (pisano q) = d := by rw [hP, gcd_three_four_mul]
  have test := third_residue_early_test hq hrank hP hbad hd cover
  have hzero : q ∣ Nat.fib ((3 * d).gcd (pisano q)) := by rw [common, hrank]; exact fib_at_rank q
  obtain ⟨t, _, ht, _, avoid⟩ := solution q (3 * d) hq hl (by omega) hbad hout hlarge
    (fun _ => hlower) (by simpa only [common] using test) hzero
  rw [common, hP, mul_comm 4 d, mul_comm 3 d] at ht
  have htmod : t % 4 = 3 := Nat.ModEq.mul_left_cancel' hd.ne' ht
  obtain ⟨l, hlp, hlc, hdiv⟩ := prime_factor_three_mod_four htmod
  have gap (p : ℕ) (hp : p.Prime) (hc : p ≡ 1 [MOD q]) :
      rankOfApparition p / (rankOfApparition p).gcd d ≠ l := by
    intro he
    apply avoid p hp hc
    rw [common, he]
    exact hdiv
  have hlq : q < l := by
    by_contra! h
    obtain ⟨p, hp, hc, he⟩ := cover l (by omega) hlp hlc
    exact gap p hp hc he
  exact ⟨l, hlq, hlp, hlc, gap⟩

-- Both rank cases together are equivalent to the original step.
theorem iff_rank_cases : OMA.R_arxiv_2604_17847_R1_H1_R1.H2 ↔ H1 ∧ H2 := by
  constructor
  · intro solution
    constructor
    · intro q d hq hl qmod _ hrank hP _ hbad hout hlarge hlower cover
      exact prime_rank_gap_of_original solution hq hl qmod hrank hP hbad hout hlarge hlower cover
    · intro q d hq hl qmod _ hrank hP _ hbad hout hlarge hlower cover
      exact prime_rank_gap_of_original solution hq hl qmod hrank hP hbad hout hlarge hlower cover
  · exact fun h => main h.1 h.2

end OMA.R_arxiv_2604_17847_R1_H1_R1_H2_R1
