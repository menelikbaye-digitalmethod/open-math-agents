import OMAStatements.S_oeis_a366219

-- Problem: A366219 every s >= 1 is a coprime divisor shift: Dirichlet primes kill smaller shifts one at a time
-- Upstream: formal-conjectures :0 (declaration OMA.S_oeis_a366219.main)
-- Credit: @weizj99 (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.
import Mathlib

namespace A366219

open OMA.S_oeis_a366219

def Large (n s : ℕ) : Prop := ∀ r : ℕ, r.Prime → r ∣ n → s < r

def Good (n s : ℕ) : Prop :=
  ∀ d : ℕ, d ∣ n → ∀ r : ℕ, r.Prime → r ∣ n → ¬ r ∣ d + s

def Bad (n u : ℕ) : Prop :=
  ∃ d r : ℕ, d ∣ n ∧ r.Prime ∧ r ∣ n ∧ r ∣ d + u

lemma good_shift {n s : ℕ} (h : Good n s) : IsCoprimeDivisorShift n s := by
  intro d hd
  change Nat.Coprime (d + s) n
  by_contra hc
  obtain ⟨r, hr, ha, hb⟩ := Nat.Prime.not_coprime_iff_dvd.mp hc
  exact h d (Nat.mem_divisors.mp hd).1 r hr hb ha

lemma bad_shift {n u : ℕ} (hn : 0 < n) (h : Bad n u) : ¬ IsCoprimeDivisorShift n u := by
  obtain ⟨d, r, hd, hr, hrn, hra⟩ := h
  intro H
  have hc : Nat.Coprime (d+u) n := H d (Nat.mem_divisors.mpr ⟨hd, hn.ne'⟩)
  exact (Nat.Prime.not_coprime_iff_dvd.mpr ⟨r, hr, hra, hrn⟩) hc

lemma not_dvd_shift {p x s : ℕ} (hx : p ∣ x) (hs : 0 < s) (hsp : s < p) :
    ¬ p ∣ x + s := by
  intro h
  have hm : Nat.ModEq p (x+s) (0+0) := h.modEq_zero_nat
  exact Nat.not_dvd_of_pos_of_lt hs hsp
    (Nat.modEq_zero_iff_dvd.mp (hx.modEq_zero_nat.add_left_cancel hm))

lemma start {s : ℕ} (hs : 0 < s) :
    ∃ n : ℕ, 0 < n ∧ Large n s ∧ Good n s ∧ Bad n 0 := by
  obtain ⟨n, hn, hp⟩ := Nat.exists_infinite_primes (s+2)
  have eqn : ∀ r : ℕ, r.Prime → r ∣ n → r = n := by
    intro r hr h
    exact ((Nat.dvd_prime hp).mp h).resolve_left hr.ne_one
  refine ⟨n, hp.pos, ?_, ?_, n, n, dvd_rfl, hp, dvd_rfl, by simp⟩
  · intro r hr h
    rw [eqn r hr h]
    omega
  · intro d hd r hr h
    have her := eqn r hr h
    subst r
    rcases (Nat.dvd_prime hp).mp hd with hd1 | hdn <;> subst d
    · exact Nat.not_dvd_of_pos_of_lt (by omega) (by omega)
    · exact not_dvd_shift (dvd_refl n) hs (by omega)

lemma divisor_large {n s d : ℕ} (hn : 0 < n) (h : Large n s)
    (hd : d ∣ n) (hd1 : d ≠ 1) : s < d := by
  obtain ⟨r, hr, hrd⟩ := Nat.exists_prime_and_dvd hd1
  exact lt_of_lt_of_le (h r hr (hrd.trans hd))
    (Nat.le_of_dvd (Nat.pos_of_dvd_of_pos hd hn) hrd)

lemma mixed {n s t p q d : ℕ} (hn : 0 < n) (hl : Large n s)
    (hd : d ∣ n) (ht : 0 < t) (hts : t < s)
    (hp : t*n+n+s < p) (hq : p ∣ q+t) : ¬ p ∣ d*q+s := by
  intro hx
  have H : p ∣ d*q+d*t := by
    rw [← Nat.mul_add]
    exact dvd_mul_of_dvd_right hq d
  have he := Nat.ModEq.add_left_cancel' (d*q) (hx.modEq_zero_nat.trans H.zero_modEq_nat)
  have hn' := Nat.le_of_dvd hn hd
  have hb : d*t < p := by nlinarith [Nat.mul_le_mul_right t hn']
  have hs : s < p := by omega
  change s % p = (d*t) % p at he
  rw [Nat.mod_eq_of_lt hs, Nat.mod_eq_of_lt hb] at he
  by_cases h : d = 1
  · simp [h] at he
    omega
  · have hsd := divisor_large hn hl hd h
    nlinarith [Nat.mul_le_mul_left d (show 1 ≤ t by omega)]

lemma enlarged_good {n s t p q : ℕ} (hn : 0 < n) (hl : Large n s) (hg : Good n s)
    (ht : 0 < t) (hts : t < s) (pp : p.Prime) (pq : q.Prime)
    (hp : t*n+n+s < p) (hq : p*n+s < q)
    (hp1 : Nat.ModEq n p 1) (hq1 : Nat.ModEq n q 1) (hpqt : p ∣ q+t) :
    Good (n*p*q) s := by
  intro x hx r hr hrx
  obtain ⟨a, c, ha, hc, rfl⟩ := exists_dvd_and_dvd_of_dvd_mul hx
  obtain ⟨d, b, hd, hb, rfl⟩ := exists_dvd_and_dvd_of_dvd_mul ha
  have hbc := (Nat.dvd_prime pp).mp hb
  have hcc := (Nat.dvd_prime pq).mp hc
  have hdle := Nat.le_of_dvd hn hd
  have hs : 0 < s := by omega
  rcases hr.dvd_mul.mp hrx with hrnp | hrq
  · rcases hr.dvd_mul.mp hrnp with hrn | hrp
    · have mb : Nat.ModEq r b 1 := hbc.elim (fun h => h ▸ Nat.ModEq.rfl)
          (fun h => h ▸ hp1.of_dvd hrn)
      have mc : Nat.ModEq r c 1 := hcc.elim (fun h => h ▸ Nat.ModEq.rfl)
          (fun h => h ▸ hq1.of_dvd hrn)
      have he : Nat.ModEq r (d*b*c+s) (d+s) := by
        simpa using (((mb.mul_left d).mul mc).add_right s)
      intro H
      exact hg d hd r hr hrn (Nat.modEq_zero_iff_dvd.mp (he.symm.trans H.modEq_zero_nat))
    · have her := ((Nat.dvd_prime pp).mp hrp).resolve_left hr.ne_one
      subst r
      rcases hbc with hb1 | hbp <;> subst b
      · simp only [mul_one]
        rcases hcc with hc1 | hcq <;> subst c
        · simp only [mul_one]
          exact Nat.not_dvd_of_pos_of_lt (by omega) (by omega)
        · exact mixed hn hl hd ht hts hp hpqt
      · have hdiv : p ∣ d*p*c := dvd_mul_of_dvd_left (dvd_mul_left p d) c
        exact not_dvd_shift hdiv hs (by omega)
  · have her := ((Nat.dvd_prime pq).mp hrq).resolve_left hr.ne_one
    subst r
    rcases hcc with hc1 | hcq <;> subst c
    · simp only [mul_one]
      have hble := Nat.le_of_dvd pp.pos hb
      exact Nat.not_dvd_of_pos_of_lt (by omega) (by nlinarith [Nat.mul_le_mul hdle hble])
    · have hdiv : q ∣ d*b*q := dvd_mul_left q (d*b)
      exact not_dvd_shift hdiv hs (by omega)

lemma freshPrimes {N s t : ℕ} (hN : 0 < N) (ht : 0 < t) (hts : t < s) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ t * N + N + s < p ∧ p * N + s < q ∧
      Nat.ModEq N p 1 ∧ Nat.ModEq N q 1 ∧ p ∣ q + t := by
  obtain ⟨p, hbp, hp, hpN⟩ := Nat.forall_exists_prime_gt_and_modEq
    (t * N + N + s) hN.ne' (Nat.coprime_one_left N)
  have htp : t < p := by omega
  have hNp : N.Coprime p := (hp.coprime_iff_not_dvd.mpr
    (Nat.not_dvd_of_pos_of_lt hN (by omega))).symm
  obtain ⟨a, haN, hap⟩ := Nat.chineseRemainder hNp 1 (p - t)
  have haN' : a.Coprime N := by
    change a.gcd N = 1
    simpa using haN.gcd_eq
  have hsub : (p - t).Coprime p := (hp.coprime_iff_not_dvd.mpr
    (Nat.not_dvd_of_pos_of_lt (by omega) (by omega))).symm
  have hap' : a.Coprime p := hap.gcd_eq.trans hsub
  obtain ⟨q, hbq, hq, hqa⟩ := Nat.forall_exists_prime_gt_and_modEq
    (p * N + s) (Nat.mul_ne_zero hN.ne' hp.ne_zero) (haN'.mul_right hap')
  have hqN := (hqa.of_dvd (dvd_mul_right N p)).trans haN
  have hqp := (hqa.of_dvd (dvd_mul_left p N)).trans hap
  refine ⟨p, q, hp, hq, hbp, hbq, hpN, hqN, ?_⟩
  have hadd := hqp.add_right t
  rw [Nat.sub_add_cancel htp.le] at hadd
  exact (hadd.dvd_iff (dvd_refl p)).mpr (dvd_refl p)

lemma extend {n s t : ℕ} (hn : 0 < n) (hl : Large n s) (hg : Good n s)
    (ht : 0 < t) (hts : t < s) (old : ∀ u < t, Bad n u) :
    ∃ m : ℕ, 0 < m ∧ Large m s ∧ Good m s ∧ ∀ u ≤ t, Bad m u := by
  obtain ⟨p,q,pp,pq,hp,hq,hp1,hq1,hpqt⟩ := freshPrimes hn ht hts
  have hnm : n ∣ n*p*q := dvd_mul_of_dvd_left (dvd_mul_right n p) q
  have hpm : p ∣ n*p*q := dvd_mul_of_dvd_left (dvd_mul_left p n) q
  have hqm : q ∣ n*p*q := dvd_mul_left q (n*p)
  refine ⟨n*p*q, Nat.mul_pos (Nat.mul_pos hn pp.pos) pq.pos, ?_,
    enlarged_good hn hl hg ht hts pp pq hp hq hp1 hq1 hpqt, ?_⟩
  · intro r hr h
    rcases hr.dvd_mul.mp h with hnp | hrq
    · rcases hr.dvd_mul.mp hnp with hrn | hrp
      · exact hl r hr hrn
      · have he := ((Nat.dvd_prime pp).mp hrp).resolve_left hr.ne_one
        omega
    · have he := ((Nat.dvd_prime pq).mp hrq).resolve_left hr.ne_one
      omega
  · intro u hu
    rcases lt_or_eq_of_le hu with h | rfl
    · obtain ⟨d,r,hd,hr,hrn,hdu⟩ := old u h
      exact ⟨d,r,hd.trans hnm,hr,hrn.trans hnm,hdu⟩
    · exact ⟨q,p,hqm,pp,hpm,hpqt⟩

lemma build {s : ℕ} (hs : 0 < s) (k : ℕ) (hk : k < s) :
    ∃ n : ℕ, 0 < n ∧ Large n s ∧ Good n s ∧ ∀ u ≤ k, Bad n u := by
  induction k with
  | zero =>
    obtain ⟨n,hn,hl,hg,hb⟩ := start hs
    exact ⟨n,hn,hl,hg,fun u hu => (show u = 0 by omega) ▸ hb⟩
  | succ k ih =>
    obtain ⟨n,hn,hl,hg,hb⟩ := ih (by omega)
    exact extend hn hl hg (Nat.succ_pos _) hk (fun u hu => hb u (by omega))

lemma realize {s : ℕ} (hs : 0 < s) :
    ∃ n : ℕ, 1 ≤ n ∧ coprimeDivisorShift n = s := by
  obtain ⟨n,hn,_,hg,hb⟩ := build hs (s-1) (by omega)
  refine ⟨n, hn, ?_⟩
  let S : Set ℕ := {u | IsCoprimeDivisorShift n u}
  have hmem : s ∈ S := good_shift hg
  change sInf S = s
  apply le_antisymm (Nat.sInf_le hmem)
  by_contra! h
  exact bad_shift hn (hb (sInf S) (by omega)) (Nat.sInf_mem ⟨s,hmem⟩)

end A366219

theorem OMA.solution : type_of% @OMA.S_oeis_a366219.main := by
  intro s hs
  exact A366219.realize hs

