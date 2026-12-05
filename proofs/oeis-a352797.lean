import OMAStatements.S_oeis_a352797
import Mathlib.NumberTheory.ArithmeticFunction.Misc
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

namespace OMA.A352797

open OMA.S_oeis_a352797

private def tau (n : ℕ) : ℕ := n.divisors.card

private def beats (k t : ℕ) : Prop :=
  0 < t ∧ tau (k * 2 ^ Nat.log 2 t) < tau (k*t)

private theorem tau_mono {x y : ℕ} (hy : y ≠ 0) (hd : x ∣ y) : tau x ≤ tau y :=
  Finset.card_le_card (Nat.divisors_subset_of_dvd hy hd)

private theorem pow_baseline_mono {k x y : ℕ} (hk : 0 < k) (h : x ≤ y) :
    tau (k * 2 ^ x) ≤ tau (k * 2 ^ y) := by
  apply tau_mono (by positivity)
  exact mul_dvd_mul_left k (Nat.pow_dvd_pow 2 h)

private theorem not_pow_of_beats {k t : ℕ} (h : beats k t) : ¬ ∃ e : ℕ, t = 2^e := by
  rintro ⟨e, rfl⟩
  have hlt := h.2
  simp [Nat.log_pow (by decide : 1 < 2)] at hlt

private theorem first_beats {k t : ℕ} (h : FirstNonPower k t) : beats k t := by
  obtain ⟨hr, hn⟩ := h.1
  have hp : 2 ^ Nat.log 2 t < t :=
    lt_of_le_of_ne (Nat.pow_log_le_self 2 hr.1.ne') (fun e => hn ⟨_, e.symm⟩)
  exact ⟨hr.1, hr.2 _ (by positivity) hp⟩

private theorem first_le_beating {k t u : ℕ} (hk : 0 < k)
    (ht : FirstNonPower k t) (hu : beats k u) : t ≤ u := by
  classical
  have hex : ∃ s : ℕ, beats k s := ⟨u, hu⟩
  let s := Nat.find hex
  have hs : beats k s := Nat.find_spec hex
  have hs_record : DivisorRecord k s := by
    refine ⟨hs.1, fun j hj hjs => ?_⟩
    have hj_not : ¬ beats k j := Nat.find_min hex hjs
    have hle : tau (k*j) ≤ tau (k * 2 ^ Nat.log 2 j) :=
      le_of_not_gt fun hh => hj_not ⟨hj, hh⟩
    exact (hle.trans (pow_baseline_mono hk (Nat.log_mono_right hjs.le))).trans_lt hs.2
  exact (ht.2 ⟨hs_record, not_pow_of_beats hs⟩).trans (Nat.find_min' hex hu)

private theorem tau_pow_mul {p n : ℕ} (hp : p.Prime) (hn : ¬ p ∣ n) (e : ℕ) :
    tau (p ^ e * n) = (e + 1) * tau n := by
  change (p ^ e * n).divisors.card = (e + 1) * n.divisors.card
  rw [(hp.coprime_pow_of_not_dvd (m := e) hn).symm.card_divisors_mul]
  simp [Nat.divisors_prime_pow hp]

private theorem tau_mul_split {p k t : ℕ} (hp : p.Prime) (hk : k ≠ 0) (ht : t ≠ 0) :
    tau (k * t) =
      (k.factorization p + t.factorization p + 1) * tau (ordCompl[p] k * ordCompl[p] t) := by
  have e : k*t = p^(k.factorization p + t.factorization p) *
      (ordCompl[p] k * ordCompl[p] t) := by
    rw [pow_add]
    calc
      k*t = (ordProj[p] k * ordCompl[p] k) * (ordProj[p] t * ordCompl[p] t) := by
        rw [Nat.ordProj_mul_ordCompl_eq_self, Nat.ordProj_mul_ordCompl_eq_self]
      _ = _ := by ac_rfl
  have h : ¬ p ∣ ordCompl[p] k * ordCompl[p] t := by
    intro hd
    exact (hp.dvd_mul.mp hd).elim (Nat.not_dvd_ordCompl hp hk) (Nat.not_dvd_ordCompl hp ht)
  simpa only [Nat.ordProj_mul_ordCompl_eq_self] using
    (congrArg tau e).trans (tau_pow_mul hp h (k.factorization p + t.factorization p))

private theorem tau_pow2_split {k : ℕ} (hk : k ≠ 0) (e : ℕ) :
    tau (k * 2 ^ e) = (k.factorization 2 + e + 1) * tau (ordCompl[2] k) := by
  have h := tau_mul_split Nat.prime_two hk (pow_ne_zero e (by decide : (2:ℕ) ≠ 0))
  rw [Nat.ordCompl_self_pow Nat.prime_two, Nat.factorization_pow_self Nat.prime_two, mul_one] at h
  exact h

private theorem beats_lift_even {k t : ℕ} (hk : 0 < k)
    (h : beats (ordCompl[2] k) t) : beats k t := by
  let K := ordCompl[2] k
  let T := ordCompl[2] t
  have hK : 0 < K := Nat.ordCompl_pos 2 hk.ne'
  have hT : 0 < T := Nat.ordCompl_pos 2 h.1.ne'
  have hnk : ¬ 2 ∣ K := Nat.not_dvd_ordCompl Nat.prime_two hk.ne'
  have hval : K.factorization 2 = 0 := Nat.factorization_eq_zero_of_not_dvd hnk
  have hres : ordCompl[2] K = K :=
    (Nat.ordCompl_eq_self_iff_zero_or_not_dvd K Nat.prime_two).2 (Or.inr hnk)
  have hh := h.2
  change tau (K*2^Nat.log 2 t) < tau (K*t) at hh
  rw [tau_pow2_split hK.ne', tau_mul_split Nat.prime_two hK.ne' h.1.ne',
    hres, hval, zero_add, zero_add] at hh
  have hmono : tau K ≤ tau (K*T) := tau_mono (by positivity) (dvd_mul_right K T)
  refine ⟨h.1, ?_⟩
  rw [tau_pow2_split hk.ne', tau_mul_split Nat.prime_two hk.ne' h.1.ne']
  change (k.factorization 2 + Nat.log 2 t + 1)*tau K <
    (k.factorization 2 + t.factorization 2 + 1)*tau (K*T)
  have hh' := Nat.mul_le_mul_left (k.factorization 2) hmono
  nlinarith only [hh, hh']

private def rest (p q n : ℕ) : ℕ := ordCompl[q] (ordCompl[p] n)

private theorem rest_pos (p q : ℕ) {n : ℕ} (hn : 0 < n) : 0 < rest p q n :=
  Nat.ordCompl_pos q (Nat.ordCompl_pos p hn.ne').ne'

private theorem rest_p (p q : ℕ) {n : ℕ} (hp : p.Prime) (hn : 0 < n) : ¬p ∣ rest p q n :=
  fun h => Nat.not_dvd_ordCompl hp hn.ne' (h.trans (Nat.ordCompl_dvd _ _))

private theorem rest_q (p q : ℕ) {n : ℕ} (hq : q.Prime) (hn : 0 < n) : ¬q ∣ rest p q n :=
  Nat.not_dvd_ordCompl hq (Nat.ordCompl_pos p hn.ne').ne'

private def block (p q x y R : ℕ) : ℕ := p^x*q^y*R

private theorem split_rest {p q n : ℕ} (hpq : p ≠ q) :
    block p q (n.factorization p) (n.factorization q) (rest p q n) = n := by
  have hval : (ordCompl[p] n).factorization q = n.factorization q := by
    rw [Nat.factorization_ordCompl, Finsupp.erase_ne hpq.symm]
  change ordProj[p] n * ordProj[q] n * ordCompl[q] (ordCompl[p] n) = n
  rw [mul_assoc, ← hval, Nat.ordProj_mul_ordCompl_eq_self, Nat.ordProj_mul_ordCompl_eq_self]

private theorem block_pos {p q x y R : ℕ} (hp : 0 < p) (hq : 0 < q) (hR : 0 < R) :
    0 < block p q x y R := by unfold block; positivity

private theorem block_mul (p q x y a b R S : ℕ) :
    block p q x y R * block p q a b S = block p q (x+a) (y+b) (R*S) := by
  simp only [block, pow_add]
  ac_rfl

private theorem block_mul_rest (p q x y R S : ℕ) :
    block p q x y R * S = block p q x y (R*S) := by simp [block, mul_assoc]

private theorem tau_block {p q R : ℕ} (hp : p.Prime) (hq : q.Prime) (hne : p ≠ q)
    (hpr : ¬ p ∣ R) (hqr : ¬ q ∣ R) (x y : ℕ) :
    tau (block p q x y R) = (x+1)*(y+1)*tau R := by
  have hpq : ¬ p ∣ q :=
    fun hd => hne (((Nat.dvd_prime hq).mp hd).resolve_left hp.ne_one)
  have h : ¬ p ∣ q^y * R := fun hd =>
    (hp.dvd_mul.mp hd).elim (fun hdq => hpq (hp.dvd_of_dvd_pow hdq)) hpr
  rw [block, mul_assoc, tau_pow_mul hp h, tau_pow_mul hq hqr, mul_assoc]

private theorem block_swap_lt {p q x y R : ℕ} (hp : 0 < p) (hpq : p < q)
    (hxy : x < y) (hR : 0 < R) : block p q y x R < block p q x y R := by
  obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hxy.le
  have hdpos : d ≠ 0 := by omega
  have hpow : p^d < q^d := Nat.pow_lt_pow_left hpq hdpos
  have hq : 0 < q := hp.trans hpq
  rw [hd, block, block, pow_add, pow_add]
  calc
    p^x * p^d * q^x * R = (p^x*q^x*R)*p^d := by ac_rfl
    _ < (p^x*q^x*R)*q^d := Nat.mul_lt_mul_of_pos_left hpow (by positivity)
    _ = p^x * (q^x*q^d) * R := by ac_rfl

private theorem block_rearrangement {x y a b : ℕ} (hxy : x ≤ y) (hba : b ≤ a) :
    (y+a+1)*(x+b+1) ≤ (x+a+1)*(y+b+1) := by
  obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hxy
  obtain ⟨e, he⟩ := Nat.exists_eq_add_of_le hba
  rw [hd, he]
  nlinarith only [Nat.zero_le (d*e)]

private theorem beats_swap {p q k t : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hp2 : 2 < p) (hpq : p < q) (hk : 0 < k)
    (hxy : k.factorization p < k.factorization q) :
    beats (block p q (k.factorization q) (k.factorization p) (rest p q k)) t →
      ∃ s ≤ t, beats k s := by
  let x := k.factorization p
  let y := k.factorization q
  let a := t.factorization p
  let b := t.factorization q
  let K := rest p q k
  let T := rest p q t
  let k' := block p q y x K
  have hne : p ≠ q := hpq.ne
  have hq2 : 2 < q := hp2.trans hpq
  have hsplit : block p q x y K = k := split_rest hne
  intro ht
  have hsplit' : block p q a b T = t := split_rest hne
  have hpk : ¬ p ∣ K := rest_p p q hp hk
  have hqk : ¬ q ∣ K := rest_q p q hq hk
  have hpt : ¬ p ∣ T := rest_p p q hp ht.1
  have hqt : ¬ q ∣ T := rest_q p q hq ht.1
  have hpkt : ¬ p ∣ K*T := fun h => (hp.dvd_mul.mp h).elim hpk hpt
  have hqkt : ¬ q ∣ K*T := fun h => (hq.dvd_mul.mp h).elim hqk hqt
  have baseline (l : ℕ) : tau (k'*2^l) = tau (k*2^l) := by
    have hpp : ¬ p ∣ K*2^l := by
      intro hd
      exact (hp.dvd_mul.mp hd).elim hpk
        (fun h => hp2.not_ge (Nat.le_of_dvd (by decide : 0 < (2:ℕ)) (hp.dvd_of_dvd_pow h)))
    have hqq : ¬ q ∣ K*2^l := by
      intro hd
      exact (hq.dvd_mul.mp hd).elim hqk
        (fun h => hq2.not_ge (Nat.le_of_dvd (by decide : 0 < (2:ℕ)) (hq.dvd_of_dvd_pow h)))
    conv_lhs => rw [show k' = block p q y x K by rfl, block_mul_rest, tau_block hp hq hne hpp hqq]
    conv_rhs => rw [← hsplit, block_mul_rest, tau_block hp hq hne hpp hqq]
    rw [mul_comm (y+1) (x+1)]
  have hlt := ht.2
  change tau (k'*2^Nat.log 2 t) < tau (k'*t) at hlt
  rw [baseline] at hlt
  have hcount : tau (k'*t) = (y+a+1)*(x+b+1)*tau (K*T) := by
    rw [show k' = block p q y x K by rfl, ← hsplit', block_mul,
      tau_block hp hq hne hpkt hqkt]
  by_cases hab : b ≤ a
  · refine ⟨t, le_rfl, ht.1, hlt.trans_le ?_⟩
    rw [hcount, ← hsplit, ← hsplit', block_mul, tau_block hp hq hne hpkt hqkt]
    exact Nat.mul_le_mul_right _ (block_rearrangement hxy.le hab)
  · let s := block p q b a T
    have hs : 0 < s := block_pos hp.pos hq.pos (rest_pos p q ht.1)
    have hst : s < t := by
      rw [← hsplit']
      exact block_swap_lt hp.pos hpq (lt_of_not_ge hab) (rest_pos p q ht.1)
    have heq : tau (k*s) = tau (k'*t) := by
      rw [hcount, ← hsplit, show s = block p q b a T by rfl, block_mul,
        tau_block hp hq hne hpkt hqkt]
      ring
    exact ⟨s, hst.le, hs,
      (pow_baseline_mono hk (Nat.log_mono_right hst.le)).trans_lt (hlt.trans_eq heq.symm)⟩

theorem solution : type_of% @OMA.S_oeis_a352797.main := by
  intro k
  rintro ⟨hk, t, ht, hrec⟩
  constructor
  · by_contra hn
    have hd : 2 ∣ k := Classical.byContradiction fun hd =>
      hn (Nat.coprime_two_left.mp (Nat.prime_two.coprime_iff_not_dvd.mpr hd))
    have hk' := Nat.ordCompl_pos 2 hk.ne'
    have hv := (Nat.prime_two.dvd_iff_one_le_factorization hk.ne').mp hd
    have hpow : 1 < ordProj[2] k := by
      exact one_lt_pow₀ (by decide) (by omega)
    have hlt : ordCompl[2] k < k := by
      calc
        ordCompl[2] k = 1 * ordCompl[2] k := by simp
        _ < ordProj[2] k * ordCompl[2] k := Nat.mul_lt_mul_of_pos_right hpow hk'
        _ = k := Nat.ordProj_mul_ordCompl_eq_self k 2
    obtain ⟨s, hst, hs⟩ := hrec _ hk' hlt
    exact (not_le_of_gt hst) (first_le_beating hk ht (beats_lift_even hk (first_beats hs)))
  · intro p q hp hq hp2 hpq
    by_contra hn
    have hxy : k.factorization p < k.factorization q := lt_of_not_ge hn
    let k' := block p q (k.factorization q) (k.factorization p) (rest p q k)
    have hk' : 0 < k' := block_pos hp.pos hq.pos (rest_pos p q hk)
    have hlt : k' < k := by
      have hs := block_swap_lt hp.pos hpq hxy (rest_pos p q hk)
      rwa [split_rest hpq.ne] at hs
    obtain ⟨r, hrt, hr⟩ := hrec k' hk' hlt
    obtain ⟨s, hsr, hs⟩ := beats_swap hp hq hp2 hpq hk hxy (first_beats hr)
    exact (not_le_of_gt (hsr.trans_lt hrt)) (first_le_beating hk ht hs)

end OMA.A352797

theorem OMA.solution : type_of% @OMA.S_oeis_a352797.main := OMA.A352797.solution

