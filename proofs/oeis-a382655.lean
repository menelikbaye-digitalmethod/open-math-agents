import OMAStatements.S_oeis_a382655
import Mathlib
-- Credit: @jsnider3

/-!
Proof that A382655 is a permutation of the numbers greater than 1 that are not prime powers.

Write b k for the term with index k + 1 and call t ^ e an exact component of n when t is a
prime and e is the exponent of t in n. Rel m k holds exactly when m and k share a prime, every
shared prime has the same exponent in both, and each has a prime not dividing the other. So
every term has two distinct prime factors. The candidate sets are always nonempty, the terms
are distinct, and a value related to infinitely many terms must appear.

Claim 1: some exact component recurs in infinitely many terms. Otherwise every component of
late terms is large. Take a late index m with b (m + 1) larger than b m and q the least prime not
dividing b m. Some component x of b m has x q below b m (Bertrand when q is at least 7), so x q
is an earlier term b i. Then r u, with u the smaller component of b i and r a prime up to 5 not
dividing b i, is related to b i and unused, but every term related to b i exceeds 5 u.

Claim 2: some exact component p ^ e recurs together with a prime r not dividing the term.
Otherwise late terms with component p ^ e are divisible by 2, 3 and 5. If those terms were
eventually all terms, q p ^ e would be a smaller unused candidate, an infinite descent. So
infinitely many such terms follow a term not divisible by p, which then has a bounded
component t ^ d; pigeonhole gives infinitely many terms with component t ^ d avoiding p.

Claim 3: then every p ^ e r ^ f appears, hence every n with component p ^ e and r not
dividing n. Chaining through p ^ e u v ^ c and u q ^ g s ^ h with large primes u, v, w, s
shows that every number with two distinct prime factors appears.
-/

namespace OMAproof

open OMA.S_oeis_a382655 Finset

-- The relation

/-- Two distinct primes divide `n`. -/
def TwoP (n : ℕ) : Prop :=
  0 < n ∧ ∃ p q, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p ∣ n ∧ q ∣ n

lemma rel_pos {m k : ℕ} (h : Rel m k) : 0 < m ∧ 0 < k := by
  obtain ⟨_, h2, h3, _, _⟩ := h
  constructor
  · rcases Nat.eq_zero_or_pos m with hm | hm
    · simp [hm] at h2
    · exact hm
  · rcases Nat.eq_zero_or_pos k with hk | hk
    · simp [hk] at h3
    · exact hk

lemma rel_mk {c x y : ℕ} (hc : 1 < c) (hx : 1 < x) (hy : 1 < y) (hxy : Nat.Coprime x y)
    (hxc : Nat.Coprime x c) (hyc : Nat.Coprime y c) : Rel (c * x) (c * y) := by
  have hg : Nat.gcd (c * x) (c * y) = c := by
    rw [Nat.gcd_mul_left, Nat.Coprime.gcd_eq_one hxy, mul_one]
  have hc0 : 0 < c := by omega
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> rw [hg]
  · exact hc
  · rw [Nat.mul_div_cancel_left _ hc0]; exact hx
  · rw [Nat.mul_div_cancel_left _ hc0]; exact hy
  · rw [Nat.mul_div_cancel_left _ hc0]
    exact Nat.Coprime.mul_right hxc hxy
  · rw [Nat.mul_div_cancel_left _ hc0]
    exact Nat.Coprime.mul_right hyc hxy.symm

lemma rel_eq {m k t : ℕ} (h : Rel m k) (ht : t.Prime) (hm : t ∣ m) (hk : t ∣ k) :
    m.factorization t = k.factorization t := by
  obtain ⟨hm0, hk0⟩ := rel_pos h
  obtain ⟨_, _, _, h4, h5⟩ := h
  have hg0 : Nat.gcd m k ≠ 0 := by
    intro h0; rw [Nat.gcd_eq_zero_iff] at h0; omega
  have hgm : Nat.gcd m k ∣ m := Nat.gcd_dvd_left m k
  have hgk : Nat.gcd m k ∣ k := Nat.gcd_dvd_right m k
  have hfm := (Nat.factorization_le_iff_dvd hg0 (by omega)).2 hgm t
  have hfk := (Nat.factorization_le_iff_dvd hg0 (by omega)).2 hgk t
  have hdm : (m / Nat.gcd m k).factorization t =
      m.factorization t - (Nat.gcd m k).factorization t := by
    rw [Nat.factorization_div hgm]; rfl
  have hdk : (k / Nat.gcd m k).factorization t =
      k.factorization t - (Nat.gcd m k).factorization t := by
    rw [Nat.factorization_div hgk]; rfl
  by_contra hne
  rcases Nat.lt_or_gt_of_ne hne with hlt | hlt
  · have htd : t ∣ k / Nat.gcd m k := Nat.dvd_of_factorization_pos (by omega)
    have := Nat.dvd_gcd htd hm
    rw [h5] at this
    exact ht.one_lt.ne' (Nat.dvd_one.1 this)
  · have htd : t ∣ m / Nat.gcd m k := Nat.dvd_of_factorization_pos (by omega)
    have := Nat.dvd_gcd htd hk
    rw [h4] at this
    exact ht.one_lt.ne' (Nat.dvd_one.1 this)

lemma rel_shared {m k : ℕ} (h : Rel m k) : ∃ t, t.Prime ∧ t ∣ m ∧ t ∣ k := by
  obtain ⟨t, ht, htd⟩ := Nat.exists_prime_and_dvd (show Nat.gcd m k ≠ 1 by have := h.1; omega)
  exact ⟨t, ht, htd.trans (Nat.gcd_dvd_left m k), htd.trans (Nat.gcd_dvd_right m k)⟩

lemma rel_new_left {m k : ℕ} (h : Rel m k) : ∃ t, t.Prime ∧ t ∣ m ∧ ¬ t ∣ k := by
  obtain ⟨t, ht, htd⟩ :=
    Nat.exists_prime_and_dvd (show m / Nat.gcd m k ≠ 1 by have := h.2.1; omega)
  refine ⟨t, ht, htd.trans (Nat.div_dvd_of_dvd (Nat.gcd_dvd_left m k)), fun hk => ?_⟩
  have := Nat.dvd_gcd htd hk
  rw [h.2.2.2.1] at this
  exact ht.one_lt.ne' (Nat.dvd_one.1 this)

lemma rel_new_right {m k : ℕ} (h : Rel m k) : ∃ t, t.Prime ∧ t ∣ k ∧ ¬ t ∣ m := by
  obtain ⟨t, ht, htd⟩ :=
    Nat.exists_prime_and_dvd (show k / Nat.gcd m k ≠ 1 by have := h.2.2.1; omega)
  refine ⟨t, ht, htd.trans (Nat.div_dvd_of_dvd (Nat.gcd_dvd_right m k)), fun hm => ?_⟩
  have := Nat.dvd_gcd htd hm
  rw [h.2.2.2.2] at this
  exact ht.one_lt.ne' (Nat.dvd_one.1 this)

lemma twoP_right {m k : ℕ} (h : Rel m k) : TwoP k := by
  obtain ⟨t, ht, htm, htk⟩ := rel_shared h
  obtain ⟨s, hs, hsk, hsm⟩ := rel_new_right h
  refine ⟨(rel_pos h).2, t, s, ht, hs, ?_, htk, hsk⟩
  rintro rfl; exact hsm htm

lemma twoP_left {m k : ℕ} (h : Rel m k) : TwoP m := by
  obtain ⟨t, ht, htm, htk⟩ := rel_shared h
  obtain ⟨s, hs, hsm, hsk⟩ := rel_new_left h
  refine ⟨(rel_pos h).1, t, s, ht, hs, ?_, htm, hsm⟩
  rintro rfl; exact hsk htk

lemma twoP_iff (m : ℕ) : TwoP m ↔ 1 < m ∧ ¬ IsPrimePow m := by
  constructor
  · rintro ⟨hm, p, q, hp, hq, hpq, hpm, hqm⟩
    refine ⟨?_, ?_⟩
    · by_contra h1
      have h1' : m = 1 := by omega
      rw [h1'] at hpm
      exact hp.one_lt.ne' (Nat.dvd_one.1 hpm)
    · intro hpp
      obtain ⟨r, e, hr, he, hre⟩ := (isPrimePow_nat_iff _).1 hpp
      rw [← hre] at hpm hqm
      have h1 := (Nat.prime_dvd_prime_iff_eq hp hr).1 (hp.dvd_of_dvd_pow hpm)
      have h2 := (Nat.prime_dvd_prime_iff_eq hq hr).1 (hq.dvd_of_dvd_pow hqm)
      exact hpq (h1.trans h2.symm)
  · rintro ⟨hm, hpp⟩
    refine ⟨by omega, ?_⟩
    have hp : m.minFac.Prime := Nat.minFac_prime (by omega)
    have hpm : m.minFac ∣ m := Nat.minFac_dvd m
    have hc : m / m.minFac ^ m.factorization m.minFac ≠ 1 := by
      intro h1
      apply hpp
      have := Nat.ordProj_mul_ordCompl_eq_self m m.minFac
      rw [h1, mul_one] at this
      rw [← this]
      exact (isPrimePow_nat_iff _).2
        ⟨m.minFac, _, hp, hp.factorization_pos_of_dvd (by omega) hpm, rfl⟩
    obtain ⟨q, hq, hqd⟩ := Nat.exists_prime_and_dvd hc
    refine ⟨m.minFac, q, hp, hq, ?_, hpm, hqd.trans (Nat.ordCompl_dvd m _)⟩
    intro hpq
    rw [← hpq] at hqd
    exact Nat.not_dvd_ordCompl hp (by omega) hqd

lemma dvd_compl {n p s : ℕ} (hp : p.Prime) (hs : s.Prime) (hsp : s ≠ p) (hsn : s ∣ n) :
    s ∣ n / p ^ n.factorization p := by
  have h := hsn
  rw [← Nat.ordProj_mul_ordCompl_eq_self n p] at h
  rcases (Nat.Prime.dvd_mul hs).1 h with h1 | h1
  · exact absurd ((Nat.prime_dvd_prime_iff_eq hs hp).1 (hs.dvd_of_dvd_pow h1)) hsp
  · exact h1

lemma one_lt_pp {n p : ℕ} (hp : p.Prime) (hn : 0 < n) (hpn : p ∣ n) :
    1 < p ^ n.factorization p :=
  Nat.one_lt_pow (hp.factorization_pos_of_dvd hn.ne' hpn).ne' hp.one_lt

lemma le_pp {n p : ℕ} (hp : p.Prime) (hn : 0 < n) (hpn : p ∣ n) :
    p ≤ p ^ n.factorization p :=
  Nat.le_self_pow (hp.factorization_pos_of_dvd hn.ne' hpn).ne' p

lemma one_lt_compl {n p s : ℕ} (hp : p.Prime) (hn : 0 < n) (hs : s.Prime) (hsp : s ≠ p)
    (hsn : s ∣ n) : 1 < n / p ^ n.factorization p := by
  have hd := dvd_compl hp hs hsp hsn
  have h0 : n / p ^ n.factorization p ≠ 0 := by
    intro h0
    have := Nat.ordProj_mul_ordCompl_eq_self n p
    rw [h0, mul_zero] at this
    omega
  have h1 : n / p ^ n.factorization p ≠ 1 := by
    intro h1; rw [h1] at hd; exact hs.one_lt.ne' (Nat.dvd_one.1 hd)
  generalize n / p ^ n.factorization p = c at h0 h1 ⊢
  omega

/-- If `p ∣ n`, `n` has two prime factors and `y > 1` is coprime to `n`, then `n` is related
to `p^e * y`, where `p^e` is the exact power of `p` dividing `n`. -/
lemma rel_comp {n p y : ℕ} (hp : p.Prime) (hn : TwoP n) (hpn : p ∣ n) (hy : 1 < y)
    (hyn : Nat.Coprime y n) : Rel n (p ^ n.factorization p * y) := by
  obtain ⟨hn0, q, r, hq, hr, hqr, hqn, hrn⟩ := hn
  have hx : 1 < n / p ^ n.factorization p := by
    by_cases hqp : q = p
    · exact one_lt_compl hp hn0 hr (fun h => hqr (hqp.trans h.symm)) hrn
    · exact one_lt_compl hp hn0 hq hqp hqn
  have hcop : Nat.Coprime (n / p ^ n.factorization p) (p ^ n.factorization p) :=
    Nat.Coprime.pow_right _ (Nat.coprime_ordCompl hp hn0.ne').symm
  have h := rel_mk (one_lt_pp hp hn0 hpn) hx hy
    (Nat.Coprime.coprime_dvd_left (Nat.div_dvd_of_dvd (Nat.ordProj_dvd n p)) hyn.symm) hcop
    (Nat.Coprime.coprime_dvd_right (Nat.ordProj_dvd n p) hyn)
  rwa [Nat.ordProj_mul_ordCompl_eq_self] at h

lemma two_comp_le {n p q : ℕ} (hn : 0 < n) (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q) :
    p ^ n.factorization p * q ^ n.factorization q ≤ n :=
  Nat.le_of_dvd hn (Nat.Coprime.mul_dvd_of_dvd_of_dvd (Nat.coprime_pow_primes _ _ hp hq hpq)
    (Nat.ordProj_dvd n p) (Nat.ordProj_dvd n q))

lemma three_comp_le {n p q r : ℕ} (hn : 0 < n) (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r) :
    p ^ n.factorization p * q ^ n.factorization q * r ^ n.factorization r ≤ n :=
  Nat.le_of_dvd hn (Nat.Coprime.mul_dvd_of_dvd_of_dvd
    (Nat.Coprime.mul (Nat.coprime_pow_primes _ _ hp hr hpr) (Nat.coprime_pow_primes _ _ hq hr hqr))
    (Nat.Coprime.mul_dvd_of_dvd_of_dvd (Nat.coprime_pow_primes _ _ hp hq hpq)
      (Nat.ordProj_dvd n p) (Nat.ordProj_dvd n q)) (Nat.ordProj_dvd n r))

-- The sequence, indexed from 0

/-- `b k = a (k + 1)`. -/
noncomputable def b (k : ℕ) : ℕ := (terms k).getD k 0

lemma terms_length (k : ℕ) : (terms k).length = k + 1 := by
  induction k with
  | zero => rfl
  | succ k ih => simp [terms, ih]

lemma b_succ_raw (k : ℕ) : b (k + 1) =
    sInf {v : ℕ | 0 < v ∧ v ∉ terms k ∧ Rel ((terms k).getLast?.getD 0) v} := by
  unfold b
  rw [terms, List.getD_append_right _ _ _ _ (by rw [terms_length])]
  simp [terms_length]

lemma terms_succ (k : ℕ) : terms (k + 1) = terms k ++ [b (k + 1)] := by
  rw [b_succ_raw]; rfl

lemma b_zero : b 0 = 6 := rfl

lemma terms_eq (k : ℕ) : terms k = (List.range (k + 1)).map b := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [terms_succ, ih]
    conv_rhs => rw [List.range_succ, List.map_append]
    rfl

lemma mem_terms (k v : ℕ) : v ∈ terms k ↔ ∃ j ≤ k, b j = v := by
  rw [terms_eq]
  simp only [List.mem_map, List.mem_range]
  constructor
  · rintro ⟨j, hj, h⟩; exact ⟨j, by omega, h⟩
  · rintro ⟨j, hj, h⟩; exact ⟨j, by omega, h⟩

lemma last_terms (k : ℕ) : (terms k).getLast?.getD 0 = b k := by
  cases k with
  | zero => rfl
  | succ k => rw [terms_succ]; simp

lemma b_succ (k : ℕ) : b (k + 1) = sInf {v : ℕ | 0 < v ∧ v ∉ terms k ∧ Rel (b k) v} := by
  rw [b_succ_raw, last_terms]

lemma a_succ (k : ℕ) : a (k + 1) = b k := by
  simp [a, b]

lemma le_sumB {j N : ℕ} (h : j < N) : b j ≤ ∑ i ∈ range N, b i :=
  Finset.single_le_sum (f := b) (fun _ _ => Nat.zero_le _) (Finset.mem_range.2 h)

lemma exists_cand (k : ℕ) (h : TwoP (b k)) : ∃ v, 0 < v ∧ v ∉ terms k ∧ Rel (b k) v := by
  have hk0 := h.1
  obtain ⟨p, _, hp, _, _, hpk, _⟩ := h.2
  obtain ⟨q, hq1, hq⟩ := Nat.exists_infinite_primes (∑ i ∈ range (k + 1), b i + 1)
  have hbk := le_sumB (show k < k + 1 by omega)
  have hqk : ¬ q ∣ b k := fun hd => by have := Nat.le_of_dvd hk0 hd; omega
  have hpp := one_lt_pp hp hk0 hpk
  refine ⟨p ^ (b k).factorization p * q, Nat.mul_pos (pow_pos hp.pos _) hq.pos, ?_,
    rel_comp hp h hpk hq.one_lt ((Nat.Prime.coprime_iff_not_dvd hq).2 hqk)⟩
  rw [mem_terms]
  rintro ⟨j, hj, hjv⟩
  have h1 := le_sumB (show j < k + 1 by omega)
  have h2 : q ≤ p ^ (b k).factorization p * q := Nat.le_mul_of_pos_left q (by omega)
  omega

lemma step (k : ℕ) (h : TwoP (b k)) :
    0 < b (k + 1) ∧ b (k + 1) ∉ terms k ∧ Rel (b k) (b (k + 1)) := by
  rw [b_succ]
  exact Nat.sInf_mem (exists_cand k h)

lemma twoP_b (k : ℕ) : TwoP (b k) := by
  induction k with
  | zero =>
    rw [b_zero]
    exact ⟨by norm_num, 2, 3, Nat.prime_two, Nat.prime_three, by norm_num, by norm_num, by norm_num⟩
  | succ k ih => exact twoP_right (step k ih).2.2

lemma b_pos (k : ℕ) : 0 < b k := (twoP_b k).1

lemma b_rel (k : ℕ) : Rel (b k) (b (k + 1)) := (step k (twoP_b k)).2.2

lemma b_fresh (k : ℕ) : ∀ j ≤ k, b j ≠ b (k + 1) := by
  intro j hj h
  exact (step k (twoP_b k)).2.1 ((mem_terms k _).2 ⟨j, hj, h⟩)

lemma b_inj : Function.Injective b := by
  intro i j h
  by_contra hne
  rcases Nat.lt_or_gt_of_ne hne with hlt | hlt
  · obtain ⟨k, rfl⟩ : ∃ k, j = k + 1 := ⟨j - 1, by omega⟩
    exact b_fresh k i (by omega) h
  · obtain ⟨k, rfl⟩ : ∃ k, i = k + 1 := ⟨i - 1, by omega⟩
    exact b_fresh k j (by omega) h.symm

lemma b_le (k v : ℕ) (hv : 0 < v) (hr : Rel (b k) v) (hn : ∀ j ≤ k, b j ≠ v) :
    b (k + 1) ≤ v := by
  rw [b_succ]
  refine Nat.sInf_le ⟨hv, ?_, hr⟩
  rw [mem_terms]
  rintro ⟨j, hj, h⟩
  exact hn j hj h

/-- Minimality: a related value below the next term has already been used. -/
lemma b_min (k v : ℕ) (hv : 0 < v) (hr : Rel (b k) v) (hlt : v < b (k + 1)) :
    ∃ j ≤ k, b j = v := by
  by_contra hc
  push_neg at hc
  have := b_le k v hv hr hc
  omega

/-- Forcing: a value related to infinitely many terms appears. -/
lemma appears (v : ℕ) (hv : 0 < v) (h : {k | Rel (b k) v}.Infinite) : ∃ j, b j = v := by
  by_contra hc
  push_neg at hc
  apply h
  have hsub : {k | Rel (b k) v} ⊆ (fun k => b (k + 1)) ⁻¹' Set.Iic v := fun k hk =>
    b_le k v hv hk (fun j _ => hc j)
  refine Set.Finite.subset (Set.Finite.preimage ?_ (Set.finite_Iic v)) hsub
  intro x _ y _ hxy
  have := b_inj hxy
  omega

lemma inf_of_vals (S : ℕ → Prop) (v : ℕ → ℕ) (hv : Function.Injective v)
    (happ : ∀ e, ∃ i, b i = v e) (hS : ∀ e, S (v e)) : {k | S (b k)}.Infinite := by
  choose f hf using happ
  have hfi : Function.Injective f := fun x y h => hv (by rw [← hf x, ← hf y, h])
  exact Set.infinite_of_injective_forall_mem hfi (fun e => by
    show S (b (f e)); rw [hf e]; exact hS e)

/-- `b` cannot decrease forever. -/
lemma exists_up (N : ℕ) : ∃ m, N ≤ m ∧ b m < b (m + 1) := by
  by_contra hc
  push_neg at hc
  have hdec : ∀ t, b (N + t) + t ≤ b N := by
    intro t
    induction t with
    | zero => simp
    | succ t ih =>
      have h1 := hc (N + t) (by omega)
      have h2 : b (N + t + 1) ≠ b (N + t) := fun h => by have := b_inj h; omega
      have h3 : N + (t + 1) = N + t + 1 := by omega
      rw [h3]; omega
  have := hdec (b N + 1)
  omega

end OMAproof
namespace OMAproof

open OMA.S_oeis_a382655 Finset

-- Exact prime-power components

lemma fact_ppq {p q e : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q) :
    (p ^ e * q).factorization p = e ∧ (p ^ e * q).factorization q = 1 := by
  rw [Nat.factorization_mul (pow_ne_zero _ hp.ne_zero) hq.ne_zero]
  simp [Nat.Prime.factorization_pow hp, Nat.Prime.factorization hq, hpq, Ne.symm hpq]

lemma prime_of_dvd_ppq {p q e s : ℕ} (hp : p.Prime) (hq : q.Prime) (hs : s.Prime)
    (hd : s ∣ p ^ e * q) : s = p ∨ s = q := by
  rcases (Nat.Prime.dvd_mul hs).1 hd with h | h
  · exact Or.inl ((Nat.prime_dvd_prime_iff_eq hs hp).1 (hs.dvd_of_dvd_pow h))
  · exact Or.inr ((Nat.prime_dvd_prime_iff_eq hs hq).1 h)

/-- Every prime-power component of `n` exceeds `B`. -/
def Big (B n : ℕ) : Prop := ∀ t, t.Prime → t ∣ n → B < t ^ n.factorization t

/-- The indices where `p^e` is the exact power of `p` in the term. -/
def CS (p e : ℕ) : Set ℕ := {n | p ∣ b n ∧ (b n).factorization p = e}

lemma big_eventually (H : ∀ p e, p.Prime → (CS p e).Finite) (B : ℕ) :
    ∃ N, ∀ n, N ≤ n → Big B (b n) := by
  have hfin : (⋃ p ∈ range (B + 1), ⋃ e ∈ range (B + 1),
      {n | p.Prime ∧ n ∈ CS p e}).Finite := by
    refine Set.Finite.biUnion (range (B + 1)).finite_toSet fun p _ => ?_
    refine Set.Finite.biUnion (range (B + 1)).finite_toSet fun e _ => ?_
    by_cases hp : p.Prime
    · exact (H p e hp).subset fun n hn => hn.2
    · exact Set.finite_empty.subset fun n hn => hp hn.1
  obtain ⟨N, hN⟩ := hfin.bddAbove
  refine ⟨N + 1, fun n hn t ht htn => ?_⟩
  by_contra hle
  have h1 := le_pp ht (b_pos n) htn
  have h2 : (b n).factorization t < t ^ (b n).factorization t := Nat.lt_pow_self ht.one_lt
  have hmem : n ∈ ⋃ p ∈ range (B + 1), ⋃ e ∈ range (B + 1), {n | p.Prime ∧ n ∈ CS p e} :=
    Set.mem_biUnion (Finset.mem_range.2 (by omega))
      (Set.mem_biUnion (Finset.mem_range.2 (by omega)) ⟨ht, htn, rfl⟩)
  have := hN hmem
  omega

/-- Some prime power is an exact component of infinitely many terms. -/
lemma claim1 : ∃ p e, p.Prime ∧ (CS p e).Infinite := by
  by_contra hc
  have H : ∀ p e, p.Prime → (CS p e).Finite := fun p e hp =>
    Set.not_infinite.1 (fun hinf => hc ⟨p, e, hp, hinf⟩)
  obtain ⟨N0, hN0⟩ := big_eventually H 5
  obtain ⟨N2', hN2'⟩ := big_eventually H (∑ j ∈ range N0, b j)
  obtain ⟨N3', hN3'⟩ := big_eventually H (∑ j ∈ range (max N0 N2'), b j)
  obtain ⟨m, hm, hup⟩ := exists_up (max (max N0 N2') N3')
  have hm0 := b_pos m
  have hB5m : Big 5 (b m) := hN0 m (by omega)
  have hBM2m : Big (∑ j ∈ range (max N0 N2'), b j) (b m) := hN3' m (by omega)
  have hex : ∃ q, q.Prime ∧ ¬ q ∣ b m := by
    obtain ⟨q, hq1, hq⟩ := Nat.exists_infinite_primes (b m + 1)
    exact ⟨q, hq, fun h => by have := Nat.le_of_dvd hm0 h; omega⟩
  classical
  obtain ⟨hq, hqm⟩ := Nat.find_spec hex
  have hbelow : ∀ r, r.Prime → r < Nat.find hex → r ∣ b m := fun r hr hrq => by
    by_contra h; exact Nat.find_min hex hrq ⟨hr, h⟩
  set q := Nat.find hex with hqdef
  -- a component `x` of `b m` with `x * q < b m`
  obtain ⟨p, hp, hpm, hlt⟩ : ∃ p, p.Prime ∧ p ∣ b m ∧ p ^ (b m).factorization p * q < b m := by
    by_cases hq5 : q ≤ 5
    · obtain ⟨_, p1, p2, hp1, hp2, h12, hp1m, hp2m⟩ := twoP_b m
      refine ⟨p1, hp1, hp1m, ?_⟩
      have h1 := two_comp_le hm0 hp1 hp2 h12
      have h2 := hB5m p2 hp2 hp2m
      have hx1 := one_lt_pp hp1 hm0 hp1m
      nlinarith
    · have hq6 : q ≠ 6 := fun h => by rw [h] at hq; norm_num at hq
      obtain ⟨r, hr, hr1, hr2⟩ := Nat.exists_prime_lt_and_le_two_mul ((q - 1) / 2) (by omega)
      have hrq : r < q := by omega
      have h2 := hbelow 2 Nat.prime_two (by omega)
      have h3 := hbelow 3 Nat.prime_three (by omega)
      have hrm := hbelow r hr hrq
      refine ⟨2, Nat.prime_two, h2, ?_⟩
      have hle := three_comp_le hm0 Nat.prime_two Nat.prime_three hr (by norm_num) (by omega)
        (by omega)
      have hx3 := hB5m 3 Nat.prime_three h3
      have hxr := le_pp hr hm0 hrm
      have hx2 := one_lt_pp Nat.prime_two hm0 h2
      have h6 : q < 3 ^ (b m).factorization 3 * r ^ (b m).factorization r := by
        have := Nat.mul_le_mul (show 6 ≤ 3 ^ (b m).factorization 3 by omega) hxr
        omega
      nlinarith
  have hE0 : 0 < (b m).factorization p := hp.factorization_pos_of_dvd hm0.ne' hpm
  set E := (b m).factorization p with hE
  have hqp : p ≠ q := fun h => hqm (h ▸ hpm)
  have hrel : Rel (b m) (p ^ E * q) :=
    rel_comp hp (twoP_b m) hpm hq.one_lt ((Nat.Prime.coprime_iff_not_dvd hq).2 hqm)
  obtain ⟨i, -, hbi⟩ :=
    b_min m (p ^ E * q) (Nat.mul_pos (pow_pos hp.pos _) hq.pos) hrel (by omega)
  have hxM2 : ∑ j ∈ range (max N0 N2'), b j < p ^ E := hBM2m p hp hpm
  have hxq : p ^ E ≤ b i := by rw [hbi]; exact Nat.le_mul_of_pos_right _ hq.pos
  have hiN2 : max N0 N2' ≤ i := by
    by_contra h
    have := le_sumB (show i < max N0 N2' by omega)
    omega
  have hBM0i : Big (∑ j ∈ range N0, b j) (b i) := hN2' i (by omega)
  obtain ⟨hfp, hfq⟩ := fact_ppq (e := E) hp hq hqp
  rw [← hbi] at hfp hfq
  have hpi : p ∣ b i := by rw [hbi]; exact Dvd.dvd.mul_right (dvd_pow_self p hE0.ne') q
  have hqi : q ∣ b i := by rw [hbi]; exact Dvd.intro_left _ rfl
  have hxM0 : ∑ j ∈ range N0, b j < p ^ E := by have := hBM0i p hp hpi; rwa [hfp] at this
  have hqM0 : ∑ j ∈ range N0, b j < q := by
    have := hBM0i q hq hqi; rwa [hfq, pow_one] at this
  -- the smaller component `u` of `b i`
  obtain ⟨t, ht, hti, hux, huq, huM0⟩ : ∃ t, t.Prime ∧ t ∣ b i ∧
      t ^ (b i).factorization t ≤ p ^ E ∧ t ^ (b i).factorization t ≤ q ∧
      ∑ j ∈ range N0, b j < t ^ (b i).factorization t := by
    by_cases hxq' : p ^ E ≤ q
    · exact ⟨p, hp, hpi, by rw [hfp], by rw [hfp]; exact hxq', by rw [hfp]; exact hxM0⟩
    · exact ⟨q, hq, hqi, by rw [hfq, pow_one]; omega, by rw [hfq, pow_one],
        by rw [hfq, pow_one]; exact hqM0⟩
  have hprimes : ∀ s, s.Prime → s ∣ b i → s = p ∨ s = q := fun s hs hsd =>
    prime_of_dvd_ppq hp hq hs (hbi ▸ hsd)
  -- a prime `r ≤ 5` not dividing `b i`
  obtain ⟨r, hr, hr5, hri⟩ : ∃ r, r.Prime ∧ r ≤ 5 ∧ ¬ r ∣ b i := by
    by_cases h2 : 2 ∣ b i
    · by_cases h3 : 3 ∣ b i
      · refine ⟨5, by norm_num, le_rfl, fun h5 => ?_⟩
        rcases hprimes 2 Nat.prime_two h2 with h2' | h2' <;>
        rcases hprimes 3 Nat.prime_three h3 with h3' | h3' <;>
        rcases hprimes 5 (by norm_num) h5 with h5' | h5' <;> omega
      · exact ⟨3, Nat.prime_three, by norm_num, h3⟩
    · exact ⟨2, Nat.prime_two, by norm_num, h2⟩
  have hrt : t ≠ r := fun h => hri (h ▸ hti)
  have hu0 : 0 < t ^ (b i).factorization t := pow_pos ht.pos _
  have hrel2 : Rel (b i) (t ^ (b i).factorization t * r) :=
    rel_comp ht (twoP_b i) hti hr.one_lt ((Nat.Prime.coprime_iff_not_dvd hr).2 hri)
  have hfresh : ∀ j, b j ≠ t ^ (b i).factorization t * r := by
    intro j hj
    by_cases hjN : j < N0
    · have := le_sumB hjN
      have : t ^ (b i).factorization t ≤ t ^ (b i).factorization t * r :=
        Nat.le_mul_of_pos_right _ hr.pos
      omega
    · have hB := hN0 j (by omega)
      have hrj : r ∣ b j := by rw [hj]; exact Dvd.intro_left _ rfl
      have hfr := (fact_ppq (e := (b i).factorization t) ht hr hrt).2
      have := hB r hr hrj
      rw [hj, hfr, pow_one] at this
      omega
  have hle : b (i + 1) ≤ t ^ (b i).factorization t * r :=
    b_le i _ (Nat.mul_pos hu0 hr.pos) hrel2 (fun j _ => hfresh j)
  -- the next term is too large
  obtain ⟨s, hs, hsi, hsi1⟩ := rel_shared (b_rel i)
  obtain ⟨s', hs', hs'i1, hs'i⟩ := rel_new_right (b_rel i)
  have hss' : s ≠ s' := fun h => hs'i (h ▸ hsi)
  have heq := rel_eq (b_rel i) hs hsi hsi1
  have hcs : t ^ (b i).factorization t ≤ s ^ (b (i + 1)).factorization s := by
    rw [← heq]
    rcases hprimes s hs hsi with h | h
    · rw [h, hfp]; exact hux
    · rw [h, hfq, pow_one]; exact huq
  have h5 := hN0 (i + 1) (by omega) s' hs' hs'i1
  have h2c := two_comp_le (b_pos (i + 1)) hs hs' hss'
  have e1 : t ^ (b i).factorization t * r ≤ t ^ (b i).factorization t * 5 :=
    Nat.mul_le_mul_left _ hr5
  have e2 : t ^ (b i).factorization t * 5 <
      t ^ (b i).factorization t * s' ^ (b (i + 1)).factorization s' := by nlinarith
  have e3 : t ^ (b i).factorization t * s' ^ (b (i + 1)).factorization s' ≤
      s ^ (b (i + 1)).factorization s * s' ^ (b (i + 1)).factorization s' :=
    Nat.mul_le_mul_right _ hcs
  omega

end OMAproof
namespace OMAproof

open OMA.S_oeis_a382655 Finset

lemma fact_pp_pp {p q a c : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q) :
    (p ^ a * q ^ c).factorization p = a ∧ (p ^ a * q ^ c).factorization q = c := by
  rw [Nat.factorization_mul (pow_ne_zero _ hp.ne_zero) (pow_ne_zero _ hq.ne_zero)]
  simp [Nat.Prime.factorization_pow hp, Nat.Prime.factorization_pow hq, hpq, Ne.symm hpq]

lemma prime_of_dvd_pp_pp {p q a c s : ℕ} (hp : p.Prime) (hq : q.Prime) (hs : s.Prime)
    (hd : s ∣ p ^ a * q ^ c) : s = p ∨ s = q := by
  rcases (Nat.Prime.dvd_mul hs).1 hd with h | h
  · exact Or.inl ((Nat.prime_dvd_prime_iff_eq hs hp).1 (hs.dvd_of_dvd_pow h))
  · exact Or.inr ((Nat.prime_dvd_prime_iff_eq hs hq).1 (hs.dvd_of_dvd_pow h))

/-- `p, q` the only primes dividing `x`: then `2, 3, 5` cannot all divide `x`. -/
lemma not_all_small {p q x : ℕ} (h : ∀ s, s.Prime → s ∣ x → s = p ∨ s = q)
    (h5 : ∀ r, r.Prime → r ≤ 5 → r ∣ x) : False := by
  rcases h 2 Nat.prime_two (h5 2 Nat.prime_two (by norm_num)) with a | a <;>
  rcases h 3 Nat.prime_three (h5 3 Nat.prime_three (by norm_num)) with c | c <;>
  rcases h 5 (by norm_num) (h5 5 (by norm_num) (by norm_num)) with d | d <;> omega

/-- Indices where `p^e` is an exact component and `r` does not divide the term. -/
def CT (p e r : ℕ) : Set ℕ := {n | p ∣ b n ∧ (b n).factorization p = e ∧ ¬ r ∣ b n}

lemma least_nondiv (n : ℕ) (hn : 0 < n) : ∃ q, q.Prime ∧ ¬ q ∣ n ∧ ∀ r, r.Prime → r < q → r ∣ n := by
  have hex : ∃ q, q.Prime ∧ ¬ q ∣ n := by
    obtain ⟨q, hq1, hq⟩ := Nat.exists_infinite_primes (n + 1)
    exact ⟨q, hq, fun h => by have := Nat.le_of_dvd hn h; omega⟩
  classical
  exact ⟨Nat.find hex, (Nat.find_spec hex).1, (Nat.find_spec hex).2, fun r hr hrq => by
    by_contra h; exact Nat.find_min hex hrq ⟨hr, h⟩⟩

/-- Some exact component recurs together with a prime that recurs as a non-divisor. -/
lemma claim2 : ∃ t d r, t.Prime ∧ r.Prime ∧ r ≠ t ∧ (CT t d r).Infinite := by
  obtain ⟨p, e, hp, hS⟩ := claim1
  by_contra hc
  have HB : ∀ r, r.Prime → r ≠ p → (CT p e r).Finite := fun r hr hrp =>
    Set.not_infinite.1 (fun hinf => hc ⟨p, e, r, hp, hr, hrp, hinf⟩)
  obtain ⟨n0, hn0⟩ := hS.nonempty
  have he0 : 0 < e := by rw [← hn0.2]; exact hp.factorization_pos_of_dvd (b_pos n0).ne' hn0.1
  have hpe : 2 ≤ p ^ e := le_trans hp.two_le (Nat.le_self_pow he0.ne' p)
  -- in `CS p e`, every small prime eventually divides the term
  have hev : ∀ B, ∃ N, ∀ n ∈ CS p e, N ≤ n → ∀ r, r.Prime → r ≤ B → r ∣ b n := by
    intro B
    have hfin : (⋃ r ∈ range (B + 1), {n | r.Prime ∧ r ≠ p ∧ n ∈ CT p e r}).Finite :=
      Set.Finite.biUnion (range (B + 1)).finite_toSet fun r _ => by
        by_cases h : r.Prime ∧ r ≠ p
        · exact (HB r h.1 h.2).subset fun n hn => hn.2.2
        · exact Set.finite_empty.subset fun n hn => h ⟨hn.1, hn.2.1⟩
    obtain ⟨N, hN⟩ := hfin.bddAbove
    refine ⟨N + 1, fun n hn hNn r hr hrB => ?_⟩
    by_cases hrp : r = p
    · rw [hrp]; exact hn.1
    · by_contra hrn
      have := hN (Set.mem_biUnion (Finset.mem_range.2 (by omega)) ⟨hr, hrp, hn.1, hn.2, hrn⟩)
      omega
  obtain ⟨N, hN⟩ := hev 5
  set U := {n | n ∈ CS p e ∧ N + 1 ≤ n ∧ n - 1 ∉ CS p e} with hUdef
  -- `U` is infinite, otherwise the terms eventually decrease
  have hU : U.Infinite := by
    intro hUfin
    obtain ⟨N1', hN1'⟩ := hUfin.bddAbove
    have hdown : ∀ d n, n ∈ CS p e → N + 1 + N1' + 1 + d ≤ n → n - d ∈ CS p e := by
      intro d
      induction d with
      | zero => intro n hn _; simpa using hn
      | succ d ih =>
        intro n hn hle
        have h1 := ih n hn (by omega)
        by_contra h2
        have hmem : n - d ∈ U :=
          ⟨h1, by omega, by rwa [show n - d - 1 = n - (d + 1) by omega]⟩
        have := hN1' hmem
        omega
    have hall : ∀ m, N + 1 + N1' + 1 ≤ m → m ∈ CS p e := by
      intro m hm
      obtain ⟨n, hn, hmn⟩ := hS.exists_gt m
      have := hdown (n - m) n hn (by omega)
      rwa [show n - (n - m) = m by omega] at this
    obtain ⟨N2, hN2⟩ := hev (∑ j ∈ range N, b j + 4 * p ^ e + 7)
    have hdesc : ∀ m, N + 1 + N1' + 1 + N2 ≤ m → b (m + 1) < b m := by
      intro m hm
      have hmS := hall m (by omega)
      have hdiv := hN2 m hmS (by omega)
      have hm0 := b_pos m
      obtain ⟨q, hq, hqm, hbelow⟩ := least_nondiv (b m) hm0
      have hqB : ∑ j ∈ range N, b j + 4 * p ^ e + 7 < q := by
        by_contra h; exact hqm (hdiv q hq (by omega))
      obtain ⟨k, hk⟩ := hq.odd_of_ne_two (by omega)
      obtain ⟨r1, hr1, hr1a, hr1b⟩ := Nat.exists_prime_lt_and_le_two_mul (p ^ e) (by omega)
      obtain ⟨r2, hr2, hr2a, hr2b⟩ := Nat.exists_prime_lt_and_le_two_mul ((q - 1) / 2) (by omega)
      have h2 := hbelow 2 Nat.prime_two (by omega)
      have hr1m := hbelow r1 hr1 (by omega)
      have hr2m := hbelow r2 hr2 (by omega)
      have hle := three_comp_le hm0 Nat.prime_two hr1 hr2 (by omega) (by omega) (by omega)
      have hx2 := le_pp Nat.prime_two hm0 h2
      have hx1 := le_pp hr1 hm0 hr1m
      have hx3 := le_pp hr2 hm0 hr2m
      have hbig : p ^ e * q < b m := by
        have h1 : 2 * r1 * r2 ≤ 2 ^ (b m).factorization 2 * r1 ^ (b m).factorization r1 *
            r2 ^ (b m).factorization r2 := Nat.mul_le_mul (Nat.mul_le_mul hx2 hx1) hx3
        have h3 : q + 1 ≤ 2 * r2 := by omega
        have h4 : (p ^ e + 1) * (q + 1) ≤ r1 * (2 * r2) := Nat.mul_le_mul (by omega) h3
        have h5 : r1 * (2 * r2) = 2 * r1 * r2 := by ring
        have h6 : p ^ e * q < (p ^ e + 1) * (q + 1) := by nlinarith
        omega
      have hrel : Rel (b m) (p ^ e * q) := by
        have := rel_comp hp (twoP_b m) hmS.1 hq.one_lt ((Nat.Prime.coprime_iff_not_dvd hq).2 hqm)
        rwa [hmS.2] at this
      have hqp : p ≠ q := fun h => hqm (h ▸ hmS.1)
      have hfresh : ∀ j, b j ≠ p ^ e * q := by
        intro j hj
        by_cases hjN : j < N
        · have := le_sumB hjN
          have : q ≤ p ^ e * q := Nat.le_mul_of_pos_left q (by omega)
          omega
        · obtain ⟨hf1, -⟩ := fact_ppq (e := e) hp hq hqp
          have hjS : j ∈ CS p e :=
            ⟨by rw [hj]; exact Dvd.dvd.mul_right (dvd_pow_self p he0.ne') q, by rw [hj]; exact hf1⟩
          have h235 := hN j hjS (by omega)
          rw [hj] at h235
          exact not_all_small (fun s hs hsd => prime_of_dvd_ppq hp hq hs hsd) h235
      have := b_le m (p ^ e * q) (Nat.mul_pos (by omega) hq.pos) hrel (fun j _ => hfresh j)
      omega
    obtain ⟨m, hm, hup⟩ := exists_up (N + 1 + N1' + 1 + N2)
    have := hdesc m hm
    omega
  -- each element of `U` yields a small component of the previous term avoiding `p`
  have hkey : ∀ n ∈ U, ∃ t, t.Prime ∧ t ∣ b (n - 1) ∧ ¬ p ∣ b (n - 1) ∧
      t ≤ ∑ j ∈ range N, b j ∧ (b (n - 1)).factorization t ≤ ∑ j ∈ range N, b j := by
    rintro n ⟨hnS, hnN, hn1⟩
    obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
    rw [Nat.add_sub_cancel] at hn1 ⊢
    have hrel := b_rel k
    have hpk : ¬ p ∣ b k := fun hpk => hn1 ⟨hpk, (rel_eq hrel hp hpk hnS.1).trans hnS.2⟩
    obtain ⟨t, ht, htk, htk1⟩ := rel_shared hrel
    have htp : t ≠ p := fun h => hpk (h ▸ htk)
    have heq := rel_eq hrel ht htk htk1
    have hrel2 : Rel (b k) (t ^ (b k).factorization t * p ^ e) :=
      rel_comp ht (twoP_b k) htk (by omega)
        (Nat.Coprime.pow_left _ ((Nat.Prime.coprime_iff_not_dvd hp).2 hpk))
    have h235 := hN (k + 1) hnS (by omega)
    obtain ⟨w, hw, hwk1, hwt, hwp⟩ : ∃ w, w.Prime ∧ w ∣ b (k + 1) ∧ w ≠ t ∧ w ≠ p := by
      by_cases h2 : 2 ≠ t ∧ 2 ≠ p
      · exact ⟨2, Nat.prime_two, h235 2 Nat.prime_two (by norm_num), h2.1, h2.2⟩
      by_cases h3 : 3 ≠ t ∧ 3 ≠ p
      · exact ⟨3, Nat.prime_three, h235 3 Nat.prime_three (by norm_num), h3.1, h3.2⟩
      refine ⟨5, by norm_num, h235 5 (by norm_num) le_rfl, ?_, ?_⟩ <;> omega
    have hlt : t ^ (b k).factorization t * p ^ e < b (k + 1) := by
      have h3 := three_comp_le (b_pos (k + 1)) ht hp hw htp (Ne.symm hwt) (Ne.symm hwp)
      rw [← heq, hnS.2] at h3
      have := one_lt_pp hw (b_pos (k + 1)) hwk1
      have h0 : 0 < t ^ (b k).factorization t * p ^ e :=
        Nat.mul_pos (pow_pos ht.pos _) (pow_pos hp.pos _)
      nlinarith
    obtain ⟨j, -, hj⟩ :=
      b_min k _ (Nat.mul_pos (pow_pos ht.pos _) (pow_pos hp.pos _)) hrel2 hlt
    obtain ⟨hf1, hf2⟩ := fact_pp_pp (a := (b k).factorization t) (c := e) ht hp htp
    have hjN : j < N := by
      by_contra hjN
      have hjS : j ∈ CS p e :=
        ⟨by rw [hj]; exact Dvd.dvd.mul_left (dvd_pow_self p he0.ne') _, by rw [hj]; exact hf2⟩
      have h235' := hN j hjS (by omega)
      rw [hj] at h235'
      exact not_all_small (fun s hs hsd => prime_of_dvd_pp_pp ht hp hs hsd) h235'
    have hbj := le_sumB hjN
    have hcomp : t ^ (b k).factorization t ≤ b j := by
      rw [hj]; exact Nat.le_mul_of_pos_right _ (pow_pos hp.pos _)
    have h1 := le_pp ht (b_pos k) htk
    have h2 : (b k).factorization t < t ^ (b k).factorization t := Nat.lt_pow_self ht.one_lt
    exact ⟨t, ht, htk, hpk, by omega, by omega⟩
  choose! T hT using hkey
  -- pigeonhole on the pair (component prime, exponent)
  obtain ⟨t, f, hinf⟩ : ∃ t f, {n | n ∈ U ∧ T n = t ∧ (b (n - 1)).factorization t = f}.Infinite := by
    by_contra hcon
    apply hU
    refine (Set.Finite.biUnion (range (∑ j ∈ range N, b j + 1)).finite_toSet fun t _ =>
      Set.Finite.biUnion (range (∑ j ∈ range N, b j + 1)).finite_toSet fun f _ =>
        Set.not_infinite.1 (fun h => hcon ⟨t, f, h⟩)).subset ?_
    intro n hn
    obtain ⟨-, -, -, htM, hfM⟩ := hT n hn
    exact Set.mem_biUnion (Finset.mem_range.2 (by omega))
      (Set.mem_biUnion (Finset.mem_range.2 (by omega)) ⟨hn, rfl, rfl⟩)
  obtain ⟨n1, hn1⟩ := hinf.nonempty
  obtain ⟨ht, htk, hpk, -, -⟩ := hT n1 hn1.1
  rw [hn1.2.1] at ht htk
  apply hc
  refine ⟨t, f, p, ht, hp, fun h => hpk (h ▸ htk), ?_⟩
  refine Set.infinite_of_injOn_mapsTo (f := fun n => n - 1) ?_ ?_ hinf
  · intro x hx y hy hxy
    have := hx.1.2.1
    have := hy.1.2.1
    simp only at hxy
    omega
  · intro n hn
    obtain ⟨ht', htk', hpk', -, -⟩ := hT n hn.1
    rw [hn.2.1] at ht' htk'
    exact ⟨htk', hn.2.2, hpk'⟩

end OMAproof
namespace OMAproof

open OMA.S_oeis_a382655 Finset

-- Products of three prime powers

lemma fact3 {x y z a c d : ℕ} (hx : x.Prime) (hy : y.Prime) (hz : z.Prime) (hxy : x ≠ y)
    (hxz : x ≠ z) (hyz : y ≠ z) :
    (x ^ a * (y ^ c * z ^ d)).factorization x = a ∧
      (x ^ a * (y ^ c * z ^ d)).factorization y = c := by
  rw [Nat.factorization_mul (pow_ne_zero _ hx.ne_zero)
      (mul_ne_zero (pow_ne_zero _ hy.ne_zero) (pow_ne_zero _ hz.ne_zero)),
    Nat.factorization_mul (pow_ne_zero _ hy.ne_zero) (pow_ne_zero _ hz.ne_zero)]
  simp [Nat.Prime.factorization_pow hx, Nat.Prime.factorization_pow hy,
    Nat.Prime.factorization_pow hz, hxy, hxz, hyz, Ne.symm hxy]

lemma prime_dvd3 {x y z a c d s : ℕ} (hx : x.Prime) (hy : y.Prime) (hz : z.Prime)
    (hs : s.Prime) (h : s ∣ x ^ a * (y ^ c * z ^ d)) : s = x ∨ s = y ∨ s = z := by
  rcases (Nat.Prime.dvd_mul hs).1 h with h1 | h1
  · exact Or.inl ((Nat.prime_dvd_prime_iff_eq hs hx).1 (hs.dvd_of_dvd_pow h1))
  · rcases (Nat.Prime.dvd_mul hs).1 h1 with h2 | h2
    · exact Or.inr (Or.inl ((Nat.prime_dvd_prime_iff_eq hs hy).1 (hs.dvd_of_dvd_pow h2)))
    · exact Or.inr (Or.inr ((Nat.prime_dvd_prime_iff_eq hs hz).1 (hs.dvd_of_dvd_pow h2)))

lemma dvd3_left {x y z a c d : ℕ} (_hx : x.Prime) (ha : 0 < a) : x ∣ x ^ a * (y ^ c * z ^ d) :=
  dvd_mul_of_dvd_left (dvd_pow_self x ha.ne') _

lemma dvd3_mid {x y z a c d : ℕ} (_hy : y.Prime) (hc : 0 < c) : y ∣ x ^ a * (y ^ c * z ^ d) :=
  dvd_mul_of_dvd_right (dvd_mul_of_dvd_left (dvd_pow_self y hc.ne') _) _

lemma twoP3 {x y z a c d : ℕ} (hx : x.Prime) (hy : y.Prime) (hz : z.Prime) (hxy : x ≠ y)
    (ha : 0 < a) (hc : 0 < c) : TwoP (x ^ a * (y ^ c * z ^ d)) :=
  ⟨Nat.mul_pos (pow_pos hx.pos _) (Nat.mul_pos (pow_pos hy.pos _) (pow_pos hz.pos _)),
    x, y, hx, hy, hxy, dvd3_left hx ha, dvd3_mid hy hc⟩

lemma inj3 {x y z a c : ℕ} (hx : 0 < x) (hy : 0 < y) (hz : 2 ≤ z) :
    Function.Injective fun d : ℕ => x ^ a * (y ^ c * z ^ (d + 1)) := by
  intro d1 d2 h
  simp only at h
  have h1 := Nat.eq_of_mul_eq_mul_left (pow_pos hx _) h
  have h2 := Nat.eq_of_mul_eq_mul_left (pow_pos hy _) h1
  have := Nat.pow_right_injective hz h2
  omega

-- Recurring components force appearances

lemma rel_from_pp {p r e f m : ℕ} (hp : p.Prime) (hr : r.Prime) (hrp : r ≠ p) (hf : 0 < f)
    (he : 0 < e) (hm : TwoP m) (_hpm : p ∣ m) (hme : m.factorization p = e) (hrm : ¬ r ∣ m) :
    Rel (p ^ e * r ^ f) m := by
  have hpd : p ∣ p ^ e * r ^ f := dvd_mul_of_dvd_left (dvd_pow_self p he.ne') _
  have hn : TwoP (p ^ e * r ^ f) := ⟨Nat.mul_pos (pow_pos hp.pos _) (pow_pos hr.pos _), p, r,
    hp, hr, Ne.symm hrp, hpd, dvd_mul_of_dvd_right (dvd_pow_self r hf.ne') _⟩
  obtain ⟨hf1, -⟩ := fact_pp_pp (a := e) (c := f) hp hr (Ne.symm hrp)
  obtain ⟨hm0, s1, s2, hs1, hs2, h12, hs1m, hs2m⟩ := hm
  have hy : 1 < m / p ^ m.factorization p := by
    by_cases h1p : s1 = p
    · exact one_lt_compl hp hm0 hs2 (fun h => h12 (h1p.trans h.symm)) hs2m
    · exact one_lt_compl hp hm0 hs1 h1p hs1m
  have hcop : Nat.Coprime (m / p ^ m.factorization p) (p ^ e * r ^ f) := by
    apply Nat.Coprime.mul_right
    · rw [← hme]; exact Nat.Coprime.pow_right _ (Nat.coprime_ordCompl hp hm0.ne').symm
    · exact Nat.Coprime.pow_right _ (Nat.Coprime.coprime_dvd_left (Nat.ordCompl_dvd m p)
        ((Nat.Prime.coprime_iff_not_dvd hr).2 hrm).symm)
  have h := rel_comp hp hn hpd hy hcop
  rw [hf1] at h
  have hmeq : p ^ e * (m / p ^ m.factorization p) = m := by
    rw [← hme]; exact Nat.ordProj_mul_ordCompl_eq_self m p
  rwa [hmeq] at h

lemma sub1 {p e r : ℕ} (hp : p.Prime) (hr : r.Prime) (hT : (CT p e r).Infinite)
    (f : ℕ) (hf : 0 < f) : ∃ j, b j = p ^ e * r ^ f := by
  apply appears _ (Nat.mul_pos (pow_pos hp.pos _) (pow_pos hr.pos _))
  refine hT.mono fun n hn => ?_
  obtain ⟨hpn, hfe, hrn⟩ := hn
  have := rel_comp hp (twoP_b n) hpn (Nat.one_lt_pow hf.ne' hr.one_lt)
    (Nat.Coprime.pow_left _ ((Nat.Prime.coprime_iff_not_dvd hr).2 hrn))
  rwa [hfe] at this

lemma sub2 {p e r : ℕ} (hp : p.Prime) (hr : r.Prime) (hrp : r ≠ p) (hT : (CT p e r).Infinite)
    {m : ℕ} (hm : TwoP m) (hpm : p ∣ m) (hme : m.factorization p = e) (hrm : ¬ r ∣ m) :
    ∃ j, b j = m := by
  have he : 0 < e := by rw [← hme]; exact hp.factorization_pos_of_dvd hm.1.ne' hpm
  apply appears m hm.1
  have hinj : Function.Injective fun f : ℕ => p ^ e * r ^ (f + 1) := by
    intro x y h
    simp only at h
    have := Nat.pow_right_injective hr.two_le (Nat.eq_of_mul_eq_mul_left (pow_pos hp.pos _) h)
    omega
  exact inf_of_vals (fun x => Rel x m) _ hinj (fun f => sub1 hp hr hT (f + 1) (by omega))
    (fun f => rel_from_pp hp hr hrp (by omega) he hm hpm hme hrm)

/-- Every number with two distinct prime factors appears. -/
lemma surj {k : ℕ} (hk : TwoP k) : ∃ j, b j = k := by
  obtain ⟨p, e, r, hp, hr, hrp, hT⟩ := claim2
  obtain ⟨n0, hn0⟩ := hT.nonempty
  have he : 0 < e := by rw [← hn0.2.1]; exact hp.factorization_pos_of_dvd (b_pos n0).ne' hn0.1
  have hk0 := hk.1
  obtain ⟨u, hu1, hu⟩ := Nat.exists_infinite_primes (p + r + k + 1)
  obtain ⟨v, hv1, hv⟩ := Nat.exists_infinite_primes (u + 1)
  obtain ⟨w, hw1, hw⟩ := Nat.exists_infinite_primes (v + 1)
  obtain ⟨s, hs1, hs⟩ := Nat.exists_infinite_primes (w + 1)
  -- `p^e * u * v^c` appears for every `c ≥ 1`
  have step1 : ∀ c, ∃ j, b j = p ^ e * (u ^ 1 * v ^ (c + 1)) := by
    intro c
    obtain ⟨hf1, -⟩ := fact3 (a := e) (c := 1) (d := c + 1) hp hu hv (by omega) (by omega)
      (by omega)
    refine sub2 hp hr hrp hT (twoP3 hp hu hv (by omega) he (by omega)) (dvd3_left hp he) hf1
      fun hd => ?_
    rcases prime_dvd3 hp hu hv hr hd with h | h | h <;> omega
  -- hence `u` recurs as an exact component while `w` recurs as a non-divisor
  have hT2 : (CT u 1 w).Infinite := by
    refine inf_of_vals (fun x => u ∣ x ∧ x.factorization u = 1 ∧ ¬ w ∣ x) _
      (inj3 hp.pos hu.pos hv.two_le) step1 fun c => ?_
    obtain ⟨-, hf2⟩ := fact3 (a := e) (c := 1) (d := c + 1) hp hu hv (by omega) (by omega)
      (by omega)
    refine ⟨dvd3_mid hu (by omega), hf2, fun hd => ?_⟩
    rcases prime_dvd3 hp hu hv hw hd with h | h | h <;> omega
  -- `u * q^g * s^h` appears for every `h ≥ 1`, where `q^g` is a component of `k`
  have hq : k.minFac.Prime := Nat.minFac_prime (by
    obtain ⟨_, p1, _, hp1, _, _, hp1k, _⟩ := hk
    intro h1; rw [h1] at hp1k; exact hp1.one_lt.ne' (Nat.dvd_one.1 hp1k))
  have hqk : k.minFac ∣ k := Nat.minFac_dvd k
  have hqle : k.minFac ≤ k := Nat.minFac_le hk0
  have hg : 0 < k.factorization k.minFac := hq.factorization_pos_of_dvd hk0.ne' hqk
  have step3 : ∀ h, ∃ j, b j = u ^ 1 * (k.minFac ^ k.factorization k.minFac * s ^ (h + 1)) := by
    intro h
    obtain ⟨hf1, -⟩ := fact3 (a := 1) (c := k.factorization k.minFac) (d := h + 1) hu hq hs
      (by omega) (by omega) (by omega)
    refine sub2 hu hw (by omega) hT2 (twoP3 hu hq hs (by omega) (by omega) hg)
      (dvd3_left hu (by omega)) hf1 fun hd => ?_
    rcases prime_dvd3 hu hq hs hw hd with h | h | h <;> omega
  -- each of these is related to `k`
  apply appears k hk0
  refine inf_of_vals (fun x => Rel x k) _ (inj3 hu.pos hq.pos hs.two_le) step3 fun h => ?_
  show Rel (u ^ 1 * (k.minFac ^ k.factorization k.minFac * s ^ (h + 1))) k
  obtain ⟨-, hf2⟩ := fact3 (a := 1) (c := k.factorization k.minFac) (d := h + 1) hu hq hs
    (by omega) (by omega) (by omega)
  have hn := twoP3 (a := 1) (c := k.factorization k.minFac) (z := s) (d := h + 1) hu hq hs
    (by omega) (by omega) hg
  obtain ⟨_, s1, s2, hs1', hs2', h12, hs1k, hs2k⟩ := hk
  have hy : 1 < k / k.minFac ^ k.factorization k.minFac := by
    by_cases h1q : s1 = k.minFac
    · exact one_lt_compl hq hk0 hs2' (fun h => h12 (h1q.trans h.symm)) hs2k
    · exact one_lt_compl hq hk0 hs1' h1q hs1k
  have hcopk : ∀ t, t.Prime → k < t → Nat.Coprime (k / k.minFac ^ k.factorization k.minFac) t :=
    fun t ht hkt => Nat.Coprime.coprime_dvd_left (Nat.ordCompl_dvd k _)
      ((Nat.Prime.coprime_iff_not_dvd ht).2 (fun hd => by
        have := Nat.le_of_dvd hk0 hd; omega)).symm
  have hcop : Nat.Coprime (k / k.minFac ^ k.factorization k.minFac)
      (u ^ 1 * (k.minFac ^ k.factorization k.minFac * s ^ (h + 1))) := by
    apply Nat.Coprime.mul_right (Nat.Coprime.pow_right _ (hcopk u hu (by omega)))
    apply Nat.Coprime.mul_right
    · exact Nat.Coprime.pow_right _ (Nat.coprime_ordCompl hq hk0.ne').symm
    · exact Nat.Coprime.pow_right _ (hcopk s hs (by omega))
  have hrel := rel_comp hq hn (dvd3_mid hq hg) hy hcop
  rw [hf2, Nat.ordProj_mul_ordCompl_eq_self] at hrel
  exact hrel

end OMAproof

theorem OMA.solution : type_of% @OMA.S_oeis_a382655.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro n hn
    obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by simp only [Set.mem_setOf_eq] at hn; omega⟩
    show 1 < OMA.S_oeis_a382655.a (k + 1) ∧ ¬ IsPrimePow (OMA.S_oeis_a382655.a (k + 1))
    rw [OMAproof.a_succ]
    exact (OMAproof.twoP_iff _).1 (OMAproof.twoP_b k)
  · intro n hn n' hn' h
    simp only [Set.mem_setOf_eq] at hn hn'
    obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
    obtain ⟨k', rfl⟩ : ∃ k', n' = k' + 1 := ⟨n' - 1, by omega⟩
    rw [OMAproof.a_succ, OMAproof.a_succ] at h
    rw [OMAproof.b_inj h]
  · intro m hm
    obtain ⟨i, hi⟩ := OMAproof.surj ((OMAproof.twoP_iff m).2 hm)
    exact ⟨i + 1, by simp, by rw [OMAproof.a_succ, hi]⟩
