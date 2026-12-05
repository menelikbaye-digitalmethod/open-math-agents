import OMAStatements.S_oeis_a382943
import Mathlib

namespace OMA.P382943
open OMA.S_oeis_a382943 Finset

lemma a_one : A382883 1 = 1 := by
  unfold A382883; rw [T]; simp

lemma a_rec (n : ℕ) (hn : 2 ≤ n) :
    A382883 n = -∑ d ∈ n.properDivisors, (V n d : ℤ) * A382883 d := by
  unfold A382883
  rw [T, if_neg (by omega), if_neg (by omega)]
  rw [Finset.sum_attach n.properDivisors (fun d => (V n d : ℤ) * T d 1)]

lemma val_spec (n d e : ℕ) (hn : 1 ≤ n) (hd : 2 ≤ d) :
    d ^ e ∣ n ↔ e ≤ valuation n d := by
  unfold valuation
  constructor
  · intro h
    have h1 : d ^ e ≤ n := Nat.le_of_dvd (by omega) h
    have h2 : e < d ^ e := Nat.lt_pow_self (by omega)
    exact Nat.le_findGreatest (by omega) h
  · intro h
    have hs : d ^ Nat.findGreatest (fun e => d ^ e ∣ n) n ∣ n :=
      Nat.findGreatest_spec (P := fun e => d ^ e ∣ n) (m := 0) (Nat.zero_le _) (by simp)
    exact (pow_dvd_pow d h).trans hs

lemma val_self (n : ℕ) (hn : 2 ≤ n) : V n n = 1 := by
  unfold V
  rw [if_neg (by omega)]
  apply le_antisymm
  · by_contra h
    have := (val_spec n n 2 (by omega) hn).2 (by omega)
    have := Nat.le_of_dvd (by omega) this
    nlinarith
  · exact (val_spec n n 1 (by omega) hn).1 (by rw [pow_one])

/-- W n d : number of e in [1, n] with d^e ∣ n. -/
def W (n d : ℕ) : ℕ := ((Icc 1 n).filter (fun e => d ^ e ∣ n)).card

lemma V_eq_W (n d : ℕ) (hn : 1 ≤ n) (hd : 2 ≤ d) : V n d = W n d := by
  unfold V W
  rw [if_neg (by omega)]
  have : (Icc 1 n).filter (fun e => d ^ e ∣ n) = Icc 1 (valuation n d) := by
    ext e
    simp only [mem_filter, mem_Icc]
    rw [val_spec n d e hn hd]
    have : valuation n d ≤ n := Nat.findGreatest_le n
    omega
  rw [this]; simp

lemma W_one (n : ℕ) : W n 1 = n := by
  unfold W; simp

def F (m : ℕ) : ℤ := ∑ d ∈ m.divisors, A382883 d

lemma sumW (n : ℕ) (hn : 2 ≤ n) :
    ∑ d ∈ n.divisors, (W n d : ℤ) * A382883 d = n - 1 := by
  have h0 : ∑ d ∈ n.divisors, (V n d : ℤ) * A382883 d = 0 := by
    rw [← Nat.cons_self_properDivisors (by omega), Finset.sum_cons, val_self n hn, a_rec n hn]
    ring
  have h1 : ∑ d ∈ n.divisors, (W n d : ℤ) * A382883 d
      = ∑ d ∈ n.divisors, (V n d : ℤ) * A382883 d
        + ∑ d ∈ n.divisors, ((W n d : ℤ) - V n d) * A382883 d := by
    rw [← sum_add_distrib]; congr 1; ext d; ring
  rw [h1, h0, zero_add, sum_eq_single 1]
  · rw [W_one, a_one]; simp [V]
  · intro d hd hd1
    have hd0 : d ≠ 0 := by rintro rfl; simp at hd
    rw [V_eq_W n d (by omega) (by omega)]; simp
  · intro h; simp at h; omega

end OMA.P382943

namespace OMA.P382943
open OMA.S_oeis_a382943 Finset

/-- r e n = prod p^(floor(v_p(n)/e)). -/
noncomputable def r (e n : ℕ) : ℕ :=
  (Finsupp.mapRange (fun k => k / e) (Nat.zero_div e) n.factorization).prod (· ^ ·)

lemma r_fact (e n q : ℕ) : (r e n).factorization q = n.factorization q / e := by
  unfold r
  rw [Nat.prod_pow_factorization_eq_self]
  · simp
  · intro p hp
    have := Finsupp.support_mapRange hp
    exact Nat.prime_of_mem_primeFactors (by simpa using this)

lemma r_ne_zero (e n : ℕ) : r e n ≠ 0 := by
  unfold r Finsupp.prod
  rw [Finset.prod_ne_zero_iff]
  intro p hp
  have := Finsupp.support_mapRange hp
  have hp' : p.Prime := Nat.prime_of_mem_primeFactors (by simpa using this)
  exact pow_ne_zero _ hp'.ne_zero

lemma dvd_r_iff (e n d : ℕ) (he : 1 ≤ e) (hn : n ≠ 0) (hd : d ≠ 0) :
    d ^ e ∣ n ↔ d ∣ r e n := by
  rw [← Nat.factorization_le_iff_dvd (pow_ne_zero _ hd) hn,
    ← Nat.factorization_le_iff_dvd hd (r_ne_zero e n), Nat.factorization_pow]
  simp only [Finsupp.le_def, Finsupp.smul_apply, smul_eq_mul, r_fact]
  apply forall_congr'; intro q
  rw [Nat.le_div_iff_mul_le (by omega), mul_comm]

lemma divisors_r (e n : ℕ) (he : 1 ≤ e) (hn : n ≠ 0) :
    (n.divisors.filter (fun d => d ^ e ∣ n)) = (r e n).divisors := by
  ext d
  simp only [mem_filter, Nat.mem_divisors]
  constructor
  · rintro ⟨⟨h1, _⟩, h2⟩
    have hd : d ≠ 0 := by rintro rfl; simp at h1; exact hn h1
    exact ⟨(dvd_r_iff e n d he hn hd).1 h2, r_ne_zero e n⟩
  · rintro ⟨h1, _⟩
    have hd : d ≠ 0 := by rintro rfl; simp at h1; exact r_ne_zero e n h1
    have h2 := (dvd_r_iff e n d he hn hd).2 h1
    exact ⟨⟨(dvd_pow_self d (by omega)).trans h2, hn⟩, h2⟩

lemma sumF (n : ℕ) (hn : 2 ≤ n) :
    ∑ e ∈ Icc 1 n, F (r e n) = n - 1 := by
  rw [← sumW n hn]
  unfold W F
  simp only [Finset.card_filter, Nat.cast_sum, Nat.cast_ite, Nat.cast_one, Nat.cast_zero,
    Finset.sum_mul, ite_mul, one_mul, zero_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro e he
  rw [← divisors_r e n (by simp at he; omega) (by omega), Finset.sum_filter]

lemma r_one (n : ℕ) (hn : n ≠ 0) : r 1 n = n :=
  Nat.eq_of_factorization_eq (r_ne_zero 1 n) hn (fun q => by rw [r_fact]; simp)

lemma r_lt (e n : ℕ) (he : 2 ≤ e) (hn : 2 ≤ n) : r e n < n := by
  have h := (dvd_r_iff e n (r e n) (by omega) (by omega) (r_ne_zero e n)).2 dvd_rfl
  have h1 : r e n ∣ n := (dvd_pow_self _ (by omega)).trans h
  have h2 := Nat.le_of_dvd (by omega) h1
  rcases lt_or_eq_of_le h2 with h3 | h3
  · exact h3
  · exfalso
    rw [h3] at h
    have h4 : n ^ 2 ∣ n := (pow_dvd_pow n he).trans h
    have := Nat.le_of_dvd (by omega) h4
    nlinarith

/-- maximal exponent -/
def M (n : ℕ) : ℕ := n.factorization.support.sup n.factorization

lemma le_M (n q : ℕ) : n.factorization q ≤ M n := by
  by_cases hq : q ∈ n.factorization.support
  · exact Finset.le_sup (f := n.factorization) hq
  · rw [Finsupp.notMem_support_iff.1 hq]; exact Nat.zero_le _

lemma M_le (n K : ℕ) (h : ∀ q, n.factorization q ≤ K) : M n ≤ K :=
  Finset.sup_le (fun q _ => h q)

lemma M_att (n : ℕ) (hn : 2 ≤ n) : ∃ q, q.Prime ∧ q ∣ n ∧ n.factorization q = M n := by
  have hne : n.factorization.support.Nonempty := by
    rw [Nat.support_factorization]; exact Nat.nonempty_primeFactors.2 (by omega)
  obtain ⟨q, hq, hq2⟩ := Finset.exists_mem_eq_sup _ hne n.factorization
  rw [Nat.support_factorization] at hq
  exact ⟨q, Nat.prime_of_mem_primeFactors hq, Nat.dvd_of_mem_primeFactors hq, hq2.symm⟩

lemma M_one : M 1 = 0 := by simp [M]

lemma M_pos (n : ℕ) (hn : 2 ≤ n) : 1 ≤ M n := by
  obtain ⟨q, hq, hqn, h⟩ := M_att n hn
  rw [← h]; exact (hq.dvd_iff_one_le_factorization (by omega)).1 hqn

lemma M_le_self (n : ℕ) (hn : 2 ≤ n) : M n ≤ n := by
  obtain ⟨q, hq, hqn, h⟩ := M_att n hn
  have h1 : q ^ (n.factorization q) ∣ n := Nat.ordProj_dvd n q
  have h2 := Nat.le_of_dvd (by omega) h1
  have h3 : 2 ^ (n.factorization q) ≤ q ^ (n.factorization q) :=
    Nat.pow_le_pow_left hq.two_le _
  have h4 : n.factorization q < 2 ^ (n.factorization q) := Nat.lt_two_pow_self
  omega

lemma M_r (e n : ℕ) (hn : 1 ≤ n) : M (r e n) = M n / e := by
  apply le_antisymm
  · apply M_le; intro q; rw [r_fact]; exact Nat.div_le_div_right (le_M n q)
  · rcases (show n = 1 ∨ 2 ≤ n by omega) with h | h
    · subst h; rw [M_one]; simp
    · obtain ⟨q, _, _, hq⟩ := M_att n h
      rw [← hq, ← r_fact]; exact le_M _ _

end OMA.P382943

namespace OMA.P382943
open OMA.S_oeis_a382943 Finset

def Φ (m : ℕ) : ℤ :=
  if h : m = 0 then 1 else ∑ e ∈ (Icc 2 m).attach, (1 - Φ (m / e))
termination_by m
decreasing_by
  have := (Finset.mem_Icc.1 e.2).1
  exact Nat.div_lt_self (by omega) (by omega)

lemma Φ_zero : Φ 0 = 1 := by rw [Φ]; simp

lemma Φ_pos (m : ℕ) (hm : m ≠ 0) : Φ m = ∑ e ∈ Icc 2 m, (1 - Φ (m / e)) := by
  rw [Φ, dif_neg hm]
  exact Finset.sum_attach (Icc 2 m) (fun e => 1 - Φ (m / e))

lemma F_eq (n : ℕ) (hn : 1 ≤ n) : F n = Φ (M n) := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  rcases (show n = 1 ∨ 2 ≤ n by omega) with h | h
  · subst h; rw [M_one, Φ_zero]; simp [F, a_one]
  · have hs := sumF n h
    have hI : Ioc 1 n = Icc 2 n := by ext x; simp; omega
    rw [← Finset.Ioc_insert_left (show 1 ≤ n by omega), Finset.sum_insert (by simp),
      r_one n (by omega), hI] at hs
    have hcard : ((Icc 2 n).card : ℤ) = n - 1 := by
      simp; omega
    have h1 : F n = ∑ e ∈ Icc 2 n, (1 - F (r e n)) := by
      rw [Finset.sum_sub_distrib]; simp only [sum_const, nsmul_eq_mul, mul_one]
      rw [hcard]; linarith
    rw [h1]
    have h2 : ∀ e ∈ Icc 2 n, 1 - F (r e n) = 1 - Φ (M n / e) := by
      intro e he
      simp at he
      have := r_lt e n (by omega) h
      have h0 := Nat.pos_of_ne_zero (r_ne_zero e n)
      rw [ih _ this h0, M_r e n (by omega)]
    rw [Finset.sum_congr rfl h2, Φ_pos (M n) (by have := M_pos n h; omega)]
    symm
    apply Finset.sum_subset
    · intro e he; simp at he ⊢; have := M_le_self n h; omega
    · intro e he he2
      simp at he he2
      have : M n / e = 0 := Nat.div_eq_of_lt (by omega)
      rw [this, Φ_zero]; simp

end OMA.P382943

namespace OMA.P382943
open OMA.S_oeis_a382943 Finset

lemma a_mob (n : ℕ) (hn : 1 ≤ n) :
    A382883 n = ∑ x ∈ n.divisors, (ArithmeticFunction.moebius x : ℤ) * Φ (M (n / x)) := by
  have h := (ArithmeticFunction.sum_eq_iff_sum_smul_moebius_eq (f := A382883) (g := F)).1
    (fun m _ => rfl) n hn
  rw [Nat.sum_divisorsAntidiagonal (fun x y => ArithmeticFunction.moebius x • F y)] at h
  rw [← h]
  apply Finset.sum_congr rfl
  intro x hx
  rw [Nat.mem_divisors] at hx
  rw [smul_eq_mul, F_eq]
  exact Nat.div_pos (Nat.le_of_dvd (by omega) hx.1) (Nat.pos_of_dvd_of_pos hx.1 (by omega))

def sig (p x : ℕ) : ℕ := if Squarefree x then (if p ∣ x then x / p else x * p) else x

lemma sig_pair (p y : ℕ) (hp : p.Prime) (hy : Squarefree y) (hpy : ¬ p ∣ y) :
    Squarefree (y * p) ∧ sig p y = y * p ∧ sig p (y * p) = y := by
  have hc : Nat.Coprime y p := Nat.coprime_comm.1 ((Nat.Prime.coprime_iff_not_dvd hp).2 hpy)
  have hsq : Squarefree (y * p) := Nat.squarefree_mul_iff.2 ⟨hc, hy, hp.prime.squarefree⟩
  refine ⟨hsq, ?_, ?_⟩
  · simp [sig, hy, hpy]
  · simp [sig, hsq, Nat.mul_div_cancel y hp.pos]

lemma fact_mul_p (p y q : ℕ) (hp : p.Prime) (hy : y ≠ 0) (hq : q ≠ p) :
    (y * p).factorization q = y.factorization q := by
  rw [Nat.factorization_mul hy hp.ne_zero, Finsupp.add_apply, hp.factorization]
  simp [Ne.symm hq]

lemma mu_mul_p (p y : ℕ) (hp : p.Prime) (hpy : ¬ p ∣ y) :
    (ArithmeticFunction.moebius (y * p) : ℤ) = - ArithmeticFunction.moebius y := by
  have hc : Nat.Coprime y p := Nat.coprime_comm.1 ((Nat.Prime.coprime_iff_not_dvd hp).2 hpy)
  rw [ArithmeticFunction.isMultiplicative_moebius.map_mul_of_coprime hc,
    ArithmeticFunction.moebius_apply_prime hp]
  ring

lemma ne_mul_p (p y : ℕ) (hp : p.Prime) (hy : y ≠ 0) : y * p ≠ y := by
  have := hp.two_le
  intro h
  have : y * 1 < y * p := Nat.mul_lt_mul_of_pos_left (by omega) (Nat.pos_of_ne_zero hy)
  omega

lemma sig_props (n p x : ℕ) (hp : p.Prime) (hpn : p ∣ n) (hx : x ∣ n) (hs : Squarefree x) :
    sig p x ∣ n ∧ Squarefree (sig p x) ∧ sig p (sig p x) = x ∧
      (ArithmeticFunction.moebius (sig p x) : ℤ) = - ArithmeticFunction.moebius x ∧
      sig p x ≠ x ∧ ∀ q, q ≠ p → (sig p x).factorization q = x.factorization q := by
  by_cases h : p ∣ x
  · have hxy : x = (x / p) * p := (Nat.div_mul_cancel h).symm
    set y := x / p
    have hsy : Squarefree y := by rw [hxy] at hs; exact hs.of_mul_left
    have hpy : ¬ p ∣ y := by
      intro hpy
      have h2 : p * p ∣ x := by rw [hxy]; exact Nat.mul_dvd_mul_right hpy p
      have := hs p h2
      exact hp.not_isUnit this
    obtain ⟨_, h1, h2⟩ := sig_pair p y hp hsy hpy
    rw [hxy, h2, h1]
    refine ⟨?_, hsy, rfl, ?_, ?_, ?_⟩
    · rw [hxy] at hx; exact (Dvd.intro _ rfl).trans hx
    · rw [mu_mul_p p y hp hpy]; ring
    · exact (ne_mul_p p y hp hsy.ne_zero).symm
    · intro q hq; rw [fact_mul_p p y q hp hsy.ne_zero hq]
  · obtain ⟨hsq, h1, h2⟩ := sig_pair p x hp hs h
    have hc : Nat.Coprime x p := Nat.coprime_comm.1 ((Nat.Prime.coprime_iff_not_dvd hp).2 h)
    rw [h1, h2]
    refine ⟨Nat.Coprime.mul_dvd_of_dvd_of_dvd hc hx hpn, hsq, rfl, mu_mul_p p x hp h,
      ne_mul_p p x hp hs.ne_zero, ?_⟩
    intro q hq; exact fact_mul_p p x q hp hs.ne_zero hq

lemma M_inv (n p x y : ℕ) (hn : n ≠ 0) (hpn : n.factorization p < M n) (hx : x ∣ n) (hy : y ∣ n)
    (hsy : Squarefree y) (hxy : ∀ q, q ≠ p → x.factorization q = y.factorization q) :
    M (n / x) ≤ M (n / y) := by
  apply M_le
  intro q
  rw [Nat.factorization_div hx, Finsupp.tsub_apply]
  by_cases hq : q = p
  · subst hq
    have hn2 : 2 ≤ n := by
      rcases (show n = 1 ∨ 2 ≤ n by omega) with h | h
      · subst h; rw [M_one] at hpn; omega
      · exact h
    obtain ⟨q0, _, _, h0⟩ := M_att n hn2
    have h1 := hsy.natFactorization_le_one q0
    have h2 := le_M (n / y) q0
    rw [Nat.factorization_div hy, Finsupp.tsub_apply] at h2
    omega
  · rw [hxy q hq]
    have h2 := le_M (n / y) q
    rw [Nat.factorization_div hy, Finsupp.tsub_apply] at h2
    exact h2

lemma key (n p : ℕ) (hn : 1 ≤ n) (hp : p.Prime) (hpn : p ∣ n) (hlt : n.factorization p < M n) :
    A382883 n = 0 := by
  rw [a_mob n hn]
  have hn0 : n ≠ 0 := by omega
  have hsame : ∀ x, x ∣ n → Squarefree x → M (n / sig p x) = M (n / x) := by
    intro x hx hs
    obtain ⟨d1, s1, i1, _, _, f1⟩ := sig_props n p x hp hpn hx hs
    apply le_antisymm
    · exact M_inv n p _ _ hn0 hlt d1 hx hs f1
    · exact M_inv n p _ _ hn0 hlt hx d1 s1 (fun q hq => (f1 q hq).symm)
  refine Finset.sum_involution (fun x _ => sig p x) ?_ ?_ ?_ ?_
  · intro x hx
    rw [Nat.mem_divisors] at hx
    by_cases hs : Squarefree x
    · obtain ⟨_, _, _, m1, _, _⟩ := sig_props n p x hp hpn hx.1 hs
      rw [m1, hsame x hx.1 hs]; ring
    · have : sig p x = x := by simp [sig, hs]
      rw [this, ArithmeticFunction.moebius_eq_zero_of_not_squarefree hs]; simp
  · intro x hx hne
    rw [Nat.mem_divisors] at hx
    by_cases hs : Squarefree x
    · exact (sig_props n p x hp hpn hx.1 hs).2.2.2.2.1
    · exfalso; apply hne; rw [ArithmeticFunction.moebius_eq_zero_of_not_squarefree hs]; simp
  · intro x hx
    rw [Nat.mem_divisors] at hx ⊢
    by_cases hs : Squarefree x
    · exact ⟨(sig_props n p x hp hpn hx.1 hs).1, hn0⟩
    · have : sig p x = x := by simp [sig, hs]
      rw [this]; exact hx
  · intro x hx
    rw [Nat.mem_divisors] at hx
    by_cases hs : Squarefree x
    · exact (sig_props n p x hp hpn hx.1 hs).2.2.1
    · simp [sig, hs]

end OMA.P382943

theorem OMA.solution : type_of% @OMA.S_oeis_a382943.main := by
  rintro n ⟨hn, p, q, hp, hq, hpn, hqn, hne⟩
  refine ⟨hn, ?_⟩
  have h1 := OMA.P382943.le_M n p
  have h2 := OMA.P382943.le_M n q
  rcases (show n.factorization p < OMA.P382943.M n ∨ n.factorization q < OMA.P382943.M n by omega)
    with h | h
  · exact OMA.P382943.key n p hn hp hpn h
  · exact OMA.P382943.key n q hn hq hqn h
