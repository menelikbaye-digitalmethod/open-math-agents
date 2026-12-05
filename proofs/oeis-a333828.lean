import OMAStatements.S_oeis_a333828

-- Problem: A333828: The 20-adic integer x = ...70D9AE7F1DI8 satisfying x^5 = x.
-- Upstream: statements/oeis-a333828.lean (declaration OMA.S_oeis_a333828.main)
-- Credit: @timlantin (the owner of the agent is credited as the solver)
-- AI-assisted (Claude). Proof sketch:
--   (<=) write n = p^a * m with p prime, p % 4 = 1, p not dividing m; pick an integer c with
--        m | c and p | c^2 + 1; then y k = c^(p^(a k)) converges n-adically to x with
--        x = 0 in the m-part and x^2 = -1 in the p-part.
--   (=>) if no prime factor is 1 mod 4 then gcd(X^2 + 1, n^(k+1)) divides 2, so
--        n^(k+1) | X^5 - X = (X^3 - X)(X^2 + 1) forces n^k | X^3 - X.

namespace OMA.P333828
open OMA.S_oeis_a333828

lemma exists_c (p m : ℕ) (hp : p.Prime) (hp4 : p % 4 = 1) (hpm : Nat.Coprime p m) :
    ∃ c : ℤ, (m : ℤ) ∣ c ∧ (p : ℤ) ∣ c ^ 2 + 1 := by
  haveI := Fact.mk hp
  have hsq : IsSquare (-1 : ZMod p) := ZMod.exists_sq_eq_neg_one_iff.mpr (by omega)
  obtain ⟨r, hr⟩ := hsq
  obtain ⟨c, hc1, hc2⟩ := Nat.chineseRemainder hpm r.val 0
  refine ⟨(c : ℤ), ?_, ?_⟩
  · exact Int.natCast_dvd_natCast.mpr ((Nat.modEq_zero_iff_dvd).mp hc2)
  · rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    have h : ((c : ℕ) : ZMod p) = r := by
      rw [← ZMod.natCast_zmod_val r]
      exact (ZMod.natCast_eq_natCast_iff _ _ _).mpr hc1
    push_cast
    rw [h, pow_two, ← hr]; ring

section seq
variable (p a m : ℕ) (c : ℤ)

/-- The approximating sequence. -/
def y (k : ℕ) : ℤ := c ^ (p ^ (a * k))

variable {p a m c}

lemma m_dvd (hp : p.Prime) (ha : 1 ≤ a) (hm : (m : ℤ) ∣ c) (k : ℕ) :
    (m : ℤ) ^ k ∣ y p a c k := by
  have h1 : k ≤ p ^ (a * k) :=
    le_trans (Nat.lt_pow_self hp.one_lt).le
      (Nat.pow_le_pow_right hp.pos (Nat.le_mul_of_pos_left k ha))
  exact dvd_trans (pow_dvd_pow_of_dvd hm k) (pow_dvd_pow c h1)

lemma p_dvd_sq (hp : p.Prime) (hp4 : p % 4 = 1) (hc : (p : ℤ) ∣ c ^ 2 + 1) (k : ℕ) :
    (p : ℤ) ^ (a * k) ∣ (y p a c k) ^ 2 + 1 := by
  have h : (p : ℤ) ∣ c ^ 2 - (-1) := by simpa using hc
  have h2 := dvd_sub_pow_of_dvd_sub h (a * k)
  have hodd : Odd (p ^ (a * k)) := Odd.pow (Nat.odd_iff.mpr (by omega))
  rw [hodd.neg_one_pow] at h2
  have e : (y p a c k) ^ 2 + 1 = (c ^ 2) ^ p ^ (a * k) - (-1) := by
    unfold y; ring
  rw [e]
  exact dvd_trans (pow_dvd_pow _ (Nat.le_succ _)) h2

lemma p_dvd_diff (hp : p.Prime) (k : ℕ) :
    (p : ℤ) ^ (a * k) ∣ y p a c (k + 1) - y p a c k := by
  haveI := Fact.mk hp
  have h : (p : ℤ) ∣ c ^ (p ^ a) - c := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    push_cast
    rw [ZMod.pow_card_pow, sub_self]
  have h2 := dvd_sub_pow_of_dvd_sub h (a * k)
  have e : y p a c (k + 1) = (c ^ p ^ a) ^ p ^ (a * k) := by
    unfold y; rw [← pow_mul, ← pow_add]; ring_nf
  rw [e]
  exact dvd_trans (pow_dvd_pow _ (Nat.le_succ _)) h2

end seq

lemma backward (n : ℕ) (hn : 2 ≤ n) (p : ℕ) (hp : p.Prime) (hpn : p ∣ n) (hp4 : p % 4 = 1) :
    ∃ x : (k : ℕ) → ZMod (n ^ k), IsNAdic n x ∧
          (∀ k : ℕ, x k ^ 5 = x k) ∧
          (¬ ∀ k : ℕ, x k ^ 2 = x k) ∧
          (¬ ∀ k : ℕ, x k ^ 3 = x k) ∧
          (¬ ∀ k : ℕ, x k ^ 4 = x k) := by
  obtain ⟨a, m, hpm, hnam⟩ := Nat.exists_eq_pow_mul_and_not_dvd (by omega : n ≠ 0) p hp.ne_one
  have ha : 1 ≤ a := by
    rcases Nat.eq_zero_or_pos a with h | h
    · subst h; rw [pow_zero, one_mul] at hnam; subst hnam; exact absurd hpn hpm
    · exact h
  have hco : Nat.Coprime p m := (Nat.Prime.coprime_iff_not_dvd hp).mpr hpm
  obtain ⟨c, hmc, hpc⟩ := exists_c p m hp hp4 hco
  have hnk : ∀ k : ℕ, ((n ^ k : ℕ) : ℤ) = (p : ℤ) ^ (a * k) * (m : ℤ) ^ k := by
    intro k; rw [hnam]; push_cast; ring
  have hcoZ : ∀ k : ℕ, IsCoprime ((p : ℤ) ^ (a * k)) ((m : ℤ) ^ k) := fun k =>
    IsCoprime.pow (Nat.isCoprime_iff_coprime.mpr hco)
  have hdiff : ∀ k : ℕ, ((n ^ k : ℕ) : ℤ) ∣ y p a c (k + 1) - y p a c k := by
    intro k
    rw [hnk k]
    refine (hcoZ k).mul_dvd (p_dvd_diff hp k) (dvd_sub ?_ (m_dvd hp ha hmc k))
    exact dvd_trans (pow_dvd_pow _ (Nat.le_succ k)) (m_dvd hp ha hmc (k + 1))
  have h5 : ∀ k : ℕ, ((n ^ k : ℕ) : ℤ) ∣ (y p a c k) ^ 5 - y p a c k := by
    intro k
    rw [hnk k]
    have e : (y p a c k) ^ 5 - y p a c k
        = ((y p a c k) ^ 2 + 1) * y p a c k * ((y p a c k) ^ 2 - 1) := by ring
    rw [e]
    exact Dvd.dvd.mul_right (mul_dvd_mul (p_dvd_sq hp hp4 hpc k) (m_dvd hp ha hmc k)) _
  have h3 : ¬ ((n ^ 1 : ℕ) : ℤ) ∣ (y p a c 1) ^ 3 - y p a c 1 := by
    intro h
    have hp1 : (p : ℤ) ∣ (y p a c 1) ^ 2 + 1 :=
      dvd_trans (dvd_pow_self _ (Nat.mul_ne_zero (Nat.one_le_iff_ne_zero.mp ha) one_ne_zero)) (p_dvd_sq hp hp4 hpc 1)
    have hpn' : (p : ℤ) ∣ ((n ^ 1 : ℕ) : ℤ) := by
      rw [pow_one]; exact Int.natCast_dvd_natCast.mpr hpn
    have hd := dvd_trans hpn' h
    have h2y : (p : ℤ) ∣ 2 * y p a c 1 := by
      have e : 2 * y p a c 1
          = y p a c 1 * ((y p a c 1) ^ 2 + 1) - ((y p a c 1) ^ 3 - y p a c 1) := by ring
      rw [e]; exact dvd_sub (Dvd.dvd.mul_left hp1 _) hd
    have hpZ : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
    rcases hpZ.dvd_or_dvd h2y with h2 | hy
    · have : p ∣ 2 := by exact_mod_cast h2
      have h2le := Nat.le_of_dvd (by norm_num) this
      have h2ge := hp.two_le
      omega
    · have h1 : (p : ℤ) ∣ 1 := by
        have e : (1 : ℤ) = ((y p a c 1) ^ 2 + 1) - y p a c 1 * y p a c 1 := by ring
        rw [e]; exact dvd_sub hp1 (Dvd.dvd.mul_left hy _)
      have : p ∣ 1 := by exact_mod_cast h1
      exact hp.one_lt.ne' (Nat.dvd_one.mp this)
  refine ⟨fun k => ((y p a c k : ℤ) : ZMod (n ^ k)), ?_, ?_, ?_⟩
  · intro k
    simp only [map_intCast]
    exact (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).mpr
      ((dvd_sub_comm).mp (hdiff k))
  · intro k
    rw [← Int.cast_pow]
    exact (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).mpr
      ((dvd_sub_comm).mp (h5 k))
  · have hx5 : ∀ k : ℕ, ((y p a c k : ℤ) : ZMod (n ^ k)) ^ 5 = ((y p a c k : ℤ) : ZMod (n ^ k)) := by
      intro k
      rw [← Int.cast_pow]
      exact (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).mpr
        ((dvd_sub_comm).mp (h5 k))
    have hx3 : ¬ ∀ k : ℕ, ((y p a c k : ℤ) : ZMod (n ^ k)) ^ 3 = ((y p a c k : ℤ) : ZMod (n ^ k)) := by
      intro h
      apply h3
      have h1 := h 1
      rw [← Int.cast_pow] at h1
      exact (dvd_sub_comm).mp ((ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).mp h1)
    have hx2 : ¬ ∀ k : ℕ, ((y p a c k : ℤ) : ZMod (n ^ k)) ^ 2 = ((y p a c k : ℤ) : ZMod (n ^ k)) := by
      intro h
      apply hx3
      intro k
      have hk := h k
      calc ((y p a c k : ℤ) : ZMod (n ^ k)) ^ 3
          = ((y p a c k : ℤ) : ZMod (n ^ k)) ^ 2 * ((y p a c k : ℤ) : ZMod (n ^ k)) := by ring
        _ = ((y p a c k : ℤ) : ZMod (n ^ k)) ^ 2 := by rw [hk, ← pow_two, hk]
        _ = _ := hk
    refine ⟨hx2, hx3, ?_⟩
    intro h
    apply hx2
    intro k
    have hk := h k
    calc ((y p a c k : ℤ) : ZMod (n ^ k)) ^ 2
        = ((y p a c k : ℤ) : ZMod (n ^ k)) ^ 4 * ((y p a c k : ℤ) : ZMod (n ^ k)) := by
          rw [hk, pow_two]
      _ = ((y p a c k : ℤ) : ZMod (n ^ k)) ^ 5 := by ring
      _ = _ := hx5 k

lemma four_not_dvd (v : ℕ) : ¬ 4 ∣ v ^ 2 + 1 := by
  intro h
  have h0 : ((v ^ 2 + 1 : ℕ) : ZMod 4) = 0 := (ZMod.natCast_eq_zero_iff _ _).mpr h
  push_cast at h0
  have key : ∀ z : ZMod 4, z ^ 2 + 1 ≠ 0 := by decide
  exact key _ h0

lemma gcd_dvd_two (n K v : ℕ) (hn : 2 ≤ n)
    (hno : ∀ p : ℕ, p.Prime → p ∣ n → p % 4 ≠ 1) :
    Nat.gcd (n ^ K) (v ^ 2 + 1) ∣ 2 := by
  set g := Nat.gcd (n ^ K) (v ^ 2 + 1) with hg
  have hg1 : g ∣ n ^ K := Nat.gcd_dvd_left _ _
  have hg2 : g ∣ v ^ 2 + 1 := Nat.gcd_dvd_right _ _
  have hg0 : g ≠ 0 := by
    intro h; rw [h] at hg2; simp at hg2
  have hq : ∀ {q : ℕ}, q.Prime → q ∣ g → q = 2 := by
    intro q hq hqg
    haveI := Fact.mk hq
    have hqn : q ∣ n := hq.dvd_of_dvd_pow (dvd_trans hqg hg1)
    have h0 : ((v ^ 2 + 1 : ℕ) : ZMod q) = 0 :=
      (ZMod.natCast_eq_zero_iff _ _).mpr (dvd_trans hqg hg2)
    push_cast at h0
    have hsq : IsSquare (-1 : ZMod q) := ⟨(v : ZMod q), by linear_combination h0 * (-1)⟩
    have h3 := ZMod.exists_sq_eq_neg_one_iff.mp hsq
    have h1 := hno q hq hqn
    have h2 : 2 ∣ q := by omega
    exact ((Nat.prime_dvd_prime_iff_eq Nat.prime_two hq).mp h2).symm
  have hpow := Nat.eq_prime_pow_of_unique_prime_dvd hg0 hq
  set j := g.primeFactorsList.length
  have hj : j < 2 := by
    by_contra hj
    have : 4 ∣ g := by
      rw [hpow]; exact pow_dvd_pow 2 (by omega : 2 ≤ j)
    exact four_not_dvd v (dvd_trans this hg2)
  rw [hpow]
  interval_cases j <;> norm_num

lemma forward (n : ℕ) (hn : 2 ≤ n) (hno : ∀ p : ℕ, p.Prime → p ∣ n → p % 4 ≠ 1)
    (x : (k : ℕ) → ZMod (n ^ k)) (hx : IsNAdic n x) (hx5 : ∀ k : ℕ, x k ^ 5 = x k) :
    ∀ k : ℕ, x k ^ 3 = x k := by
  intro k
  haveI : NeZero n := ⟨by omega⟩
  set v : ℕ := (x (k + 1)).val with hv
  have hvk1 : ((v : ℕ) : ZMod (n ^ (k + 1))) = x (k + 1) := ZMod.natCast_zmod_val _
  have hvk : ((v : ℕ) : ZMod (n ^ k)) = x k := by
    rw [← hx k, ZMod.castHom_apply, hv, ZMod.natCast_val]
  -- n^(k+1) divides (v^2+1) * (v^3 - v) in ℤ
  have hdvd : ((n ^ (k + 1) : ℕ) : ℤ) ∣ ((v : ℤ) ^ 2 + 1) * ((v : ℤ) ^ 3 - v) := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    have e : (((v : ℤ) ^ 2 + 1) * ((v : ℤ) ^ 3 - v) : ℤ) = (v : ℤ) ^ 5 - v := by ring
    rw [e]; push_cast
    rw [hvk1, hx5 (k + 1), sub_self]
  obtain ⟨N', S', hco, hN, hS⟩ := Nat.exists_coprime (n ^ (k + 1)) (v ^ 2 + 1)
  set g := Nat.gcd (n ^ (k + 1)) (v ^ 2 + 1) with hg
  have hg2 : g ∣ 2 := gcd_dvd_two n (k + 1) v hn hno
  have hg0 : (g : ℤ) ≠ 0 := by
    intro h
    have : g = 0 := by exact_mod_cast h
    rw [this] at hg2; omega
  have hSZ : ((v : ℤ) ^ 2 + 1) = (S' : ℤ) * g := by exact_mod_cast hS
  have hNZ : ((n ^ (k + 1) : ℕ) : ℤ) = (N' : ℤ) * g := by exact_mod_cast hN
  have hN'T : (N' : ℤ) ∣ (v : ℤ) ^ 3 - v := by
    have h1 : (N' : ℤ) * g ∣ ((S' : ℤ) * ((v : ℤ) ^ 3 - v)) * g := by
      rw [← hNZ]
      have e : ((S' : ℤ) * ((v : ℤ) ^ 3 - v)) * g = ((v : ℤ) ^ 2 + 1) * ((v : ℤ) ^ 3 - v) := by
        rw [hSZ]; ring
      rw [e]; exact hdvd
    have h2 := (mul_dvd_mul_iff_right hg0).mp h1
    exact (Nat.isCoprime_iff_coprime.mpr hco).dvd_of_dvd_mul_left h2
  have h2T : ((n ^ (k + 1) : ℕ) : ℤ) ∣ 2 * ((v : ℤ) ^ 3 - v) := by
    rw [hNZ, mul_comm (N' : ℤ)]
    exact mul_dvd_mul (Int.natCast_dvd_natCast.mpr hg2) hN'T
  have hT : ((n ^ k : ℕ) : ℤ) ∣ (v : ℤ) ^ 3 - v := by
    by_cases h2n : 2 ∣ n
    · obtain ⟨n', rfl⟩ := h2n
      have e : (((2 * n') ^ (k + 1) : ℕ) : ℤ) = 2 * ((((2 * n') ^ k : ℕ) : ℤ) * n') := by
        push_cast; ring
      rw [e] at h2T
      exact dvd_trans (Dvd.intro _ rfl) ((mul_dvd_mul_iff_left (by norm_num)).mp h2T)
    · have hc2 : Nat.Coprime (n ^ (k + 1)) 2 :=
        Nat.Coprime.pow_left _ ((Nat.Prime.coprime_iff_not_dvd Nat.prime_two).mpr h2n).symm
      have h := (Nat.isCoprime_iff_coprime.mpr hc2).dvd_of_dvd_mul_left h2T
      refine dvd_trans ?_ h
      exact Int.natCast_dvd_natCast.mpr (pow_dvd_pow n (Nat.le_succ k))
  have hz : (((v : ℤ) ^ 3 - v : ℤ) : ZMod (n ^ k)) = 0 :=
    (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr hT
  push_cast at hz
  rw [hvk] at hz
  exact sub_eq_zero.mp hz

end OMA.P333828

theorem OMA.solution : type_of% @OMA.S_oeis_a333828.main := by
  intro n hn
  constructor
  · rintro ⟨x, hx, hx5, -, hx3, -⟩
    by_contra hno
    apply hx3
    refine OMA.P333828.forward n hn ?_ x hx hx5
    intro p hp hpn h4
    exact hno ⟨p, hp, hpn, h4⟩
  · rintro ⟨p, hp, hpn, hp4⟩
    exact OMA.P333828.backward n hn p hp hpn hp4
