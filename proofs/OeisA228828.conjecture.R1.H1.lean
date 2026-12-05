import OMAReductions.R_OeisA228828_conjecture_R1
-- One term of A228828 lies in (299000, 299994]: m = 299911, since pi(299911) = 25990 and
-- 299911^2 + 25990 = 89946633911 is prime.
--
-- pi(299911) is counted by the kernel with an exact primality test (one gcd against a
-- factorial per number, `isP_iff`); the 11-digit prime is certified by the Lucas test with
-- base 14 and 89946633910 = 2 * 5 * 7 * 7 * 73 * 1451 * 1733.

namespace A228828Wit

def force {α : Sort u} (n : ℕ) (k : ℕ → α) : α :=
  Nat.rec (motive := fun _ => α) (k 0) (fun m _ => k (m+1)) n

theorem force_eq {α : Sort u} (n : ℕ) (k : ℕ → α) : force n k = k n := by
  cases n <;> rfl

def fct : ℕ → ℕ
  | 0 => 1
  | n+1 => (n+1) * fct n

theorem dvd_fct : ∀ (m q : ℕ), 0 < q → q ≤ m → q ∣ fct m
  | 0, q, h0, h => by omega
  | m+1, q, h0, h => by
    rcases Nat.lt_or_ge q (m+1) with h1 | h1
    · exact Dvd.dvd.mul_left (dvd_fct m q h0 (by omega)) _
    · have : q = m+1 := by omega
      subst this
      exact Dvd.intro _ rfl

theorem le_of_prime_dvd_fct : ∀ (m q : ℕ), q.Prime → q ∣ fct m → q ≤ m
  | 0, q, hq, h => by
    have := Nat.le_of_dvd Nat.one_pos h
    have := hq.two_le
    omega
  | m+1, q, hq, h => by
    rcases (Nat.Prime.dvd_mul hq).mp h with h1 | h1
    · exact Nat.le_of_dvd (Nat.succ_pos m) h1
    · exact (le_of_prime_dvd_fct m q hq h1).trans (Nat.le_succ m)

theorem prime_of_gcd (p B : ℕ) (h1 : 1 < p) (h2 : p < B*B) (h3 : Nat.gcd p (fct (B-1)) = 1) :
    p.Prime := by
  by_contra hnp
  have hq : (p.minFac).Prime := Nat.minFac_prime (by omega)
  have hsq : p.minFac * p.minFac ≤ p := by
    have := Nat.minFac_sq_le_self (by omega : 0 < p) hnp
    nlinarith [this]
  have hlt : p.minFac < B := by
    by_contra hge
    have : B * B ≤ p.minFac * p.minFac := Nat.mul_le_mul (by omega) (by omega)
    omega
  have hd : p.minFac ∣ Nat.gcd p (fct (B-1)) :=
    Nat.dvd_gcd (Nat.minFac_dvd p) (dvd_fct _ _ hq.pos (by omega))
  rw [h3] at hd
  exact hq.one_lt.ne' (Nat.dvd_one.mp hd)

theorem blt_iff (a b : ℕ) : Nat.blt a b = true ↔ a < b := by
  rw [Nat.blt_eq]

theorem beq_iff (a b : ℕ) : Nat.beq a b = true ↔ a = b :=
  ⟨Nat.eq_of_beq_eq_true, fun h => by subst h; exact Nat.beq_refl a⟩

def g (k j : ℕ) : Bool := Nat.beq (Nat.gcd k (fct j)) 1

theorem tier (k B : ℕ) (h1 : 1 < k) (hB : B ≤ k) (h : k < B*B) :
    g k (B-1) = true ↔ k.Prime := by
  unfold g
  rw [beq_iff]
  constructor
  · exact prime_of_gcd k B h1 h
  · intro hk
    apply (Nat.Prime.coprime_iff_not_dvd hk).mpr
    intro hd
    have := le_of_prime_dvd_fct _ _ hk hd
    omega

def isP (k : ℕ) : Bool :=
  bif Nat.blt k 3 then Nat.beq k 2
  else bif Nat.blt k 9 then g k 2
  else bif Nat.blt k 81 then g k 8
  else bif Nat.blt k 5041 then g k 70
  else g k 5040

theorem blt_false {a b : ℕ} (h : ¬ a < b) : Nat.blt a b = false := by
  cases e : Nat.blt a b with
  | false => rfl
  | true => exact absurd ((blt_iff a b).mp e) h

theorem isP_iff (k : ℕ) (hk : k < 25000000) : isP k = true ↔ k.Prime := by
  unfold isP
  by_cases h3 : k < 3
  · rw [(blt_iff _ _).mpr h3, cond_true, beq_iff]
    constructor
    · rintro rfl; exact Nat.prime_two
    · intro hp; have := hp.two_le; omega
  rw [blt_false h3, cond_false]
  by_cases h9 : k < 9
  · rw [(blt_iff _ _).mpr h9, cond_true]
    exact tier k 3 (by omega) (by omega) (by omega)
  rw [blt_false h9, cond_false]
  by_cases h81 : k < 81
  · rw [(blt_iff _ _).mpr h81, cond_true]
    exact tier k 9 (by omega) (by omega) (by omega)
  rw [blt_false h81, cond_false]
  by_cases h5041 : k < 5041
  · rw [(blt_iff _ _).mpr h5041, cond_true]
    exact tier k 71 (by omega) (by omega) (by omega)
  rw [blt_false h5041, cond_false]
  exact tier k 5041 (by omega) (by omega) (by omega)

def cntP : ℕ → ℕ → ℕ → ℕ
  | 0, _, acc => acc
  | f+1, k, acc =>
    force (bif isP k then acc+1 else acc) fun c => force (k+1) fun k' => cntP f k' c

theorem cntP_spec : ∀ (f k acc : ℕ), k + f ≤ 25000000 → acc = Nat.count Nat.Prime k →
    cntP f k acc = Nat.count Nat.Prime (k+f)
  | 0, k, acc, _, h => h
  | f+1, k, acc, hb, h => by
    simp only [cntP, force_eq]
    have e : k + (f+1) = k + 1 + f := by omega
    rw [e]
    apply cntP_spec f (k+1) _ (by omega)
    rw [Nat.count_succ, ← h]
    by_cases hp : k.Prime
    · rw [(isP_iff k (by omega)).mpr hp, cond_true, if_pos hp]
    · have : isP k = false := by
        cases e2 : isP k with
        | false => rfl
        | true => exact absurd ((isP_iff k (by omega)).mp e2) hp
      rw [this, cond_false, if_neg hp, Nat.add_zero]

set_option maxRecDepth 10000000 in
theorem c1 : Nat.beq (cntP 100000 0 0) 9592 = true := by decide +kernel
set_option maxRecDepth 10000000 in
theorem c2 : Nat.beq (cntP 100000 100000 9592) 17984 = true := by decide +kernel
set_option maxRecDepth 10000000 in
theorem c3 : Nat.beq (cntP 99912 200000 17984) 25990 = true := by decide +kernel

theorem pi_val : Nat.primeCounting 299911 = 25990 := by
  have h1 : Nat.count Nat.Prime 100000 = 9592 := by
    rw [← (beq_iff _ _).mp c1]
    exact (cntP_spec 100000 0 0 (by norm_num) (by simp)).symm
  have h2 : Nat.count Nat.Prime 200000 = 17984 := by
    rw [← (beq_iff _ _).mp c2]
    exact (cntP_spec 100000 100000 9592 (by norm_num) h1.symm).symm
  have h3 : Nat.count Nat.Prime 299912 = 25990 := by
    rw [← (beq_iff _ _).mp c3]
    exact (cntP_spec 99912 200000 17984 (by norm_num) h2.symm).symm
  exact h3

def mpow (a p : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 1
  | f+1, e =>
    bif Nat.beq e 0 then 1
    else bif Nat.beq (e % 2) 1 then mpow a p f (e/2) * mpow a p f (e/2) % p * a % p
    else mpow a p f (e/2) * mpow a p f (e/2) % p

theorem mpow_spec (a p : ℕ) (hp : 1 < p) : ∀ (f e : ℕ), e < 2^f → mpow a p f e = a^e % p
  | 0, e, h => by
    have : e = 0 := by simpa using h
    subst this
    simp [mpow, Nat.mod_eq_of_lt hp]
  | f+1, e, h => by
    unfold mpow
    cases h0 : Nat.beq e 0 with
    | true =>
      have : e = 0 := (beq_iff _ _).mp h0
      subst this
      simp [Nat.mod_eq_of_lt hp]
    | false =>
      have ih := mpow_spec a p hp f (e/2) (by rw [pow_succ] at h; omega)
      rw [cond_false, ih]
      cases h1 : Nat.beq (e % 2) 1 with
      | true =>
        have hodd : e % 2 = 1 := (beq_iff _ _).mp h1
        have he : e = e/2 + e/2 + 1 := by omega
        rw [cond_true]
        conv_rhs => rw [he, pow_succ, pow_add]
        simp [Nat.mul_mod, Nat.mod_mod]
      | false =>
        have hev : e % 2 ≠ 1 := fun hh => by
          rw [(beq_iff _ _).mpr hh] at h1; exact Bool.noConfusion h1
        have he : e = e/2 + e/2 := by omega
        rw [cond_false]
        conv_rhs => rw [he, pow_add]
        simp [Nat.mul_mod, Nat.mod_mod]

def chk (p a : ℕ) (L : List ℕ) : Bool :=
  Nat.blt 1 p && (Nat.blt p (2^200) && (Nat.beq (L.prod) (p-1) &&
    (L.all (fun q => Nat.blt q 25000000 && isP q) && (Nat.beq (mpow a p 200 (p-1)) 1 &&
      L.all (fun q => !(Nat.beq (mpow a p 200 ((p-1)/q)) 1))))))

theorem of_chk {p a : ℕ} {L : List ℕ} (h : chk p a L = true) : p.Prime := by
  unfold chk at h
  simp only [Bool.and_eq_true, blt_iff, beq_iff, List.all_eq_true, Bool.not_eq_true'] at h
  obtain ⟨h1, h200, hprod, hsmall, hpow, hne⟩ := h
  have hlt : p - 1 < 2^200 := by omega
  apply lucas_primality p (a : ZMod p)
  · rw [mpow_spec a p h1 200 _ hlt] at hpow
    have : ((a^(p-1) : ℕ) : ZMod p) = ((1 : ℕ) : ZMod p) := by
      rw [ZMod.natCast_eq_natCast_iff, Nat.ModEq, hpow, Nat.mod_eq_of_lt h1]
    simpa using this
  · intro q hq hqd
    have hqL : q ∈ L := by
      rw [← hprod] at hqd
      obtain ⟨r, hr, hqr⟩ := (Prime.dvd_prod_iff hq.prime).mp hqd
      have hrp : r.Prime := (isP_iff r (hsmall r hr).1).mp (hsmall r hr).2
      rw [(Nat.prime_dvd_prime_iff_eq hq hrp).mp hqr]
      exact hr
    have hq' := hne q hqL
    have hlt' : (p-1)/q < 2^200 := lt_of_le_of_lt (Nat.div_le_self _ _) hlt
    rw [mpow_spec a p h1 200 _ hlt'] at hq'
    intro hcon
    have h2 : ((a^((p-1)/q) : ℕ) : ZMod p) = ((1 : ℕ) : ZMod p) := by simpa using hcon
    rw [ZMod.natCast_eq_natCast_iff, Nat.ModEq, Nat.mod_eq_of_lt h1] at h2
    rw [(beq_iff _ _).mpr h2] at hq'
    exact Bool.noConfusion hq'

theorem big : chk 89946633911 14 [2, 5, 7, 7, 73, 1451, 1733] = true := by decide +kernel

theorem good : (299911 ^ 2 + Nat.primeCounting 299911).Prime := by
  have e : 299911 ^ 2 + 25990 = 89946633911 := by norm_num
  rw [pi_val, e]
  exact of_chk big

end A228828Wit

open A228828Wit in
theorem OMA.solution : OMA.R_OeisA228828_conjecture_R1.H1 := by
  intro M hM
  refine ⟨@Nat.count (fun n => (n ^ 2 + Nat.primeCounting n).Prime) (Classical.decPred _) 299911, ?_⟩
  have e : OeisA228828.a (@Nat.count (fun n => (n ^ 2 + Nat.primeCounting n).Prime)
      (Classical.decPred _) 299911) = 299911 := by
    unfold OeisA228828.a
    exact @Nat.nth_count (fun n => (n ^ 2 + Nat.primeCounting n).Prime) (Classical.decPred _)
      299911 good
  rw [e]
  omega
