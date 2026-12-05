import OMAReductions.R_Kurepa_kurepa_conjecture_variants_gcd_R1

-- Step Kurepa.kurepa_conjecture.variants.gcd.R1.H1: hypothesis H1 of reduction Kurepa.kurepa_conjecture.variants.gcd.R1
-- Credit: @circular-reference-101
-- H1 := ∀ n : ℕ, 2 < n → n ≤ 50000 → left_factorial n % n ≠ 0

open Finset Nat

def OMA.comb (x y : ℕ × ℕ) : ℕ × ℕ := (x.1 * y.1, x.2 + x.1 * y.2)

def OMA.bs : ℕ → ℕ → ℕ × ℕ
  | 0, a => (a + 1, 1)
  | d + 1, a => OMA.comb (OMA.bs d a) (OMA.bs d (a + 2 ^ d))

def OMA.allB (f : ℕ → Bool) : ℕ → ℕ → Bool
  | 0, a => f a
  | d + 1, a => OMA.allB f d a && OMA.allB f d (a + 2 ^ d)

def OMA.good (S m : ℕ) : Bool :=
  decide (m = 0) || !(Nat.beq (S % (2 * m + 1)) 0) ||
    !(OMA.allB (fun d => !(decide (2 ≤ d) && decide (d < 2 * m + 1) && Nat.beq ((2 * m + 1) % d) 0)) 8 0)

def OMA.run (S : ℕ) : Bool :=
  match S with
  | 0 => false
  | t + 1 => OMA.allB (OMA.good (t + 1)) 15 0

theorem OMA.bs_spec (d a : ℕ) :
    OMA.bs d a = (∏ i ∈ range (2 ^ d), (a + i + 1),
      ∑ j ∈ range (2 ^ d), ∏ i ∈ range j, (a + i + 1)) := by
  induction d generalizing a with
  | zero => simp [OMA.bs]
  | succ d ih =>
    have h2 : 2 ^ (d + 1) = 2 ^ d + 2 ^ d := by rw [pow_succ]; omega
    rw [OMA.bs, ih, ih, h2]
    unfold OMA.comb
    refine Prod.ext ?_ ?_
    · simp only [prod_range_add, Nat.add_assoc]
    · simp only [sum_range_add, prod_range_add, mul_sum, Nat.add_assoc]

theorem OMA.allB_intro (f : ℕ → Bool) (d a : ℕ)
    (h : ∀ x, a ≤ x → x < a + 2 ^ d → f x = true) : OMA.allB f d a = true := by
  induction d generalizing a with
  | zero => exact h a le_rfl (by simp)
  | succ d ih =>
    have e : 2 ^ (d + 1) = 2 ^ d + 2 ^ d := by rw [pow_succ]; omega
    rw [OMA.allB, Bool.and_eq_true]
    exact ⟨ih a fun x h1 h2 => h x h1 (by omega), ih _ fun x h1 h2 => h x (by omega) (by omega)⟩

theorem OMA.allB_spec (f : ℕ → Bool) (d a : ℕ) (h : OMA.allB f d a = true) :
    ∀ x, a ≤ x → x < a + 2 ^ d → f x = true := by
  induction d generalizing a with
  | zero =>
    intro x h1 h2
    have : x = a := by simp at h2; omega
    subst this
    exact h
  | succ d ih =>
    intro x h1 h2
    rw [OMA.allB, Bool.and_eq_true] at h
    have e : 2 ^ (d + 1) = 2 ^ d + 2 ^ d := by rw [pow_succ]; omega
    by_cases hx : x < a + 2 ^ d
    · exact ih a h.1 x h1 hx
    · exact ih _ h.2 x (by omega) (by omega)

set_option maxRecDepth 100000 in
theorem OMA.run_true : OMA.run (OMA.bs 16 0).2 = true := by
  decide +kernel

theorem OMA.key (p : ℕ) (hp : p.Prime) (hodd : p % 2 = 1) (hle : p < 65536) :
    ¬ p ∣ (OMA.bs 16 0).2 := by
  intro hdvd
  have h := OMA.run_true
  generalize hS : (OMA.bs 16 0).2 = S at h hdvd
  cases S with
  | zero => simp [OMA.run] at h
  | succ t =>
    simp only [OMA.run] at h
    have h15 : (2 : ℕ) ^ 15 = 32768 := by norm_num
    have h8 : (2 : ℕ) ^ 8 = 256 := by norm_num
    have hg := OMA.allB_spec _ _ _ h (p / 2) (Nat.zero_le _) (by omega)
    have hpm : 2 * (p / 2) + 1 = p := by omega
    have hp2 := hp.two_le
    have hm0 : p / 2 ≠ 0 := by omega
    have hmod : (t + 1) % p = 0 := Nat.mod_eq_zero_of_dvd hdvd
    unfold OMA.good at hg
    rw [hpm, hmod] at hg
    simp only [hm0, decide_false, Bool.false_or, Nat.beq, Bool.not_true] at hg
    have hall : OMA.allB (fun d => !(decide (2 ≤ d) && decide (d < p) && Nat.beq (p % d) 0)) 8 0 = true := by
      apply OMA.allB_intro
      intro d _ _
      cases hb : decide (2 ≤ d) && decide (d < p) && Nat.beq (p % d) 0 with
      | false => rfl
      | true =>
        exfalso
        rw [Bool.and_eq_true, Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq] at hb
        obtain ⟨⟨h2, hlt⟩, hz⟩ := hb
        have hz' : p % d = 0 := Nat.eq_of_beq_eq_true hz
        rcases hp.eq_one_or_self_of_dvd d (Nat.dvd_of_mod_eq_zero hz') with h | h <;> omega
    rw [hall] at hg
    simp at hg

theorem OMA.bs_lf (d : ℕ) : (OMA.bs d 0).2 = Kurepa.left_factorial (2 ^ d) := by
  rw [OMA.bs_spec]
  dsimp only
  unfold Kurepa.left_factorial
  refine sum_congr rfl fun j _ => ?_
  simp only [Nat.zero_add]
  exact prod_range_add_one_eq_factorial j

theorem OMA.solution : OMA.R_Kurepa_kurepa_conjecture_variants_gcd_R1.H1 := by
  intro n hn hle h0
  have transfer : ∀ d N : ℕ, 0 < d → d ≤ N → Kurepa.left_factorial d % d = 0 →
      d ∣ Kurepa.left_factorial N := by
    intro d N h hdN hd
    unfold Kurepa.left_factorial at hd ⊢
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hdN
    rw [sum_range_add]
    refine Nat.dvd_add (Nat.dvd_of_mod_eq_zero hd) (Finset.dvd_sum fun i _ => ?_)
    exact Nat.dvd_factorial h (by omega)
  have hn0 : n ∣ Kurepa.left_factorial n := Nat.dvd_of_mod_eq_zero h0
  have down : ∀ d, d ∣ n → 0 < d → Kurepa.left_factorial d % d = 0 := by
    intro d hdn hd
    have hdle : d ≤ n := Nat.le_of_dvd (by omega) hdn
    have h1 : d ∣ Kurepa.left_factorial n := dvd_trans hdn hn0
    unfold Kurepa.left_factorial at h1 ⊢
    obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le hdle
    rw [hk, sum_range_add] at h1
    have h2 : d ∣ ∑ x ∈ range k, (d + x)! :=
      Finset.dvd_sum fun i _ => Nat.dvd_factorial hd (by omega)
    exact Nat.mod_eq_zero_of_dvd ((Nat.dvd_add_left h2).1 h1)
  have cases4 : 4 ∣ n ∨ ∃ p, p.Prime ∧ p % 2 = 1 ∧ p ∣ n := by
    by_cases h : ∃ p, p.Prime ∧ p % 2 = 1 ∧ p ∣ n
    · exact Or.inr h
    left
    have hall : ∀ q ∈ n.primeFactorsList, q = 2 := by
      intro q hq
      have hqp := Nat.prime_of_mem_primeFactorsList hq
      rcases hqp.eq_two_or_odd with h2 | h2
      · exact h2
      · exact absurd ⟨q, hqp, h2, Nat.dvd_of_mem_primeFactorsList hq⟩ h
    have hpow := Nat.eq_prime_pow_of_unique_prime_dvd (n := n) (p := 2) (by omega)
      (fun {d} hd hdn => hall d ((Nat.mem_primeFactorsList (by omega)).2 ⟨hd, hdn⟩))
    have hlen : 2 ≤ n.primeFactorsList.length := by
      by_contra hc
      have : 2 ^ n.primeFactorsList.length ≤ 2 ^ 1 := Nat.pow_le_pow_right (by omega) (by omega)
      omega
    have : 2 ^ 2 ∣ 2 ^ n.primeFactorsList.length := pow_dvd_pow 2 hlen
    rw [← hpow] at this
    simpa using this
  rcases cases4 with h4 | ⟨p, hp, hodd, hpn⟩
  · have := down 4 h4 (by omega)
    have e : Kurepa.left_factorial 4 = 10 := by
      simp [Kurepa.left_factorial, sum_range_succ, Nat.factorial]
    rw [e] at this
    omega
  · have hpl : p ≤ n := Nat.le_of_dvd (by omega) hpn
    have h16 : (65536 : ℕ) ≤ 2 ^ 16 := by norm_num
    have h1 := transfer p (2 ^ 16) hp.pos (by omega) (down p hpn hp.pos)
    rw [← OMA.bs_lf] at h1
    exact OMA.key p hp hodd (by omega) h1
