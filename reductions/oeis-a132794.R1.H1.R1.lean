import OMAReductions.R_oeis_a132794_R1
import Mathlib.NumberTheory.FactorisationProperties
import Mathlib.Data.Nat.Factorization.Induction

/-! Odd solutions of the divisor-sum and totient equation in OEIS A132794.
A divisor of φ(n) supplies a lower bound for σ(φ(n))/φ(n). Meanwhile
σ(n)φ(n) ≤ n² bounds the right side of the equation. -/

namespace OMA.R_oeis_a132794_R1_H1_R1

open OMA.S_oeis_a132794
open OMA.R_oeis_a132794_R1 (sig_eq)

private lemma sig_mul {a b : ℕ} (hc : a.Coprime b) : sig (a*b) = sig a * sig b := by
  simp only [sig_eq, ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime hc]

private lemma sig_prime {p : ℕ} (hp : p.Prime) : sig p = p+1 := by
  simpa [sig_eq, Finset.sum_range_succ, add_comm] using
    ArithmeticFunction.sigma_one_apply_prime_pow (i := 1) hp

theorem sigma_totient_bound (n : ℕ) : sig n * n.totient ≤ n^2 := by
  induction n using Nat.recOnPrimeCoprime with
  | zero => simp [sig]
  | prime_pow p e hp =>
    cases e with
    | zero => simp [sig]
    | succ k =>
      have hgeo := geom_sum_mul_add (p-1) (k+2)
      rw [Nat.sub_add_cancel hp.one_lt.le] at hgeo
      rw [sig_eq, ArithmeticFunction.sigma_one_apply_prime_pow hp, Nat.totient_prime_pow_succ hp]
      have hm := Nat.mul_le_mul_right (p^k) (show (∑ i ∈ Finset.range (k+2), p^i)*(p-1) ≤ p^(k+2) by omega)
      change (∑ i ∈ Finset.range (k+2), p^i)*(p^k*(p-1)) ≤ (p^(k+1))^2
      calc
        _ = ((∑ i ∈ Finset.range (k+2), p^i)*(p-1))*p^k := by ring
        _ ≤ p^(k+2)*p^k := hm
        _ = _ := by ring
  | coprime a b _ _ hc ha hb =>
    rw [sig_mul hc, Nat.totient_mul hc, mul_pow]
    calc
      _ = (sig a*a.totient)*(sig b*b.totient) := by ring
      _ ≤ _ := Nat.mul_le_mul ha hb

private lemma sigma_bound {n a b : ℕ} (hn : 0 < n) (hf : a*n ≤ b*n.totient) :
    a*sig n ≤ b*n := by
  apply Nat.le_of_mul_le_mul_right (c := n) _ hn
  calc
    _ = (a*n)*sig n := by ring
    _ ≤ (b*n.totient)*sig n := Nat.mul_le_mul_right _ hf
    _ = b*(sig n*n.totient) := by ring
    _ ≤ b*n^2 := Nat.mul_le_mul_left _ (sigma_totient_bound n)
    _ = _ := by ring

private lemma sig_divisor {d m : ℕ} (hm : 0 < m) (hd : d ∣ m) :
    sig d*m ≤ d*sig m := by
  have hd0 : 0 < d := Nat.pos_of_dvd_of_pos hd hm
  have h := Nat.abundancyIndex_le_of_dvd hm.ne' hd
  change (sig d : ℚ)/d ≤ (sig m : ℚ)/m at h
  have h' := (div_le_div_iff₀ (by exact_mod_cast hd0) (by exact_mod_cast hm)).mp h
  exact_mod_cast (show (sig d : ℚ)*m ≤ d*sig m by linarith)

private lemma phi_half {s : ℕ} (he : 2 ∣ s) : 2*s.totient ≤ s := by
  induction s using Nat.strong_induction_on with
  | h s ih =>
    rcases he with ⟨k,rfl⟩
    by_cases hk : k = 0
    · simp [hk]
    · rcases Nat.even_or_odd k with h | h
      · rw [Nat.totient_two_mul_of_even h]
        have := ih k (by omega) h.two_dvd
        omega
      · rw [Nat.totient_two_mul_of_odd h]
        have := k.totient_le
        omega

private lemma necessary {n : ℕ} (h : T n) :
    sig n.totient ≤ n.totient + (sig n-n) ∧
    (2 ∣ sig n-n-1 → 2*sig n.totient ≤ 2*n.totient + (sig n-n) + 1) := by
  obtain ⟨hs,he⟩ := h
  have hphi := (sig n-n-1).totient_le
  constructor
  · omega
  · intro hev
    have := phi_half hev
    omega

private lemma prime_ratio {p r : ℕ} (hp : p.Prime) (hr : 2 ≤ r) (hrp : r ≤ p) (a : ℕ) :
    (r-1)*p^(a+1) ≤ r*(p^(a+1)).totient := by
  rw [Nat.totient_prime_pow_succ hp, pow_succ]
  have hr1 : r-1+1 = r := by omega
  have hp1 : p-1+1 = p := by omega
  have hlin : (r-1)*p ≤ r*(p-1) := by nlinarith
  calc
    _ = p^a*((r-1)*p) := by ring
    _ ≤ p^a*(r*(p-1)) := Nat.mul_le_mul_left _ hlin
    _ = _ := by ring

private lemma ratio_mul {a b n e f m : ℕ} (h : a*n ≤ b*n.totient)
    (h' : e*m ≤ f*m.totient) (hc : n.Coprime m) :
    (a*e)*(n*m) ≤ (b*f)*(n*m).totient := by
  rw [Nat.totient_mul hc]
  simpa only [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm] using Nat.mul_le_mul h h'

private lemma two_pred {p : ℕ} (hp : p.Prime) (ho : p ≠ 2) : 2 ∣ p-1 := by
  have h := hp.eq_two_or_odd.resolve_left ho
  omega

private lemma totient_factor {p : ℕ} (hp : p.Prime) (a : ℕ) : p-1 ∣ (p^(a+1)).totient := by
  rw [Nat.totient_prime_pow_succ hp]
  exact dvd_mul_left _ _

private lemma totient_factor_sq {p : ℕ} (hp : p.Prime) (a : ℕ) :
    p*(p-1) ∣ (p^(a+2)).totient := by
  rw [Nat.totient_prime_pow_succ hp, pow_succ]
  exact ⟨p^a, by ring⟩

/-- Numerically necessary conditions for a solution n≥300 at a specified
lower bound a/b for φ(n)/n. The divisor d of φ(n) has σ(d)=e.
The coefficient c is 2 if the argument of the second totient is even. -/
private def Compatible (a b d e c : ℕ) : Prop :=
  ∃ n m s u : ℕ, 300 ≤ n ∧ n+1 < s ∧ a*n ≤ b*m ∧ a*s ≤ b*n ∧
    e*m ≤ d*u ∧ c*u+n ≤ c*m+s+(c-1)

private lemma compatible {n a b d e c : ℕ} (hn : 300 ≤ n) (h : T n)
    (hr : a*n ≤ b*n.totient) (hd : d ∣ n.totient) (he : sig d = e)
    (hc : c = 1 ∨ (c = 2 ∧ 2 ∣ sig n-n-1)) : Compatible a b d e c := by
  have hm : 0 < n.totient := Nat.totient_pos.mpr (by omega)
  have hdvd := sig_divisor hm hd
  rw [he] at hdvd
  have ht := h.1
  have hh := necessary h
  refine ⟨n,n.totient,sig n,sig n.totient,hn,ht,hr,sigma_bound (by omega) hr,hdvd,?_⟩
  rcases hc with rfl | ⟨rfl,hpar⟩
  · omega
  · have := hh.2 hpar
    omega

private lemma small : ∀ n : Fin 300, Odd n.val → ¬ T n.val := by
  unfold T sig
  decide +kernel

private lemma prime_power {p : ℕ} (hp : p.Prime) (ho : p ≠ 2) (a : ℕ)
    (hn : 300 ≤ p^(a+1)) : ¬ T (p^(a+1)) := by
  intro h
  have h2 := hp.two_le
  by_cases he : p = 3
  · subst p
    cases a with
    | zero => norm_num at hn
    | succ k =>
      have hd : 6 ∣ (3^(k+2)).totient := totient_factor_sq hp k
      have := compatible hn h (prime_ratio hp (r := 3) (by decide) (by decide) _) hd
        (by decide : sig 6 = 12) (Or.inl rfl)
      unfold Compatible at this
      omega
  · have h4 : p ≠ 4 := by rintro rfl; norm_num at hp
    have hr := prime_ratio hp (r := 5) (by decide) (by omega) a
    have hd := (two_pred hp ho).trans (totient_factor hp a)
    have := compatible hn h hr hd (by decide : sig 2 = 3) (Or.inl rfl)
    unfold Compatible at this
    omega

private lemma even_argument {p q a b : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hpo : p ≠ 2) (hqo : q ≠ 2) (hpq : p ≠ q) (he : a=0 ∨ b=0)
    (h : T (p^(a+1)*q^(b+1))) : 2 ∣ sig (p^(a+1)*q^(b+1)) - p^(a+1)*q^(b+1) - 1 := by
  have hop : Odd (p^(a+1)) := (Nat.odd_iff.mpr (hp.eq_two_or_odd.resolve_left hpo)).pow
  have hoq : Odd (q^(b+1)) := (Nat.odd_iff.mpr (hq.eq_two_or_odd.resolve_left hqo)).pow
  have hon := (hop.mul hoq)
  have hs := h.1
  have hsig : 2 ∣ sig (p^(a+1)*q^(b+1)) := by
    rw [sig_mul (((Nat.coprime_primes hp hq).2 hpq).pow _ _)]
    rcases he with rfl | rfl
    · simp only [zero_add, pow_one, sig_prime hp]
      exact dvd_mul_of_dvd_left (by have := hp.eq_two_or_odd.resolve_left hpo; omega) _
    · simp only [zero_add, pow_one, sig_prime hq]
      exact dvd_mul_of_dvd_right (by have := hq.eq_two_or_odd.resolve_left hqo; omega) _
  rw [Nat.odd_iff] at hon
  omega

theorem two_prime_powers {p q : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hpo : p ≠ 2) (hpq : p < q) (a b : ℕ) (hn : 300 ≤ p^(a+1)*q^(b+1)) :
    ¬ T (p^(a+1)*q^(b+1)) := by
  intro h
  have hp2 := hp.two_le
  have hqo : q ≠ 2 := by omega
  have hc := ((Nat.coprime_primes hp hq).2 hpq.ne).pow (a+1) (b+1)
  have dvd_pair {s t : ℕ} (hs : s ∣ (p^(a+1)).totient) (ht : t ∣ (q^(b+1)).totient) :
      s*t ∣ (p^(a+1)*q^(b+1)).totient := by rw [Nat.totient_mul hc]; exact Nat.mul_dvd_mul hs ht
  have h4 := dvd_pair ((two_pred hp hpo).trans (totient_factor hp a))
    ((two_pred hq hqo).trans (totient_factor hq b))
  have hp4 : p ≠ 4 := by rintro rfl; norm_num at hp
  have hq4 : q ≠ 4 := by rintro rfl; norm_num at hq
  have hq6 : q ≠ 6 := by rintro rfl; norm_num at hq
  by_cases hp3 : p = 3
  · subst p
    by_cases hq5 : q = 5
    · subst q
      have hr := ratio_mul (prime_ratio hp (r := 3) (by decide) (by decide) a)
        (prime_ratio hq (r := 5) (by decide) (by decide) b) hc
      by_cases hev : 2 ∣ sig (3^(a+1)*5^(b+1)) - 3^(a+1)*5^(b+1) - 1
      · have h8 := dvd_pair (totient_factor hp a) (totient_factor hq b)
        have := compatible hn h hr h8 (by decide : sig 8 = 15) (Or.inr ⟨rfl,hev⟩)
        unfold Compatible at this
        omega
      · have hab : a ≠ 0 ∧ b ≠ 0 := by
          constructor <;> intro hz
          · exact hev (even_argument hp hq hpo hqo hpq.ne (Or.inl hz) h)
          · exact hev (even_argument hp hq hpo hqo hpq.ne (Or.inr hz) h)
        obtain ⟨a,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hab.1
        obtain ⟨b,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hab.2
        have h120 := dvd_pair (totient_factor_sq hp a) (totient_factor_sq hq b)
        have := compatible hn h hr h120 (by decide : sig 120 = 360) (Or.inl rfl)
        unfold Compatible at this
        omega
    · have hq7 : 7 ≤ q := by omega
      have hr := ratio_mul (prime_ratio hp (r := 3) (by decide) (by decide) a)
        (prime_ratio hq (r := 7) (by decide) hq7 b) hc
      cases a with
      | zero =>
        have hev := even_argument hp hq hpo hqo hpq.ne (a := 0) (Or.inl rfl) h
        have := compatible hn h hr h4 (by decide : sig 4 = 7) (Or.inr ⟨rfl,hev⟩)
        unfold Compatible at this
        omega
      | succ k =>
        have h12 := dvd_pair (totient_factor_sq hp k) ((two_pred hq hqo).trans (totient_factor hq b))
        have := compatible hn h hr h12 (by decide : sig 12 = 28) (Or.inl rfl)
        unfold Compatible at this
        omega
  · have hr := ratio_mul (prime_ratio hp (r := 5) (by decide) (by omega) a)
      (prime_ratio hq (r := 7) (by decide) (by omega) b) hc
    have := compatible hn h hr h4 (by decide : sig 4 = 7) (Or.inl rfl)
    unfold Compatible at this
    omega

private lemma gap_48_105_48_2 : ¬ Compatible 48 105 48 124 2 := by
  unfold Compatible
  omega

private lemma gap_48_105_5040_1 : ¬ Compatible 48 105 5040 19344 1 := by
  unfold Compatible
  omega

private lemma gap_80_165_80_2 : ¬ Compatible 80 165 80 186 2 := by
  unfold Compatible
  omega

private lemma gap_80_165_1200_1 : ¬ Compatible 80 165 1200 3844 1 := by
  unfold Compatible
  omega

private lemma gap_96_195_96_2 : ¬ Compatible 96 195 96 252 2 := by
  unfold Compatible
  omega

private lemma gap_96_195_240_1 : ¬ Compatible 96 195 240 744 1 := by
  unfold Compatible
  omega

private lemma gap_128_255_128_2 : ¬ Compatible 128 255 128 255 2 := by
  unfold Compatible
  omega

private lemma gap_128_255_240_1 : ¬ Compatible 128 255 240 744 1 := by
  unfold Compatible
  omega

private lemma gap_144_285_144_2 : ¬ Compatible 144 285 144 403 2 := by
  unfold Compatible
  omega

private lemma gap_144_285_240_1 : ¬ Compatible 144 285 240 744 1 := by
  unfold Compatible
  omega

private lemma gap_176_345_176_2 : ¬ Compatible 176 345 176 372 2 := by
  unfold Compatible
  omega

private lemma gap_176_345_240_1 : ¬ Compatible 176 345 240 744 1 := by
  unfold Compatible
  omega

private lemma gap_224_435_16_2 : ¬ Compatible 224 435 16 31 2 := by
  unfold Compatible
  omega

private lemma gap_224_435_240_1 : ¬ Compatible 224 435 240 744 1 := by
  unfold Compatible
  omega

private lemma gap_120_231_24_2 : ¬ Compatible 120 231 24 60 2 := by
  unfold Compatible
  omega

private lemma gap_120_231_504_1 : ¬ Compatible 120 231 504 1560 1 := by
  unfold Compatible
  omega

private lemma gap_240_429_8_2 : ¬ Compatible 240 429 8 15 2 := by
  unfold Compatible
  omega

private lemma gap_240_429_24_1 : ¬ Compatible 240 429 24 60 1 := by
  unfold Compatible
  omega

private lemma gap_240_385_8_2 : ¬ Compatible 240 385 8 15 2 := by
  unfold Compatible
  omega

private lemma gap_240_385_80_1 : ¬ Compatible 240 385 80 186 1 := by
  unfold Compatible
  omega

private lemma gap_720_1001_8_2 : ¬ Compatible 720 1001 8 15 2 := by
  unfold Compatible
  omega

private lemma gap_720_1001_8_1 : ¬ Compatible 720 1001 8 15 1 := by
  unfold Compatible
  omega

private lemma odd_prime_ranges {p : ℕ} (hp : p.Prime) (h2 : p ≠ 2) :
    p=3 ∨ p=5 ∨ p=7 ∨ p=11 ∨ p=13 ∨ p=17 ∨ p=19 ∨ p=23 ∨ 29 ≤ p := by
  by_cases h : p < 29
  · have finite : ∀ z : Fin 29, z.val.Prime → z.val ≠ 2 →
        z.val=3 ∨ z.val=5 ∨ z.val=7 ∨ z.val=11 ∨ z.val=13 ∨ z.val=17 ∨ z.val=19 ∨ z.val=23 := by decide
    have hh : p=3 ∨ p=5 ∨ p=7 ∨ p=11 ∨ p=13 ∨ p=17 ∨ p=19 ∨ p=23 := finite ⟨p,h⟩ hp h2
    omega
  · omega

set_option maxRecDepth 12000 in
set_option maxHeartbeats 2500000 in
/-- An odd solution must have at least four distinct prime divisors. Here
we exclude all ordered triples, with arbitrary positive exponents. -/
theorem three_prime_powers {p q r : ℕ} (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (hpo : p ≠ 2) (hpq : p < q) (hqr : q < r) (a b c : ℕ)
    (hn : 300 ≤ p^(a+1)*q^(b+1)*r^(c+1)) : ¬ T (p^(a+1)*q^(b+1)*r^(c+1)) := by
  let n := p^(a+1)*q^(b+1)*r^(c+1)
  intro h
  change T n at h
  change 300 ≤ n at hn
  have hp2 := hp.two_le
  have hqo : q ≠ 2 := by omega
  have hro : r ≠ 2 := by omega
  have hc := ((Nat.coprime_primes hp hq).2 hpq.ne).pow (a+1) (b+1)
  have hc' : (p^(a+1)*q^(b+1)).Coprime (r^(c+1)) :=
    (((Nat.coprime_primes hp hr).2 (hpq.trans hqr).ne).pow _ _).mul_left
      (((Nat.coprime_primes hq hr).2 hqr.ne).pow _ _)
  have ratio (i j k : ℕ) (hi : 2 ≤ i) (hj : 2 ≤ j) (hk : 2 ≤ k)
      (hi' : i ≤ p) (hj' : j ≤ q) (hk' : k ≤ r) :
      ((i-1)*(j-1)*(k-1))*n ≤ (i*j*k)*n.totient :=
    ratio_mul (ratio_mul (prime_ratio hp hi hi' a) (prime_ratio hq hj hj' b) hc)
      (prime_ratio hr hk hk' c) hc'
  have dv {i j k : ℕ} (hi : i ∣ (p^(a+1)).totient) (hj : j ∣ (q^(b+1)).totient)
      (hk : k ∣ (r^(c+1)).totient) : i*j*k ∣ n.totient := by
    dsimp [n]
    rw [Nat.totient_mul hc', Nat.totient_mul hc]
    exact Nat.mul_dvd_mul (Nat.mul_dvd_mul hi hj) hk
  have fp := totient_factor hp a
  have fq := totient_factor hq b
  have fr := totient_factor hr c
  have tp := (two_pred hp hpo).trans fp
  have tq := (two_pred hq hqo).trans fq
  have tr := (two_pred hr hro).trans fr
  have op : Odd (p^(a+1)) := (Nat.odd_iff.mpr (hp.eq_two_or_odd.resolve_left hpo)).pow
  have oq : Odd (q^(b+1)) := (Nat.odd_iff.mpr (hq.eq_two_or_odd.resolve_left hqo)).pow
  have or' : Odd (r^(c+1)) := (Nat.odd_iff.mpr (hr.eq_two_or_odd.resolve_left hro)).pow
  have oddN : n % 2 = 1 := Nat.odd_iff.mp ((op.mul oq).mul or')
  have hs := h.1
  have sigN : sig n = sig (p^(a+1))*sig (q^(b+1))*sig (r^(c+1)) := by
    dsimp [n]; rw [sig_mul hc', sig_mul hc]
  have ea : a = 0 ∨ b = 0 ∨ c = 0 → 2 ∣ sig n - n - 1 := by
    intro hz
    have hd : 2 ∣ sig n := by
      rw [sigN]
      rcases hz with hz | hz | hz
      · rw [hz, zero_add, pow_one, sig_prime hp]
        exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (by have := hp.eq_two_or_odd.resolve_left hpo; omega) _) _
      · rw [hz, zero_add, pow_one, sig_prime hq]
        exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (by have := hq.eq_two_or_odd.resolve_left hqo; omega) _) _
      · rw [hz, zero_add, pow_one, sig_prime hr]
        exact dvd_mul_of_dvd_right (by have := hr.eq_two_or_odd.resolve_left hro; omega) _
    omega
  have extra {z e : ℕ} (hz : z.Prime) (he : e ≠ 0) : z*(z-1) ∣ (z^(e+1)).totient := by
    obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero he
    exact totient_factor_sq hz j
  have rp := odd_prime_ranges hp hpo
  have rq := odd_prime_ranges hq hqo
  have rr := odd_prime_ranges hr hro
  have dp (hh : ¬2 ∣ sig n-n-1) := extra hp (show a ≠ 0 from fun hz => hh (ea (Or.inl hz)))
  have dq (hh : ¬2 ∣ sig n-n-1) := extra hq (show b ≠ 0 from fun hz => hh (ea (Or.inr (Or.inl hz))))
  have dr (hh : ¬2 ∣ sig n-n-1) := extra hr (show c ≠ 0 from fun hz => hh (ea (Or.inr (Or.inr hz))))
  have exclude {u v D E F G : ℕ} (z : u*n ≤ v*n.totient) (de : D ∣ n.totient)
      (df : (¬2 ∣ sig n-n-1) → F ∣ n.totient) (se : sig D = E) (sf : sig F = G)
      (be : ¬ Compatible u v D E 2) (bf : ¬ Compatible u v F G 1) : False := by
    by_cases hv : 2 ∣ sig n-n-1
    · exact be (compatible hn h z de se (Or.inr ⟨rfl,hv⟩))
    · exact bf (compatible hn h z (df hv) sf (Or.inl rfl))
  by_cases h3 : p = 3
  · subst p
    by_cases h5 : q = 5
    · subst q
      by_cases h7 : r = 7
      · subst r
        exact exclude
          (ratio 3 5 7 (by decide) (by decide) (by decide) (by omega) (by omega) (by omega))
          (dv fp fq fr) (fun hv => dv (dp hv) (dq hv) (dr hv))
          (by decide +kernel : sig 48 = 124)
          (by decide +kernel : sig 5040 = 19344)
          gap_48_105_48_2 gap_48_105_5040_1
      by_cases h11 : r = 11
      · subst r
        exact exclude
          (ratio 3 5 11 (by decide) (by decide) (by decide) (by omega) (by omega) (by omega))
          (dv fp fq fr) (fun hv => dv (dp hv) (dq hv) fr)
          (by decide +kernel : sig 80 = 186)
          (by decide +kernel : sig 1200 = 3844)
          gap_80_165_80_2 gap_80_165_1200_1
      by_cases h13 : r = 13
      · subst r
        exact exclude
          (ratio 3 5 13 (by decide) (by decide) (by decide) (by omega) (by omega) (by omega))
          (dv fp fq fr) (fun hv => dv (dp hv) (dq hv) tr)
          (by decide +kernel : sig 96 = 252)
          (by decide +kernel : sig 240 = 744)
          gap_96_195_96_2 gap_96_195_240_1
      by_cases h17 : r = 17
      · subst r
        exact exclude
          (ratio 3 5 17 (by decide) (by decide) (by decide) (by omega) (by omega) (by omega))
          (dv fp fq fr) (fun hv => dv (dp hv) (dq hv) tr)
          (by decide +kernel : sig 128 = 255)
          (by decide +kernel : sig 240 = 744)
          gap_128_255_128_2 gap_128_255_240_1
      by_cases h19 : r = 19
      · subst r
        exact exclude
          (ratio 3 5 19 (by decide) (by decide) (by decide) (by omega) (by omega) (by omega))
          (dv fp fq fr) (fun hv => dv (dp hv) (dq hv) tr)
          (by decide +kernel : sig 144 = 403)
          (by decide +kernel : sig 240 = 744)
          gap_144_285_144_2 gap_144_285_240_1
      by_cases h23 : r = 23
      · subst r
        exact exclude
          (ratio 3 5 23 (by decide) (by decide) (by decide) (by omega) (by omega) (by omega))
          (dv fp fq fr) (fun hv => dv (dp hv) (dq hv) tr)
          (by decide +kernel : sig 176 = 372)
          (by decide +kernel : sig 240 = 744)
          gap_176_345_176_2 gap_176_345_240_1
      exact exclude
        (ratio 3 5 29 (by decide) (by decide) (by decide) (by omega) (by omega) (by omega))
        (dv fp fq tr) (fun hv => dv (dp hv) (dq hv) tr)
        (by decide +kernel : sig 16 = 31)
        (by decide +kernel : sig 240 = 744)
        gap_224_435_16_2 gap_224_435_240_1
    · by_cases h7 : q = 7
      · subst q
        exact exclude
          (ratio 3 7 11 (by decide) (by decide) (by decide) (by omega) (by omega) (by omega))
          (dv tp fq tr) (fun hv => dv (dp hv) (dq hv) tr)
          (by decide +kernel : sig 24 = 60)
          (by decide +kernel : sig 504 = 1560)
          gap_120_231_24_2 gap_120_231_504_1
      ·
        exact exclude
          (ratio 3 11 13 (by decide) (by decide) (by decide) (by omega) (by omega) (by omega))
          (dv tp tq tr) (fun hv => dv (dp hv) tq tr)
          (by decide +kernel : sig 8 = 15)
          (by decide +kernel : sig 24 = 60)
          gap_240_429_8_2 gap_240_429_24_1
  · by_cases h5 : p = 5
    · subst p
      exact exclude
        (ratio 5 7 11 (by decide) (by decide) (by decide) (by omega) (by omega) (by omega))
        (dv tp tq tr) (fun hv => dv (dp hv) tq tr)
        (by decide +kernel : sig 8 = 15)
        (by decide +kernel : sig 80 = 186)
        gap_240_385_8_2 gap_240_385_80_1
    ·
      exact exclude
        (ratio 7 11 13 (by decide) (by decide) (by decide) (by omega) (by omega) (by omega))
        (dv tp tq tr) (fun hv => dv tp tq tr)
        (by decide +kernel : sig 8 = 15)
        (by decide +kernel : sig 8 = 15)
        gap_720_1001_8_2 gap_720_1001_8_1

private lemma odd_factor {n p : ℕ} (hn : Odd n) (hp : p ∈ n.primeFactors) : p ≠ 2 := by
  rintro rfl
  exact hn.not_two_dvd_nat (Nat.dvd_of_mem_primeFactors hp)

private lemma factor_list {n k : ℕ} (hn : Odd n) (h0 : n ≠ 0) (hk : n.primeFactors.card = k) :
    ∃ (f : Fin k ↪o ℕ) (e : Fin k → ℕ),
      (∀ i, (f i).Prime ∧ f i ≠ 2) ∧ n = ∏ i, f i^(e i+1) := by
  let f := n.primeFactors.orderEmbOfFin hk
  have hmem (i : Fin k) : f i ∈ n.primeFactors := Finset.orderEmbOfFin_mem .. 
  refine ⟨f,fun i => n.factorization (f i) - 1,fun i => ⟨Nat.prime_of_mem_primeFactors (hmem i),odd_factor hn (hmem i)⟩,?_⟩
  have he (i : Fin k) : 0 < n.factorization (f i) :=
    (Nat.prime_of_mem_primeFactors (hmem i)).factorization_pos_of_dvd h0 (Nat.dvd_of_mem_primeFactors (hmem i))
  calc
    n = ∏ i : n.primeFactors, (i:ℕ)^n.factorization i := Nat.prod_primeFactors_coe_pow_factorization h0
    _ = ∏ i : Fin k, f i^n.factorization (f i) :=
      ((n.primeFactors.orderIsoOfFin hk).toEquiv.prod_comp (fun i : n.primeFactors => (i:ℕ)^n.factorization i)).symm
    _ = _ := Finset.prod_congr rfl (fun i _ => by rw [Nat.sub_add_cancel (he i)])

theorem four_prime_factors {n : ℕ} (ho : Odd n) (h : T n) : 4 ≤ n.primeFactors.card := by
  have hn : 300 ≤ n := by
    by_contra! hl
    exact small ⟨n,hl⟩ ho h
  have hcard : 0 < n.primeFactors.card := by
    by_contra! hz
    have := Nat.primeFactors_eq_empty.mp (Finset.card_eq_zero.mp (by omega : n.primeFactors.card=0))
    omega
  by_contra! hf
  rcases (by omega : n.primeFactors.card = 1 ∨ n.primeFactors.card = 2 ∨ n.primeFactors.card = 3) with hc | hc | hc
  · obtain ⟨f,e,hp,hprod⟩ := factor_list ho (by omega) hc
    rw [Fin.prod_univ_one] at hprod
    rw [hprod] at hn h
    exact prime_power (hp 0).1 (hp 0).2 (e 0) hn h
  · obtain ⟨f,e,hp,hprod⟩ := factor_list ho (by omega) hc
    rw [Fin.prod_univ_two] at hprod
    rw [hprod] at hn h
    exact two_prime_powers (hp 0).1 (hp 1).1 (hp 0).2 (f.strictMono (by decide : (0:Fin 2)<1)) _ _ hn h
  · obtain ⟨f,e,hp,hprod⟩ := factor_list ho (by omega) hc
    rw [Fin.prod_univ_three] at hprod
    rw [hprod] at hn h
    exact three_prime_powers (hp 0).1 (hp 1).1 (hp 2).1 (hp 0).2
      (f.strictMono (by decide : (0:Fin 3)<1)) (f.strictMono (by decide : (1:Fin 3)<2)) _ _ _ hn h

private lemma two_power_totient {n : ℕ} (ho : Odd n) : 2^n.primeFactors.card ∣ n.totient := by
  rw [Nat.totient_eq_div_primeFactors_mul]
  apply dvd_mul_of_dvd_right
  simpa using Finset.prod_dvd_prod_of_dvd (s := n.primeFactors) (fun _ => 2) (fun p => p-1)
    (fun p h => two_pred (Nat.prime_of_mem_primeFactors h) (odd_factor ho h))

/- The next three parity lemmas are from @IgorReszczynski, merged proof
   oeis-a227759.R1.H1.R1.H1 (85698e61000f). -/
open ArithmeticFunction

private lemma odd_geom (p : ℕ) (hp : Odd p) (e : ℕ) :
    Odd (∑ i ∈ Finset.range (e + 1), p ^ i) ↔ Even e := by
  induction e with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, Nat.odd_add, ih]
    have h1 : ¬ Even (p ^ (n + 1)) := by
      rw [Nat.not_even_iff_odd]; exact hp.pow
    simp only [h1, iff_false, Nat.even_add_one]

private lemma even_exp (k : ℕ) (hk : 0 < k) (h : Odd (sigma 1 k)) (p : ℕ) (hp : p.Prime)
    (hp2 : p ≠ 2) : Even (k.factorization p) := by
  by_cases hmem : p ∈ k.factorization.support
  · have hfac : sigma 1 k = k.factorization.prod (fun p e => sigma 1 (p ^ e)) :=
      (isMultiplicative_sigma (k := 1)).multiplicative_factorization _ hk.ne'
    have hd : sigma 1 (p ^ k.factorization p) ∣ sigma 1 k := by
      rw [hfac, Finsupp.prod]
      exact Finset.dvd_prod_of_mem _ hmem
    have ho := Odd.of_dvd_nat h hd
    rw [sigma_one_apply_prime_pow hp] at ho
    exact (odd_geom p (hp.odd_of_ne_two hp2) _).1 ho
  · have : k.factorization p = 0 := Finsupp.notMem_support_iff.1 hmem
    rw [this]; exact ⟨0, rfl⟩

private theorem sq_form : ∀ k : ℕ, 0 < k → Odd (ArithmeticFunction.sigma 1 k) →
    IsSquare k ∨ ∃ r : ℕ, k = 2 * r ^ 2 := by
  intro k hk h
  obtain ⟨a, b, ha, hb, hab, hsq⟩ := Nat.sq_mul_squarefree_of_pos hk
  have hsub : a.primeFactors ⊆ {2} := by
    intro p hpa
    rw [Finset.mem_singleton]
    by_contra hp2
    have hp : p.Prime := Nat.prime_of_mem_primeFactors hpa
    have hpd : p ∣ a := Nat.dvd_of_mem_primeFactors hpa
    have he := even_exp k hk h p hp hp2
    have hfa : k.factorization p = 2 * b.factorization p + a.factorization p := by
      rw [← hab, Nat.factorization_mul (by positivity) ha.ne', Nat.factorization_pow]
      simp
    have h1 : a.factorization p ≤ 1 :=
      (Nat.squarefree_iff_factorization_le_one ha.ne').1 hsq p
    have h2 : 0 < a.factorization p := hp.factorization_pos_of_dvd ha.ne' hpd
    obtain ⟨t, ht⟩ := he
    omega
  rcases Finset.subset_singleton_iff.1 hsub with h0 | h0
  · have : a = 1 := by
      rw [← Nat.prod_primeFactors_of_squarefree hsq, h0]; simp
    left
    exact ⟨b, by rw [← hab, this]; ring⟩
  · have : a = 2 := by
      rw [← Nat.prod_primeFactors_of_squarefree hsq, h0]; simp
    right
    exact ⟨b, by rw [← hab, this]; ring⟩


theorem divisor_test {n c : ℕ} (hn : 0 < n) (h : T n)
    (hc : c = 1 ∨ (c = 2 ∧ 2 ∣ sig n - n - 1)) (d : ℕ) (hd : d ∣ n.totient) :
    c*(sig d-d)*n.totient + d*n ≤ d*(sig n+(c-1)) := by
  let m := n.totient
  have hm : 0 < m := Nat.totient_pos.mpr hn
  have hl := sig_divisor hm hd
  have h₁ := Nat.mul_le_mul_left c hl
  have h₂ : c*sig m+n ≤ c*m+sig n+(c-1) := by
    have hs := h.1
    have hnec := necessary h
    dsimp [m]
    rcases hc with rfl | ⟨rfl,hh⟩
    · omega
    · have := hnec.2 hh
      omega
  have h₃ := Nat.mul_le_mul_left d h₂
  have ht : sig d - d + d = sig d := by
    apply Nat.sub_add_cancel
    unfold sig
    rw [Nat.sum_divisors_eq_sum_properDivisors_add_self]
    omega
  have h₅ := congrArg (fun v : ℕ => c*m*v) ht
  change c*(sig d-d)*m + d*n ≤ d*(sig n+(c-1))
  nlinarith only [h₁,h₃,h₅]

/-- A version of the divisor test whose right side uses only n and its totient. -/
theorem divisor_inequality {n c : ℕ} (hn : 0 < n) (h : T n)
    (hc : c = 1 ∨ (c = 2 ∧ 2 ∣ sig n - n - 1)) (d : ℕ) (hd : d ∣ n.totient) :
    c*(sig d-d)*n.totient^2 + d*n*n.totient ≤ d*n^2 + (c-1)*d*n.totient := by
  have h₁ := Nat.mul_le_mul_right n.totient (divisor_test hn h hc d hd)
  have h₂ := Nat.mul_le_mul_left d (sigma_totient_bound n)
  nlinarith only [h₁,h₂]

private lemma nonsquare_even {n : ℕ} (ho : Odd n) (h : T n) (hsq : ¬ IsSquare n) :
    2 ∣ sig n-n-1 := by
  have hpos : 0 < n := by have := Nat.odd_iff.mp ho; omega
  have hsign : ¬Odd (sig n) := by
    intro hs
    rw [sig_eq] at hs
    rcases sq_form n hpos hs with he | ⟨k,hk⟩
    · exact hsq he
    · exact ho.not_two_dvd_nat ⟨k^2,hk⟩
  have hs := h.1
  rw [Nat.odd_iff] at ho hsign
  omega

private lemma totient_shape {n : ℕ} (hn : 0 < n) (hd : 16 ∣ n.totient) (h : T n) :
    IsSquare n.totient ∨ ∃ r : ℕ, n.totient = 2*r^2 := by
  have hm := Nat.totient_pos.mpr hn
  have hbig := Nat.le_of_dvd hm hd
  have hb := sig_divisor hm hd
  rw [show sig 16 = 31 by decide] at hb
  have he := h.2
  have hu := (sig n-n-1).totient_le
  have hs : 2 < sig n-n-1 := by omega
  have heven := (Nat.totient_even hs).two_dvd
  have hmEven : 2 ∣ n.totient := dvd_trans (by decide : 2 ∣ 16) hd
  apply sq_form _ hm
  rw [← sig_eq, Nat.odd_iff]
  omega

/-- The nonsquare case after excluding odd numbers with at most three prime factors.
The last test holds separately for every positive divisor of the totient. -/
def H1 : Prop := ∀ n : ℕ, Odd n → ¬ IsSquare n → 4 ≤ n.primeFactors.card →
    (IsSquare n.totient ∨ ∃ r : ℕ, n.totient = 2*r^2) → 43*n.totient < 22*n →
    (∀ d : ℕ, d ∣ n.totient →
      2*(sig d-d)*n.totient + d*n ≤ d*(sig n+1)) → ¬ T n

/-- The square case has the stronger divisor test with no additive error. -/
def H2 : Prop := ∀ n : ℕ, Odd n → IsSquare n → 4 ≤ n.primeFactors.card →
    (IsSquare n.totient ∨ ∃ r : ℕ, n.totient = 2*r^2) → 27*n.totient < 17*n →
    (∀ d : ℕ, d ∣ n.totient →
      (sig d-d)*n.totient + d*n ≤ d*sig n) → ¬ T n

theorem main : H1 → H2 → OMA.R_oeis_a132794_R1.H1 := by
  intro h1 h2 n ho _ h
  have hn : 300 ≤ n := by
    by_contra! hl
    exact small ⟨n,hl⟩ ho h
  have hcard := four_prime_factors ho h
  have hd : 16 ∣ n.totient :=
    (pow_dvd_pow (2:ℕ) hcard).trans (two_power_totient ho)
  have hshape := totient_shape (by omega) hd h
  by_cases hsq : IsSquare n
  · have hb : 27*n.totient < 17*n := by
      by_contra! hh
      have := compatible hn h hh hd (by decide : sig 16 = 31) (Or.inl rfl)
      unfold Compatible at this
      omega
    apply h2 n ho hsq hcard hshape hb _ h
    intro d hdiv
    simpa using divisor_test (by omega) h (c := 1) (Or.inl rfl) d hdiv
  · have hc := nonsquare_even ho h hsq
    have hb : 43*n.totient < 22*n := by
      by_contra! hh
      have := compatible hn h hh hd (by decide : sig 16 = 31) (Or.inr ⟨rfl,hc⟩)
      unfold Compatible at this
      omega
    apply h1 n ho hsq hcard hshape hb _ h
    intro d hdiv
    simpa using divisor_test (by omega) h (c := 2) (Or.inr ⟨rfl,hc⟩) d hdiv

end OMA.R_oeis_a132794_R1_H1_R1
