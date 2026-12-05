import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R2

/-! Cancel the seven forced simple primes from the unitary divisor identity.
The successors of the remaining primes carry precisely two factors of five and
one of eleven. The latter is either carried by a five-source or by a separate prime. -/

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R2_H1_R1

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (facts exists_prime_mod3)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1 (setup hK5 mod_of_dvd_two_mod_four)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H2_R1 (tpd)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R2 (strip_subset mem_P_iff_dvd)

private theorem seed_units {a z : ℕ} (h4 : a % 4 = 2) (h5 : ¬ 5 ∣ a)
    (hz : 65*z = 2^a+1) : ¬ 5 ∣ z ∧ ¬ 11 ∣ z := by
  have rempow (m d : ℕ) (h : (2^d : ℕ) ≡ 1 [MOD m]) :
      (2^a : ℕ) ≡ 2^(a%d) [MOD m] := by
    conv_lhs => rw [← Nat.mod_add_div a d, pow_add, pow_mul]
    simpa using (Nat.ModEq.refl (2^(a%d))).mul (h.pow (a/d))
  constructor
  · intro hd
    have hn : 25 ∣ 2^a+1 := hz ▸ (by omega : 25 ∣ 65*z)
    have hh := rempow 25 20 (by decide)
    change 2^a % 25 = 2^(a%20) % 25 at hh
    have hs : a%20 = 2 ∨ a%20 = 6 ∨ a%20 = 14 ∨ a%20 = 18 := by omega
    rcases hs with e|e|e|e <;> rw [e] at hh <;> norm_num at hh <;> omega
  · intro hd
    have hn : 11 ∣ 2^a+1 := hz ▸ (by omega : 11 ∣ 65*z)
    have hh := rempow 11 10 (by decide)
    change 2^a % 11 = 2^(a%10) % 11 at hh
    have hs : a%10 = 0 ∨ a%10 = 2 ∨ a%10 = 4 ∨ a%10 = 6 ∨ a%10 = 8 := by omega
    rcases hs with e|e|e|e|e <;> rw [e] at hh <;> norm_num at hh <;> omega


/-- A divisor in either forbidden class produces an explicit factor of 4^d+1
which is 2 modulo 3 and coprime to 5. Put u = 16^k in the two
Aurifeuillean factors of 4^(8k+r)+1. -/
theorem aurifeuillean_bad_factor {d : ℕ} (hd : d % 8 = 5 ∨ d % 8 = 7) :
    ∃ x : ℕ, x ∣ 2^(2*d)+1 ∧ x%3 = 2 ∧ ¬5 ∣ x := by
  let k := d / 8
  let u : ℕ := 16^k
  have hum : u ≡ 1 [MOD 15] := by
    simpa [u] using (show (16:ℕ) ≡ 1 [MOD 15] by decide).pow k
  rcases hd with hd|hd
  · have dd : 2*d = 4*(4*k)+10 := by dsimp [k]; omega
    have poweq : (2:ℕ)^(2*d) = 1024*u^4 := by
      rw [dd, pow_add, mul_comm 4 (4*k), pow_mul, pow_mul]
      dsimp [u]
      ring
    let x := 32*u^2 + 8*u + 1
    let y := 32*u^2 + 1 - 8*u
    have le : 8*u ≤ 32*u^2 + 1 := by nlinarith only [Nat.le_mul_self u]
    have ye : y + 8*u = 32*u^2+1 := Nat.sub_add_cancel le
    have prod : x*y = 2^(2*d)+1 := by
      rw [poweq]; dsimp [x]; nlinarith only [congrArg (fun t : ℕ => (32*u^2+8*u+1)*t) ye]
    have xm : x ≡ 11 [MOD 15] := by
      exact ((Nat.ModEq.refl 32 |>.mul (hum.pow 2)).add ((Nat.ModEq.refl 8).mul hum) |>.add (Nat.ModEq.refl 1)).trans (by decide)
    change x % 15 = 11 at xm
    exact ⟨x, prod ▸ dvd_mul_right _ _, by omega, by omega⟩
  · have dd : 2*d = 4*(4*k)+14 := by dsimp [k]; omega
    have poweq : (2:ℕ)^(2*d) = 16384*u^4 := by
      rw [dd, pow_add, mul_comm 4 (4*k), pow_mul, pow_mul]
      dsimp [u]; ring
    let x := 128*u^2 + 1 - 16*u
    let y := 128*u^2 + 16*u + 1
    have le : 16*u ≤ 128*u^2 + 1 := by nlinarith only [Nat.le_mul_self u]
    have xe : x + 16*u = 128*u^2+1 := Nat.sub_add_cancel le
    have prod : x*y = 2^(2*d)+1 := by
      rw [poweq]; dsimp [y]; nlinarith only [congrArg (fun t : ℕ => t*(128*u^2+16*u+1)) xe]
    have right : 128*u^2+1 ≡ 9 [MOD 15] :=
      (((Nat.ModEq.refl 128).mul (hum.pow 2)).add (Nat.ModEq.refl 1)).trans (by decide)
    have left : 16*u ≡ 1 [MOD 15] := ((Nat.ModEq.refl 16).mul hum).trans (by decide)
    change (128*u^2+1)%15 = 9 at right
    change 16*u%15 = 1 at left
    rw [← xe] at right
    exact ⟨x, prod ▸ dvd_mul_right _ _, by omega, by omega⟩

private theorem residual_val {a z : ℕ} {Q : Finset ℕ}
    (E : z * 2^14 * ∏ p ∈ Q, (p+1) = 2^a * 275 * ∏ p ∈ Q, p)
    {c : ℕ} (hc : c.Prime) (hc2 : ¬ c ∣ 2) (hz : z ≠ 0) (hcz : ¬ c ∣ z)
    (hQ : ∀ p ∈ Q, p.Prime ∧ p ≠ c) :
    (∏ p ∈ Q, (p+1)).factorization c = (275 : ℕ).factorization c := by
  have hprod : ∏ p ∈ Q, p ≠ 0 := Finset.prod_ne_zero_iff.mpr fun p hp => (hQ p hp).1.ne_zero
  have hsucc : ∏ p ∈ Q, (p+1) ≠ 0 := Finset.prod_ne_zero_iff.mpr fun p _ => by omega
  have hfree : ¬ c ∣ ∏ p ∈ Q, p := by
    intro hd
    obtain ⟨p,hp,hcp⟩ := (Prime.dvd_finsetProd_iff hc.prime _).mp hd
    exact (hQ p hp).2 ((Nat.prime_dvd_prime_iff_eq hc (hQ p hp).1).mp hcp).symm
  have eq := congrArg (fun x : ℕ => x.factorization c) E
  simp only [Nat.factorization_mul (mul_ne_zero hz (by decide : (2:ℕ)^14 ≠ 0)) hsucc,
    Nat.factorization_mul hz (by positivity : (2:ℕ)^14 ≠ 0),
    Nat.factorization_mul (by positivity : (2:ℕ)^a * 275 ≠ 0) hprod,
    Nat.factorization_mul (by positivity : (2:ℕ)^a ≠ 0) (by decide : (275:ℕ) ≠ 0),
    Finsupp.add_apply, Nat.factorization_eq_zero_of_not_dvd hcz,
    Nat.factorization_eq_zero_of_not_dvd hfree,
    Nat.factorization_eq_zero_of_not_dvd (fun h => hc2 (hc.dvd_of_dvd_pow h) : ¬ c ∣ 2^14),
    Nat.factorization_eq_zero_of_not_dvd (fun h => hc2 (hc.dvd_of_dvd_pow h) : ¬ c ∣ 2^a),
    zero_add, add_zero] at eq
  exact eq

def H1 : Prop :=
  ∃ A : ℕ, ∀ (a : ℕ) (Q : Finset ℕ), ((a % 36 = 6 ∨ a % 36 = 30) ∧ 128 ≤ a ∧ ¬ 5 ∣ a ∧
  (∀ q, q.Prime → 7 ≤ q → q ≤ 420 → ¬ q ∣ a) ∧
  (∀ q ∈ ({421, 431, 433, 439, 443, 449, 457, 461, 463, 467, 479, 487, 491, 499, 503, 509, 521, 523, 541, 547, 557, 563, 569, 571, 577, 587, 593, 599, 607, 613, 617, 619, 631, 641, 643, 647, 659, 661, 673, 677, 691, 701, 709, 719, 727, 733, 739, 743, 757, 761, 769, 773, 787, 797, 809, 823, 827, 829, 839, 853, 857, 859, 863, 877, 881, 883, 887, 907, 911, 919, 929, 937, 941, 947, 953, 971, 997, 1013} : Finset ℕ), ¬ q ∣ a) ∧
  (∀ d, d ∣ a → d % 8 ≠ 5 ∧ d % 8 ≠ 7) ∧
  (∀ p ∈ Q, p.Prime ∧ p % 6 = 1 ∧ p ∉ ({3, 7, 11, 13, 79, 157, 313} : Finset ℕ)) ∧
  ((2^a + 1) / 65) * 2^14 * ∏ p ∈ Q, (p+1) = 2^a * 275 * ∏ p ∈ Q, p ∧
  (∏ p ∈ Q, (p+1)).factorization 5 = 2 ∧
  (∏ p ∈ Q, (p+1)).factorization 11 = 1) → (∃ p ∈ Q, p % 330 = 109) → a ≤ A

def H2 : Prop :=
  ∃ A : ℕ, ∀ (a : ℕ) (Q : Finset ℕ), ((a % 36 = 6 ∨ a % 36 = 30) ∧ 128 ≤ a ∧ ¬ 5 ∣ a ∧
  (∀ q, q.Prime → 7 ≤ q → q ≤ 420 → ¬ q ∣ a) ∧
  (∀ q ∈ ({421, 431, 433, 439, 443, 449, 457, 461, 463, 467, 479, 487, 491, 499, 503, 509, 521, 523, 541, 547, 557, 563, 569, 571, 577, 587, 593, 599, 607, 613, 617, 619, 631, 641, 643, 647, 659, 661, 673, 677, 691, 701, 709, 719, 727, 733, 739, 743, 757, 761, 769, 773, 787, 797, 809, 823, 827, 829, 839, 853, 857, 859, 863, 877, 881, 883, 887, 907, 911, 919, 929, 937, 941, 947, 953, 971, 997, 1013} : Finset ℕ), ¬ q ∣ a) ∧
  (∀ d, d ∣ a → d % 8 ≠ 5 ∧ d % 8 ≠ 7) ∧
  (∀ p ∈ Q, p.Prime ∧ p % 6 = 1 ∧ p ∉ ({3, 7, 11, 13, 79, 157, 313} : Finset ℕ)) ∧
  ((2^a + 1) / 65) * 2^14 * ∏ p ∈ Q, (p+1) = 2^a * 275 * ∏ p ∈ Q, p ∧
  (∏ p ∈ Q, (p+1)).factorization 5 = 2 ∧
  (∏ p ∈ Q, (p+1)).factorization 11 = 1) → (∀ p ∈ Q, ¬ 55 ∣ p+1) →
    (∃ p ∈ Q, ∃ q ∈ Q, p ≠ q ∧ p % 66 = 43 ∧ q % 30 = 19) → a ≤ A

theorem main : H1 → H2 →
    OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R2.H1 := by
  rintro ⟨A, hA⟩ ⟨B, hB⟩
  refine ⟨max A B, ?_⟩
  intro n h hS he hm hbig hsv h5a hlarge hfix h11
  let a := padicValNat 2 n
  let P := (n.primeFactors.erase 2).filter (fun r => ¬ r ∈ ({5} : Finset ℕ))
  let Q := P \ ({3, 7, 11, 13, 79, 157, 313} : Finset ℕ)
  obtain ⟨hP, h5P, E⟩ := setup h hS
  rw [he] at E
  have hFP : ({3, 7, 11, 13, 79, 157, 313} : Finset ℕ) ⊆ P := by
    intro p hp
    have hf : ∀ x ∈ ({3, 7, 11, 13, 79, 157, 313} : Finset ℕ), x.Prime ∧ x ≠ 2 ∧ x ≠ 5 := by
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> norm_num
    obtain ⟨hp', hp2, hp5⟩ := hf p hp
    apply (mem_P_iff_dvd h.2.ne' hp' hp2 hp5).mpr
    by_cases e : p = 11
    · simpa [e] using h11
    · apply hfix
      simpa [e] using hp
  have h65 : 65 ∣ 2^a+1 := tpd (d := 6) (by change padicValNat 2 n % 12 = 6; omega)
  let z := (2^a+1)/65
  have hz : 65*z = 2^a+1 := Nat.mul_div_cancel' h65
  have hzpos : z ≠ 0 := by intro h0; rw [h0, mul_zero] at hz; exact (Nat.succ_ne_zero _) hz.symm
  have hseed := seed_units (show a % 4 = 2 by
    have e := Nat.mod_mod_of_dvd (padicValNat 2 n) (by decide : 4 ∣ 36)
    rcases hm with hh|hh <;> rw [hh] at e <;> exact e.symm) h5a hz
  have eq := strip_subset hFP E
  change (2^a+1) * _ * (∏ p ∈ Q, (p+1)) = 2^(a+1) * _ * ∏ p ∈ Q, p at eq
  rw [← hz] at eq
  norm_num [Finset.prod_insert] at eq
  rw [pow_succ] at eq
  have bal : z * 2^14 * (∏ p ∈ Q, (p+1)) = 2^a * 275 * ∏ p ∈ Q, p := by
    linarith only [eq]
  have qspec {p : ℕ} (hp : p ∈ Q) : p.Prime ∧ p ≠ 2 ∧ p ∉ ({3, 7, 11, 13, 79, 157, 313} : Finset ℕ) ∧ p ≠ 5 := by
    obtain ⟨hpP,hpf⟩ := Finset.mem_sdiff.mp hp
    exact ⟨(hP p hpP).1, (hP p hpP).2, hpf, fun e => h5P (show 5 ∈ P from e ▸ hpP)⟩
  have free {c : ℕ} (hc : c.Prime) (hcf : c ∈ ({3, 7, 11, 13, 79, 157, 313} : Finset ℕ)) : ¬ c ∣ ∏ p ∈ Q, p := by
    intro hd
    obtain ⟨p,hp,hcp⟩ := (Prime.dvd_finsetProd_iff hc.prime _).mp hd
    exact (qspec hp).2.2.1 (((Nat.prime_dvd_prime_iff_eq hc (qspec hp).1).mp hcp) ▸ hcf)
  have classes {p : ℕ} (hp : p ∈ Q) : p % 6 = 1 := by
    have po := (qspec hp).1.odd_of_ne_two (qspec hp).2.1
    have p3 : ¬ 3 ∣ p := fun hd => free Nat.prime_three (by decide) (hd.trans (Finset.dvd_prod_of_mem _ hp))
    have s3 : ¬ 3 ∣ p+1 := by
      intro hd
      have hu := dvd_mul_of_dvd_right (hd.trans (Finset.dvd_prod_of_mem (fun x => x+1) hp)) (z*2^14)
      rw [bal] at hu
      rcases Nat.prime_three.dvd_mul.mp hu with hl | hr
      · rcases Nat.prime_three.dvd_mul.mp hl with hl | hl
        · exact (by decide : ¬ 3 ∣ 2) (Nat.prime_three.dvd_of_dvd_pow hl)
        · exact (by decide : ¬ 3 ∣ 275) hl
      · exact free Nat.prime_three (by decide) hr
    have hr2 := Nat.mod_mod_of_dvd p (by decide : 2 ∣ 6)
    have hr3 := Nat.mod_mod_of_dvd p (by decide : 3 ∣ 6)
    have hh := Nat.mod_lt p (by decide : 0 < 6)
    have or2 := Nat.odd_iff.mp po
    interval_cases hx : p%6 <;> simp at hr2 hr3 <;> omega
  have v5 := residual_val bal Nat.prime_five (by decide) hzpos hseed.1
    (fun p hp => ⟨(qspec hp).1, (qspec hp).2.2.2⟩)
  have v11 := residual_val bal (show Nat.Prime 11 by decide) (by decide) hzpos hseed.2
    (fun p hp => ⟨(qspec hp).1, fun e => (qspec hp).2.2.1 (e ▸ (by decide : 11 ∈ ({3, 7, 11, 13, 79, 157, 313} : Finset ℕ)))⟩)
  have f5 : (275:ℕ).factorization 5 = 2 := by
    have iff (k : ℕ) := (show Nat.Prime 5 by decide).pow_dvd_iff_le_factorization (n := 275) (k := k) (by decide)
    have lo := (iff (k := 2)).mp (by decide)
    have hi := mt (iff (k := 3)).mpr (by decide)
    omega
  have f11 : (275:ℕ).factorization 11 = 1 := by
    have iff (k : ℕ) := (show Nat.Prime 11 by decide).pow_dvd_iff_le_factorization (n := 275) (k := k) (by decide)
    have lo := (iff (k := 1)).mp (by decide)
    have hi := mt (iff (k := 2)).mpr (by decide)
    omega
  rw [f5] at v5
  rw [f11] at v11
  have sieve (d : ℕ) (hd : d ∣ a) : d % 8 ≠ 5 ∧ d % 8 ≠ 7 := by
    by_contra! bad
    obtain ⟨x,hx,hx3,hx5⟩ := aurifeuillean_bad_factor (d := d) (by tauto)
    obtain ⟨r,hr,hrx,hr3⟩ := exists_prime_mod3 x hx3
    have h4 : a % 4 = 2 := by change padicValNat 2 n % 4 = 2; omega
    have hs : r ∣ 2^a+1 := hrx.trans (hx.trans (tpd (mod_of_dvd_two_mod_four hd (by omega) h4)))
    have hr2 : r ≠ 2 := by
      rintro rfl
      have heven : 2 ∣ 2^a := dvd_pow_self _ (by change padicValNat 2 n ≠ 0; omega)
      omega
    have hr5 : r ∉ ({5} : Finset ℕ) := fun e => hx5 (Finset.mem_singleton.mp e ▸ hrx)
    obtain ⟨_, source, unique, _⟩ := facts hP (hK5 4) E
    have eqr := unique 3 Nat.prime_three (by decide) (by decide)
      r (source r hr hr2 hr5 hs) 11 (hFP (by decide)) (by omega) (by decide)
    rw [eqr, ← hz] at hs
    exact hseed.2 (((show Nat.Prime 11 by decide).dvd_mul.mp hs).resolve_left (by decide))
  have adm : (a % 36 = 6 ∨ a % 36 = 30) ∧ 128 ≤ a ∧ ¬ 5 ∣ a ∧
  (∀ q, q.Prime → 7 ≤ q → q ≤ 420 → ¬ q ∣ a) ∧
  (∀ q ∈ ({421, 431, 433, 439, 443, 449, 457, 461, 463, 467, 479, 487, 491, 499, 503, 509, 521, 523, 541, 547, 557, 563, 569, 571, 577, 587, 593, 599, 607, 613, 617, 619, 631, 641, 643, 647, 659, 661, 673, 677, 691, 701, 709, 719, 727, 733, 739, 743, 757, 761, 769, 773, 787, 797, 809, 823, 827, 829, 839, 853, 857, 859, 863, 877, 881, 883, 887, 907, 911, 919, 929, 937, 941, 947, 953, 971, 997, 1013} : Finset ℕ), ¬ q ∣ a) ∧
  (∀ d, d ∣ a → d % 8 ≠ 5 ∧ d % 8 ≠ 7) ∧
  (∀ p ∈ Q, p.Prime ∧ p % 6 = 1 ∧ p ∉ ({3, 7, 11, 13, 79, 157, 313} : Finset ℕ)) ∧
  ((2^a + 1) / 65) * 2^14 * ∏ p ∈ Q, (p+1) = 2^a * 275 * ∏ p ∈ Q, p ∧
  (∏ p ∈ Q, (p+1)).factorization 5 = 2 ∧
  (∏ p ∈ Q, (p+1)).factorization 11 = 1 := ⟨hm, hbig, h5a, hsv, hlarge, sieve,
    fun _ hp => ⟨(qspec hp).1, classes hp, (qspec hp).2.2.1⟩, bal, v5, v11⟩
  by_cases joint : ∃ p ∈ Q, 55 ∣ p+1
  · obtain ⟨p,hp,hd⟩ := joint
    exact (hA a Q adm ⟨p, hp, by have := classes hp; omega⟩).trans (le_max_left _ _)
  · have findSource {c : ℕ} (hc : c.Prime) (hv : (∏ p ∈ Q, (p+1)).factorization c ≠ 0) :
        ∃ p ∈ Q, c ∣ p+1 := by
      apply (Prime.dvd_finsetProd_iff hc.prime _).mp
      exact of_not_not fun hd => hv (Nat.factorization_eq_zero_of_not_dvd hd)
    obtain ⟨p,hp,h11p⟩ := findSource (show Nat.Prime 11 by decide) (by rw [v11]; decide)
    obtain ⟨q,hq,h5q⟩ := findSource Nat.prime_five (by rw [v5]; decide)
    have cs := classes hp
    have ct := classes hq
    apply (hB a Q adm (fun p hp hd => joint ⟨p,hp,hd⟩) ⟨p,hp,q,hq,?_,by omega,by omega⟩).trans (le_max_right _ _)
    rintro rfl
    exact joint ⟨p,hp,by omega⟩

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R2_H1_R1
