import OMAStatements.S_oeis_a214796

namespace A214796Proof

/- The Fibonacci root and its conjugate. -/

abbrev FibRing (R : Type*) [CommRing R] := QuadraticAlgebra R 1 1
abbrev root (R : Type*) [CommRing R] : FibRing R := QuadraticAlgebra.omega

lemma root_mul_pred {R : Type*} [CommRing R] :
    root R * (root R - 1) = 1 := by
  rw [mul_sub, mul_one]
  change QuadraticAlgebra.omega * QuadraticAlgebra.omega - _ = _
  rw [QuadraticAlgebra.omega_mul_omega_eq_algebraMap]
  simp

lemma root_powers {R : Type*} [CommRing R] (i : ℕ) :
    (root R ^ (i+1)).re = Nat.fib i ∧ (root R ^ (i+1)).im = Nat.fib (i+1) := by
  induction i with
  | zero => simp [root]
  | succ i ih =>
    rw [pow_succ]
    simp [root, Nat.fib_add_two, ih.1, ih.2]

lemma determinant_factor {R : Type*} [CommRing R] (z : FibRing R)
    (h : z.norm = 1) (hF : z.im = -21) : (z.re - 34) * (z.re + 13) = 0 := by
  simp only [QuadraticAlgebra.norm_def, hF, one_mul] at h
  linear_combination h

lemma split_power {p a b : ℤ} (hp : Prime p) (e : ℕ)
    (hd : ¬ p ∣ a-b) (h : p^e ∣ a*b) : p^e ∣ a ∨ p^e ∣ b := by
  have hd' : ¬ p ∣ a ∨ ¬ p ∣ b := by
    by_contra! contra
    exact hd (dvd_sub contra.1 contra.2)
  rw [pow_dvd_iff_le_emultiplicity, emultiplicity_mul hp] at h
  rcases hd' with ha | hb
  · right
    simpa [pow_dvd_iff_le_emultiplicity, emultiplicity_eq_zero.mpr ha] using h
  · left
    simpa [pow_dvd_iff_le_emultiplicity, emultiplicity_eq_zero.mpr hb] using h

lemma split_power_lose_one {p a b : ℤ} (hp : Prime p) (e : ℕ)
    (hd : ¬ p^2 ∣ a-b) (h : p^(e+1) ∣ a*b) : p^e ∣ a ∨ p^e ∣ b := by
  have hd' : ¬ p^2 ∣ a ∨ ¬ p^2 ∣ b := by
    by_contra! contra
    exact hd (dvd_sub contra.1 contra.2)
  simp only [pow_dvd_iff_le_emultiplicity, emultiplicity_mul hp, not_le] at *
  generalize emultiplicity p a = u at h hd' ⊢
  generalize emultiplicity p b = v at h hd' ⊢
  enat_to_nat <;> first | tauto | omega

lemma lift_one_step {R : Type*} [CommRing R] (p : ℕ) (t x : R)
    (h : (p:R) ∣ x-1) (ht : t ∣ x-1) : (p:R)*t ∣ x^p-1 := by
  rw [← geom_sum_mul]
  apply mul_dvd_mul _ ht
  have hs : (p:R) ∣ ∑ i ∈ Finset.range p, (x^i-1) :=
    Finset.dvd_sum fun i _ => h.trans (sub_one_dvd_pow_sub_one x i)
  have hp : (p : R) ∣ (p:R) := dvd_rfl
  convert dvd_add hs hp using 1
  simp [Finset.sum_sub_distrib]

lemma root_frobenius (p : ℕ) [hp : Fact p.Prime] (hn2 : p ≠ 2) (hn5 : p ≠ 5) :
    (root (ZMod p)) ^ p = root (ZMod p) ∨
    (root (ZMod p)) ^ p = 1 - root (ZMod p) := by
  let K := ZMod p
  let A := FibRing K
  have : CharP A p := charP_of_injective_algebraMap
    (QuadraticAlgebra.algebraMap_injective (R := K) (a := 1) (b := 1)) p
  have h2 : (2 : K) ≠ 0 := fun h => hn2 <|
    (Nat.prime_dvd_prime_iff_eq hp.out (by decide : Nat.Prime 2)).mp
      ((ZMod.natCast_eq_zero_iff 2 p).mp h)
  have h5 : (5 : K) ≠ 0 := fun h => hn5 <|
    (Nat.prime_dvd_prime_iff_eq hp.out (by decide : Nat.Prime 5)).mp
      ((ZMod.natCast_eq_zero_iff 5 p).mp h)
  let z := (root K)^p
  have hstar : star (root K) = 1 - root K := by
    apply QuadraticAlgebra.ext
    · change 0+(1:K)*1 = 1-0
      ring
    · change -(1:K) = 0-1
      ring
  have hzstar : star z = 1 - z := by
    change star ((root K)^p) = 1 - (root K)^p
    rw [star_pow, hstar, sub_pow_char, one_pow]
  have hs : 2*z.re + z.im = 1 := by
    have := congrArg QuadraticAlgebra.re hzstar
    simp only [QuadraticAlgebra.re_star, one_mul, QuadraticAlgebra.re_sub,
      QuadraticAlgebra.re_one] at this
    linear_combination this
  have hnroot : (root K).norm = -1 := by simp [QuadraticAlgebra.norm_def, root]
  have hn : z.re^2 + z.re*z.im - z.im^2 = -1 := by
    have aux : z.norm = -1 := by
      change QuadraticAlgebra.norm ((root K)^p) = _
      rw [map_pow, hnroot, neg_one_pow_char]
    simpa [QuadraticAlgebra.norm_def, pow_two] using aux
  have hprod : (5 : K) * (z.im^2 - 1) = 0 := by
    linear_combination (2*z.re+z.im+1)*hs - 4*hn
  have hsq : z.im ^ 2 = 1 := sub_eq_zero.mp ((mul_eq_zero.mp hprod).resolve_left h5)
  rcases sq_eq_one_iff.mp hsq with him | him
  · left
    have hr : z.re = 0 := by
      apply (mul_eq_zero.mp (show (2 : K)*z.re=0 by linear_combination hs - him)).resolve_left h2
    exact QuadraticAlgebra.ext (by simpa [root] using hr) (by simpa [root] using him)
  · right
    have hr : z.re = 1 := by
      apply sub_eq_zero.mp
      exact (mul_eq_zero.mp (show (2 : K)*(z.re-1)=0 by linear_combination hs - him)).resolve_left h2
    apply QuadraticAlgebra.ext
    · change z.re = 1-0
      simpa using hr
    · change z.im = 0-1
      simpa using him

lemma im_pow_fib {R : Type*} [CommRing R] (t : ℕ) :
    ((root R)^t).im = (Nat.fib t : R) := by
  cases t with
  | zero => simp [QuadraticAlgebra.im_one]
  | succ t => exact (root_powers t).2

lemma im_inverse_eight {R : Type*} [CommRing R] {z : FibRing R}
    (hz : z * root R ^ 8 = 1) : z.im = -21 := by
  let w : FibRing R := ⟨34,-21⟩
  have hw : root R ^ 8 * w = 1 := by
    apply QuadraticAlgebra.ext <;>
      norm_num [w, root, QuadraticAlgebra.im_mul, QuadraticAlgebra.re_mul, QuadraticAlgebra.im_one, QuadraticAlgebra.re_one, pow_succ]
  have hzw : z = w := by
    calc
      z = z * (root R ^ 8 * w) := by rw [hw, mul_one]
      _ = w := by rw [← mul_assoc, hz, one_mul]
  rw [hzw]

lemma period_lower {n T : ℕ} (hT : 8 < T) (hn : 10 ≤ n)
    (hp : root (ZMod n) ^ T = 1)
    (least : IsLeast {k : ℕ | 2 ≤ k ∧ n ∣ Nat.fib (k-1) + 21} (n-8)) :
    n-1 ≤ T := by
  have he : root (ZMod n)^(T-8) * root (ZMod n)^8 = 1 := by
    rw [← pow_add, Nat.sub_add_cancel (by omega : 8 ≤ T), hp]
  have hf := im_inverse_eight he
  rw [im_pow_fib] at hf
  have hd : n ∣ Nat.fib (T-8) + 21 := by
    apply (ZMod.natCast_eq_zero_iff _ _).mp
    push_cast
    rw [hf, neg_add_cancel]
  have hminimal : n-8 ≤ T-8+1 := least.2 (by
    change 2 ≤ T-8+1 ∧ n ∣ Nat.fib (T-8+1-1) + 21
    exact ⟨by omega, by simpa using hd⟩)
  omega

lemma even_period_lower {n T : ℕ} (hT : 8 < T) (hn : 10 ≤ n)
    (even_n : Even n) (hp : root (ZMod n) ^ T = 1)
    (least : IsLeast {k : ℕ | 2 ≤ k ∧ n ∣ Nat.fib (k-1) + 21} (n-8)) :
    2*n-18 ≤ T := by
  let j := n-9
  let x := root (ZMod n)
  have basic := period_lower hT hn hp least
  have hj : j < T := by dsimp [j]; omega
  have hodd : Odd j := by
    obtain ⟨a,ha⟩ := even_n
    exact ⟨a-5, by dsimp [j]; omega⟩
  have hin : x^(T-j) * x^j = 1 := by
    rw [← pow_add, Nat.sub_add_cancel hj.le]; exact hp
  have hnrm : (x^j).norm = -1 := by
    have hroot : x.norm = -1 := by simp [x, root, QuadraticAlgebra.norm_def]
    rw [map_pow, hroot, hodd.neg_one_pow]
  have hconj : x^j * (-star (x^j)) = 1 := by
    rw [mul_neg, ← QuadraticAlgebra.algebraMap_norm_eq_mul_star, hnrm]
    simp
  have he : x^(T-j) = -star (x^j) := by
    calc
      x^(T-j) = x^(T-j) * (x^j * (-star (x^j))) := by rw [hconj, mul_one]
      _ = -star (x^j) := by rw [← mul_assoc, hin, one_mul]
  have hf : (Nat.fib (T-j) : ZMod n) = Nat.fib j := by
    simpa only [x, QuadraticAlgebra.im_neg, QuadraticAlgebra.im_star, neg_neg, im_pow_fib] using congrArg QuadraticAlgebra.im he
  have horig : n ∣ Nat.fib j + 21 := by
    have H := least.1.2
    have hj9 : n - 8 - 1 = j := by dsimp [j]; omega
    simpa only [hj9] using H
  have hd : n ∣ Nat.fib (T-j) + 21 := by
    rw [← ZMod.natCast_eq_zero_iff] at horig ⊢
    push_cast at horig ⊢
    simpa [hf] using horig
  have hminimal : n-8 ≤ T-j+1 := least.2 (by
    change 2 ≤ T-j+1 ∧ n ∣ Nat.fib (T-j+1-1) + 21
    exact ⟨by omega, by simpa using hd⟩)
  dsimp [j] at *
  omega

lemma period_gt_eight {n T : ℕ} (hn : 21 < n) (ht : 0 < T)
    (hp : root (ZMod n) ^ T = 1) : 8 < T := by
  by_contra! h
  have hz : (Nat.fib T : ZMod n) = 0 := by
    simpa only [im_pow_fib, QuadraticAlgebra.im_one] using congrArg QuadraticAlgebra.im hp
  have hdiv := (ZMod.natCast_eq_zero_iff _ _).mp hz
  have hle := Nat.le_of_dvd (Nat.fib_pos.mpr ht) hdiv
  have hl : Nat.fib T ≤ Nat.fib 8 := Nat.fib_mono h
  have h8 : Nat.fib 8 = 21 := by decide
  omega

lemma period_at_prime (p : ℕ) [hh : Fact p.Prime] (hp2 : p ≠ 2) (hp5 : p ≠ 5) :
    let x := root (ZMod p)
    (x^(p-1) = 1 ∧ orderOf x ∣ p-1) ∨
    (x^(p+1) = -1 ∧ ∃ k : ℕ, Odd k ∧ 2*(p+1) = orderOf x * k) := by
  let x := root (ZMod p)
  change (_ ∧ _) ∨ (_ ∧ _)
  rcases root_frobenius p hp2 hp5 with hs | hns
  · left
    have hmul : x^(p-1) * x = x := by
      rw [← pow_succ, Nat.sub_add_cancel hh.out.one_le]
      exact hs
    have he : x^(p-1) = 1 := by
      calc
        x^(p-1) = x^(p-1) * (x*(x-1)) := by rw [root_mul_pred, mul_one]
        _ = 1 := by rw [← mul_assoc, hmul, root_mul_pred]
    exact ⟨he, orderOf_dvd_of_pow_eq_one he⟩
  · right
    have he : x^(p+1) = -1 := by
      change x^p * x = -1
      change x^p = 1 - x at hns
      rw [hns, sub_mul, one_mul]
      linear_combination -(root_mul_pred (R := ZMod p))
    have hpow : x^(2*(p+1)) = 1 := by rw [Nat.mul_comm, pow_mul, he]; ring
    obtain ⟨k,hk⟩ := orderOf_dvd_of_pow_eq_one hpow
    refine ⟨he, k, ?_, hk⟩
    by_contra hodd
    obtain ⟨v,hv⟩ := Nat.not_odd_iff_even.mp hodd
    have hfactor : p+1 = orderOf x * v := by simp only [hv, Nat.mul_add] at hk; omega
    have hone : x^(p+1) = 1 := by rw [hfactor, pow_mul, pow_orderOf_eq_one, one_pow]
    have hminus : (1 : ZMod p) = -1 := by
      simpa only [QuadraticAlgebra.re_one, QuadraticAlgebra.re_neg] using
        congrArg QuadraticAlgebra.re (hone.symm.trans he)
    have h2zero : ((2 : ℕ) : ZMod p) = 0 := by push_cast; linear_combination hminus
    exact hp2 ((Nat.prime_dvd_prime_iff_eq hh.out (by decide : Nat.Prime 2)).mp
      ((ZMod.natCast_eq_zero_iff _ _).mp h2zero))

lemma determinant_period_cases {R : Type*} [CommRing R] (j : ℕ) (hj : 8 ≤ j)
    (him : ((root R)^j).im = -21)
    (hre : ((root R)^j).re = 34 ∨ ((root R)^j).re = -13) :
    (root R)^(j+8) = 1 ∨ (root R)^(j-8) = -1 := by
  let x := root R
  let u : FibRing R := ⟨34,-21⟩
  have inv8 : x^8 * u = 1 := by
    apply QuadraticAlgebra.ext <;> norm_num [x, u, root, QuadraticAlgebra.im_mul,
      QuadraticAlgebra.re_mul, QuadraticAlgebra.im_one, QuadraticAlgebra.re_one, pow_succ]
  rcases hre with h | h
  · left
    have hz : x^j = u := QuadraticAlgebra.ext h him
    rw [pow_add]
    change x^j * x^8 = 1
    rw [hz, mul_comm, inv8]
  · right
    have hop : x^j = -(x^8) := by
      apply QuadraticAlgebra.ext
      · rw [h]
        norm_num [x, root, QuadraticAlgebra.re_mul, QuadraticAlgebra.im_mul, pow_succ]
      · rw [him]
        norm_num [x, root, QuadraticAlgebra.re_mul, QuadraticAlgebra.im_mul, pow_succ]
    calc
      x^(j-8) = x^(j-8) * (x^8 * u) := by rw [inv8, mul_one]
      _ = -1 := by rw [← mul_assoc, ← pow_add, Nat.sub_add_cancel hj, hop, neg_mul, inv8]

lemma periodic_or_antiperiodic_mod_prime (p j : ℕ) [Fact p.Prime]
    (hj : 8 ≤ j) (him : ((root (ZMod p))^j).im = -21)
    (hnorm : ((root (ZMod p))^j).norm = 1) :
    (root (ZMod p))^(j+8) = 1 ∨ (root (ZMod p))^(j-8) = -1 := by
  apply determinant_period_cases j hj him
  have h := mul_eq_zero.mp (determinant_factor _ hnorm him)
  rcases h with h | h
  · exact Or.inl (sub_eq_zero.mp h)
  · right
    linear_combination h

def fibPair {R : Type*} [CommRing R] : ℕ → R × R :=
  Nat.binaryRec (0, 1) fun b _ p =>
    if b then (p.2 ^ 2 + p.1 ^ 2, p.2 * (2 * p.1 + p.2))
    else (p.1 * (2 * p.2 - p.1), p.2 ^ 2 + p.1 ^ 2)

lemma fibPair_eq {R : Type*} [CommRing R] (i : ℕ) :
    fibPair (R := R) i = ((Nat.fib i : R), (Nat.fib (i+1) : R)) := by
  refine Nat.binaryRec ?_ ?_ i
  · simp [fibPair]
  · rintro (_ | _) n ih
    all_goals
      have h : Nat.fib n ≤ 2 * Nat.fib (n + 1) := by
        have := Nat.fib_le_fib_succ (n := n)
        omega
      rw [fibPair, Nat.binaryRec_eq]
      · change (if _ then _ else _) = _
        simp only [Bool.false_eq_true, if_false, if_true]
        unfold fibPair at ih
        rw [ih]
        simp [Nat.bit, Nat.fib_two_mul, Nat.fib_two_mul_add_one, Nat.fib_two_mul_add_two,
          Nat.cast_sub h]
      · simp

def terminal (n : ℕ) : Bool := (fibPair (R := ZMod n) (n-9)).1 + 21 == 0

lemma period_square17 : fibPair (R := ZMod 289) 612 = (0, 1) := by decide +kernel

lemma period_square47 : fibPair (R := ZMod 2209) 1504 = (0, 1) := by decide +kernel

lemma early_hit47 : (fibPair (R := ZMod 2209) 24).1 + 21 = 0 := by decide +kernel

lemma lone_squares : terminal 289 = false ∧ terminal ((17*47)^2) = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
lemma small_n :
    ∀ n : Fin 1001, 10 ≤ n.val → ¬ n.val.Prime → terminal n.val = true →
      ∃ i : Fin (n.val-9), 0 < i.val ∧
        (fibPair (R := ZMod n.val) i.val).1 + 21 = 0 := by
  decide +kernel

/- Combining periods of coprime moduli. -/

lemma period_succ_iff {a t : ℕ} :
    root (ZMod a)^(t+1) = 1 ↔ Nat.ModEq a (Nat.fib t) 1 ∧ Nat.ModEq a (Nat.fib (t+1)) 0 := by
  rw [← ZMod.natCast_eq_natCast_iff, ← ZMod.natCast_eq_natCast_iff]
  have h := root_powers (R := ZMod a) t
  simp only [Nat.cast_one, Nat.cast_zero, ← h.1, ← h.2]
  exact ⟨fun H => ⟨congrArg QuadraticAlgebra.re H, congrArg QuadraticAlgebra.im H⟩,
    fun H => QuadraticAlgebra.ext H.1 H.2⟩

lemma period_crt {a b t : ℕ} (hc : a.Coprime b) (ha : root (ZMod a)^t = 1)
    (hb : root (ZMod b)^t = 1) : root (ZMod (a*b))^t = 1 := by
  cases t with
  | zero => simp
  | succ t =>
    rw [period_succ_iff] at ha hb ⊢
    exact ⟨(Nat.modEq_and_modEq_iff_modEq_mul hc).mp ⟨ha.1,hb.1⟩,
      (Nat.modEq_and_modEq_iff_modEq_mul hc).mp ⟨ha.2,hb.2⟩⟩

lemma period_mul_exp {a t : ℕ} (ha : root (ZMod a)^t = 1) (s : ℕ) :
    root (ZMod a)^(t*s) = 1 := by rw [pow_mul, ha, one_pow]

lemma period_of_dvd_exp {a t u : ℕ} (ha : root (ZMod a)^t = 1) (hd : t ∣ u) :
    root (ZMod a)^u = 1 := by
  obtain ⟨s,rfl⟩ := hd
  exact period_mul_exp ha s

/- Lifting a period through prime powers. -/

def fibRingMap {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) :
    FibRing R →+* FibRing S where
  toFun z := ⟨f z.re, f z.im⟩
  map_zero' := by apply QuadraticAlgebra.ext <;> simp
  map_one' := by apply QuadraticAlgebra.ext <;> simp [QuadraticAlgebra.re_one, QuadraticAlgebra.im_one]
  map_add' x y := by apply QuadraticAlgebra.ext <;> simp
  map_mul' x y := by apply QuadraticAlgebra.ext <;> simp

lemma fibRingMap_root {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) :
    fibRingMap f (root R) = root S := by
  apply QuadraticAlgebra.ext <;> simp [fibRingMap, root]

lemma fibRing_int_dvd {m : ℕ} {z : FibRing ℤ} :
    (m : FibRing ℤ) ∣ z ↔ (m : ℤ) ∣ z.re ∧ (m : ℤ) ∣ z.im := by
  constructor
  · rintro ⟨w, rfl⟩
    exact ⟨⟨w.re, by simp⟩, ⟨w.im, by simp⟩⟩
  · rintro ⟨⟨a,ha⟩,⟨b,hb⟩⟩
    exact ⟨⟨a,b⟩, QuadraticAlgebra.ext (by simpa using ha) (by simpa using hb)⟩

lemma period_iff {m t : ℕ} :
    root (ZMod m)^t = 1 ↔ (m : FibRing ℤ) ∣ root ℤ ^ t - 1 := by
  rw [fibRing_int_dvd, ← ZMod.intCast_zmod_eq_zero_iff_dvd, ← ZMod.intCast_zmod_eq_zero_iff_dvd]
  let f := fibRingMap (Int.castRingHom (ZMod m))
  have h : f (root ℤ ^ t - 1) = root (ZMod m) ^ t - 1 := by
    simp [f, fibRingMap_root]
  rw [← sub_eq_zero, ← h, QuadraticAlgebra.ext_iff]
  rfl

lemma period_lift_step {p t k : ℕ} (h : root (ZMod (p^(k+1)))^t = 1) :
    root (ZMod (p^(k+2)))^(p*t) = 1 := by
  have h' := period_iff.mp h
  push_cast at h'
  have hp : (p : FibRing ℤ) ∣ (p : FibRing ℤ)^(k+1) := dvd_pow_self _ (by omega)
  have H := lift_one_step p ((p : FibRing ℤ)^(k+1)) (root ℤ ^ t) (hp.trans h') h'
  apply period_iff.mpr
  push_cast
  rw [Nat.mul_comm, pow_mul, pow_succ, mul_comm ((p : FibRing ℤ)^(k+1))]
  exact H

lemma period_lift {p t : ℕ} (h : root (ZMod p)^t = 1) (k : ℕ) :
    root (ZMod (p^(k+1)))^(p^k*t) = 1 := by
  induction k with
  | zero =>
    rw [Nat.zero_add, pow_one, pow_zero, one_mul]
    exact h
  | succ k ih =>
    simpa only [pow_succ' p k, Nat.mul_assoc] using period_lift_step ih

/- Least hits, modular reduction and small divisors. -/

lemma fibPair_first {R : Type*} [CommRing R] (i : ℕ) :
    (fibPair (R := R) i).1 = (Nat.fib i : R) := by rw [fibPair_eq]

lemma hit_iff {n i : ℕ} :
    n ∣ Nat.fib i + 21 ↔ (fibPair (R := ZMod n) i).1 + 21 = 0 := by
  rw [fibPair_first, ← ZMod.natCast_eq_zero_iff]
  push_cast
  rfl

lemma hit_of_least {n : ℕ} (h : OMA.S_oeis_a214796.IsA214795 n (n-8)) :
    n ∣ Nat.fib (n-9) + 21 := by
  simpa [Nat.sub_sub] using h.1.2

lemma terminal_iff_hit {n : ℕ} :
    terminal n = true ↔ n ∣ Nat.fib (n-9) + 21 := by
  simp only [terminal, beq_iff_eq, hit_iff]

lemma disprove_by_early_hit {n i : ℕ} (hi : 0 < i) (hlt : i < n-9)
    (hh : (fibPair (R := ZMod n) i).1 + 21 = 0)
    (h : OMA.S_oeis_a214796.IsA214795 n (n-8)) : False := by
  have hmin : n-8 ≤ i+1 := h.2 (show 2 ≤ i+1 ∧ n ∣ Nat.fib (i+1-1)+21 from
    ⟨by omega, by simpa using hit_iff.mpr hh⟩)
  omega

lemma prime_small {n : ℕ} (hn : 10 ≤ n) (hsmall : n ≤ 1000)
    (h : OMA.S_oeis_a214796.IsA214795 n (n-8)) : Nat.Prime n := by
  by_contra hnp
  obtain ⟨i, hi, he⟩ := small_n ⟨n,by omega⟩ hn hnp (terminal_iff_hit.mpr (hit_of_least h))
  exact disprove_by_early_hit hi i.isLt he h

lemma root_period_of_pair {m T : ℕ} (ht : 0 < T)
    (h : fibPair (R := ZMod m) T = (0,1)) : root (ZMod m)^T = 1 := by
  obtain ⟨i,rfl⟩ := Nat.exists_eq_succ_of_ne_zero ht.ne'
  rw [fibPair_eq, Prod.mk.injEq] at h
  have hr := (root_powers (R := ZMod m) i).1
  have hi := (root_powers (R := ZMod m) i).2
  apply QuadraticAlgebra.ext
  · rw [hr, QuadraticAlgebra.re_one]
    have hx := h.2
    rw [Nat.fib_add_two, Nat.cast_add, h.1] at hx
    simpa using hx
  · simpa [hi, QuadraticAlgebra.im_one] using h.1

lemma fib_mod_period {m T : ℕ} (h : root (ZMod m)^T = 1) (i : ℕ) :
    (fibPair (R := ZMod m) (i%T)).1 = (fibPair (R := ZMod m) i).1 := by
  rw [fibPair_first, fibPair_first, ← im_pow_fib, ← im_pow_fib]
  have he : (root (ZMod m))^i = (root (ZMod m))^(i%T) := by
    calc
      _ = (root (ZMod m))^(i%T+T*(i/T)) := by rw [Nat.mod_add_div]
      _ = _ := by rw [pow_add, pow_mul, h, one_pow, mul_one]
  rw [he]

lemma hit_at_residue {m T n : ℕ} (hm : m ∣ n)
    (h : root (ZMod m)^T = 1) (hh : n ∣ Nat.fib (n-9)+21) :
    (fibPair (R := ZMod m) ((n-9)%T)).1 + 21 = 0 := by
  rw [fib_mod_period h]
  exact hit_iff.mp (hm.trans hh)

lemma screen_four {n : ℕ} (hn : 1000 < n)
    (hh : n ∣ Nat.fib (n-9)+21) : ¬ 4 ∣ n := by
  intro h4
  have h := hit_at_residue h4 (root_period_of_pair (T := 6) (by decide) (by decide +kernel)) hh
  have hf : ∀ i : Fin 6, (fibPair (R := ZMod 4) i.val).1 + 21 = 0 → i.val%2 = 0 := by
    decide +kernel
  have := hf ⟨_, Nat.mod_lt _ (by decide)⟩ h
  dsimp at this
  omega

lemma screen_five {n : ℕ} (hn : 1000 < n)
    (hh : n ∣ Nat.fib (n-9)+21) : ¬ 5 ∣ n := by
  intro h5
  have h4 := screen_four hn hh
  have h := hit_at_residue h5 (root_period_of_pair (T := 20) (by decide) (by decide +kernel)) hh
  have hf : ∀ i : Fin 20, (fibPair (R := ZMod 5) i.val).1 + 21 = 0 →
      (i.val+9)%5 ≠ 0 ∨ (i.val+9)%4 = 0 := by decide +kernel
  have := hf ⟨_, Nat.mod_lt _ (by decide)⟩ h
  dsimp at this
  omega

lemma screen_six {n : ℕ} (hn : 1000 < n)
    (hh : n ∣ Nat.fib (n-9)+21) (h2 : 2 ∣ n) : ¬ 3 ∣ n := by
  intro h3
  have h := hit_at_residue h2 (root_period_of_pair (T := 3) (by decide) (by decide +kernel)) hh
  have hf : ∀ i : Fin 3, (fibPair (R := ZMod 2) i.val).1 + 21 = 0 → i.val ≠ 0 := by
    decide +kernel
  have := hf ⟨_, Nat.mod_lt _ (by decide)⟩ h
  dsimp at this
  omega

/- Prime factorizations with at most two distinct factors. -/

lemma three_factor_witnesses {n a b c : ℕ} (ha : a ∈ n.primeFactors)
    (hb : b ∈ n.primeFactors) (hc : c ∈ n.primeFactors)
    (hab : a < b) (hbc : b < c) :
    ∃ p q r : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ p<q ∧ q<r ∧ p∣n ∧ q∣n ∧ r∣n :=
  ⟨a,b,c, Nat.prime_of_mem_primeFactors ha, Nat.prime_of_mem_primeFactors hb,
    Nat.prime_of_mem_primeFactors hc, hab, hbc, Nat.dvd_of_mem_primeFactors ha,
    Nat.dvd_of_mem_primeFactors hb, Nat.dvd_of_mem_primeFactors hc⟩

lemma factor_pair_eq {n p q : ℕ} (hn : n ≠ 0) (hset : n.primeFactors = {p, q})
    (hpq : p < q) :
    ∃ p q e f : ℕ, p.Prime ∧ q.Prime ∧ p<q ∧ 0<e ∧ 0<f ∧ n=p^e*q^f := by
  have hpm : p ∈ n.primeFactors := by simp [hset]
  have hqm : q ∈ n.primeFactors := by simp [hset]
  have hp := Nat.prime_of_mem_primeFactors hpm
  have hq := Nat.prime_of_mem_primeFactors hqm
  refine ⟨p,q,_,_, hp,hq,hpq,
    hp.factorization_pos_of_dvd hn (Nat.dvd_of_mem_primeFactors hpm),
    hq.factorization_pos_of_dvd hn (Nat.dvd_of_mem_primeFactors hqm), ?_⟩
  simpa only [hset, Finset.prod_insert (show p ∉ ({q} : Finset ℕ) by simpa using hpq.ne),
    Finset.prod_singleton] using Nat.prod_primeFactors_pow_factorization hn

lemma factor_shapes {n : ℕ} (hn : 1 < n) :
    (∃ p e : ℕ, p.Prime ∧ 0<e ∧ n=p^e) ∨
    (∃ p q e f : ℕ, p.Prime ∧ q.Prime ∧ p<q ∧ 0<e ∧ 0<f ∧ n=p^e*q^f) ∨
    ∃ p q r : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ p<q ∧ q<r ∧ p∣n ∧ q∣n ∧ r∣n := by
  have hn0 : n ≠ 0 := by omega
  have hcpos : 0 < n.primeFactors.card := by
    obtain ⟨p, hp,hd⟩ := Nat.exists_prime_and_dvd (by omega : n ≠ 1)
    exact Finset.card_pos.mpr ⟨p, Nat.mem_primeFactors.mpr ⟨hp,hd,hn0⟩⟩
  rcases lt_trichotomy n.primeFactors.card 2 with h | h | h
  · obtain ⟨p,hp⟩ := Finset.card_eq_one.mp (show n.primeFactors.card = 1 by omega)
    have hm : p ∈ n.primeFactors := by simp [hp]
    have hpp := Nat.prime_of_mem_primeFactors hm
    exact Or.inl ⟨p,_,hpp,hpp.factorization_pos_of_dvd hn0 (Nat.dvd_of_mem_primeFactors hm),
      by simpa only [hp,Finset.prod_singleton] using Nat.prod_primeFactors_pow_factorization hn0⟩
  · obtain ⟨p,q,hpq,hs⟩ := Finset.card_eq_two.mp h
    right
    rcases lt_or_gt_of_ne hpq with hlt | hlt
    · exact Or.inl (factor_pair_eq hn0 hs hlt)
    · exact Or.inl (factor_pair_eq hn0 (hs.trans (Finset.pair_comm p q)) hlt)
  · obtain ⟨a,b,c,ha,hb,hc,hab,hac,hbc⟩ := Finset.two_lt_card_iff.mp h
    right
    right
    rcases lt_or_gt_of_ne hab with hab | hab <;> rcases lt_or_gt_of_ne hbc with hbc | hbc
    · exact three_factor_witnesses ha hb hc hab hbc
    · rcases lt_or_gt_of_ne hac with hac | hac
      · exact three_factor_witnesses ha hc hb hac hbc
      · exact three_factor_witnesses hc ha hb hac hab
    · rcases lt_or_gt_of_ne hac with hac | hac
      · exact three_factor_witnesses hb ha hc hab hac
      · exact three_factor_witnesses hb hc ha hbc hac
    · exact three_factor_witnesses hc hb ha hbc hab

lemma factor_shapes_two {n : ℕ} (hn : 1 < n) :
    (∃ p e : ℕ, p.Prime ∧ 0<e ∧ n=p^e) ∨
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p<q ∧ p∣n ∧ q∣n := by
  rcases factor_shapes hn with h | ⟨p,q,e,f,hp,hq,hpq,he,hf,rfl⟩ |
    ⟨p,q,r,hp,hq,_,hpq,_,hdp,hdq,_⟩
  · exact Or.inl h
  · exact Or.inr ⟨p,q,hp,hq,hpq, dvd_mul_of_dvd_left (dvd_pow_self _ he.ne') _,
      dvd_mul_of_dvd_right (dvd_pow_self _ hf.ne') _⟩
  · exact Or.inr ⟨p,q,hp,hq,hpq,hdp,hdq⟩

/- Upper bounds from local periods and the resulting restrictions on factors. -/

lemma period_congr {a b t : ℕ} (hab : a = b) (ha : root (ZMod a)^t = 1) :
    root (ZMod b)^t = 1 := hab ▸ ha

lemma prime_quarter {p : ℕ} (hp : p.Prime) (h2 : p ≠ 2) (h5 : p ≠ 5) :
    ∃ d : ℕ, 0 < d ∧ 2*d ≤ p+1 ∧ root (ZMod p)^(4*d) = 1 := by
  let : Fact p.Prime := ⟨hp⟩
  obtain ⟨v,hv⟩ := hp.odd_of_ne_two h2
  have hvpos := hp.two_le
  rcases period_at_prime p h2 h5 with h | h
  · refine ⟨v, by omega, by omega, period_of_dvd_exp h.1 ⟨2, ?_⟩⟩
    omega
  · obtain ⟨k,_,hk⟩ := h.2
    refine ⟨v+1, by omega, by omega, ?_⟩
    exact period_of_dvd_exp (pow_orderOf_eq_one _) ⟨k, by omega⟩

lemma quarter_crt {a b d e : ℕ} (hc : a.Coprime b)
    (ha : root (ZMod a)^(4*d) = 1) (hb : root (ZMod b)^(4*e) = 1) :
    root (ZMod (a*b))^(4*(d*e)) = 1 := by
  exact period_crt hc (period_of_dvd_exp ha ⟨e, by ring⟩)
    (period_of_dvd_exp hb ⟨d, by ring⟩)

lemma quarter_adjoin {a p d : ℕ} (hp : p.Prime) (h2 : p ≠ 2) (h5 : p ≠ 5)
    (hd : 0 < d) (ha : root (ZMod a)^(4*d) = 1) :
    ∃ e : ℕ, 0 < e ∧ e ≤ d*p ∧ root (ZMod (a*p))^(4*e) = 1 := by
  by_cases hpa : p ∣ a
  · refine ⟨d*p, Nat.mul_pos hd hp.pos, le_rfl, period_iff.mpr ?_⟩
    have h := period_iff.mp ha
    have hpd := (map_dvd (Nat.castRingHom (FibRing ℤ)) hpa).trans h
    have hh := lift_one_step p (a : FibRing ℤ) (root ℤ ^ (4*d)) hpd h
    rw [Nat.cast_mul, mul_comm (a : FibRing ℤ), ← pow_mul] at *
    simpa only [Nat.mul_assoc] using hh
  · have hc := (hp.coprime_iff_not_dvd.mpr hpa).symm
    obtain ⟨e,he,he',hper⟩ := prime_quarter hp h2 h5
    exact ⟨d*e, Nat.mul_pos hd he, Nat.mul_le_mul_left d (by omega), quarter_crt hc ha hper⟩

lemma quarter_extend {m a d : ℕ} (hm : 0 < m) (h2 : ¬2 ∣ m) (h5 : ¬5 ∣ m)
    (hd : 0 < d) (ha : root (ZMod a)^(4*d) = 1) :
    ∃ e : ℕ, 0 < e ∧ e ≤ d*m ∧ root (ZMod (a*m))^(4*e) = 1 := by
  induction m using Nat.strong_induction_on generalizing a d with
  | h m ih =>
    by_cases hm1 : m = 1
    · exact ⟨d,hd,by simp [hm1],period_congr (by simp [hm1]) ha⟩
    obtain ⟨p,hp,hpm⟩ := Nat.exists_prime_and_dvd hm1
    obtain ⟨k,hk⟩ := hpm
    have hkpos : 0 < k := by contrapose! hm; simp [hk, show k = 0 by omega]
    have hklt : k < m := by nlinarith [hp.two_le]
    have h2p : p ≠ 2 := fun H => h2 (H ▸ ⟨k,hk⟩)
    have h5p : p ≠ 5 := fun H => h5 (H ▸ ⟨k,hk⟩)
    have hkm : k ∣ m := ⟨p, by rw [hk, Nat.mul_comm]⟩
    obtain ⟨e,he,hle,hper⟩ := quarter_adjoin hp h2p h5p hd ha
    obtain ⟨f,hf,hfle,hfp⟩ := ih k hklt hkpos (fun H => h2 (H.trans hkm))
      (fun H => h5 (H.trans hkm)) he hper
    refine ⟨f,hf,?_,?_⟩
    · simpa only [hk,Nat.mul_assoc] using hfle.trans (Nat.mul_le_mul_right k hle)
    · exact period_congr (by rw [hk,Nat.mul_assoc]) hfp

lemma odd_local_ratio {n a d : ℕ} (hn : 1000 < n) (h2 : ¬2 ∣ n) (h5 : ¬5 ∣ n)
    (hl : OMA.S_oeis_a214796.IsA214795 n (n-8)) (hd : 0 < d) (had : a ∣ n)
    (ha : root (ZMod a)^(4*d) = 1) : 999*a ≤ 4000*d := by
  obtain ⟨m,hm⟩ := had
  have hmn : m ∣ n := ⟨a, by rw [hm, Nat.mul_comm]⟩
  have hpos : 0 < m := by contrapose! hn; simp [hm,show m=0 by omega]
  obtain ⟨e,he,hel,hper⟩ := quarter_extend hpos (fun H => h2 (H.trans hmn))
    (fun H => h5 (H.trans hmn)) hd ha
  have hpn := period_congr hm.symm hper
  have hlow := period_lower (period_gt_eight (by omega : 21 < n) (by omega) hpn)
    (by omega) hpn hl
  have hh : 999*n ≤ 4000*(d*m) := by omega
  rw [hm] at hh
  exact Nat.le_of_mul_le_mul_right (by simpa only [Nat.mul_assoc] using hh) hpos

lemma even_local_ratio {m a d : ℕ} (hn : 1000 < 2*m) (h2 : ¬2 ∣ m) (h5 : ¬5 ∣ m)
    (hl : OMA.S_oeis_a214796.IsA214795 (2*m) (2*m-8)) (hd : 0 < d) (had : a ∣ m)
    (ha : root (ZMod (2*a))^(4*d) = 1) : 99*a ≤ 100*d := by
  obtain ⟨s,hs⟩ := had
  have hsm : s ∣ m := ⟨a, by rw [hs, Nat.mul_comm]⟩
  have hpos : 0 < s := by contrapose! hn; simp [hs,show s=0 by omega]
  obtain ⟨e,he,hel,hper⟩ := quarter_extend hpos (fun H => h2 (H.trans hsm))
    (fun H => h5 (H.trans hsm)) hd ha
  have hpn := period_congr (show 2*a*s=2*m by rw [hs,Nat.mul_assoc]) hper
  have hlow := even_period_lower (period_gt_eight (by omega : 21 < 2*m) (by omega) hpn)
    (by omega) (by exact ⟨m,by omega⟩) hpn hl
  have hh : 99*m ≤ 100*(d*s) := by omega
  rw [hs] at hh
  exact Nat.le_of_mul_le_mul_right (by simpa only [Nat.mul_assoc] using hh) hpos

lemma local_order_full {n p k : ℕ} (hn : 1000 < n) (h2 : ¬2 ∣ n) (h5 : ¬5 ∣ n)
    (hl : OMA.S_oeis_a214796.IsA214795 n (n-8)) (hp : p.Prime) (hd : p^(k+1) ∣ n) :
    p^k ∣ orderOf (root (ZMod (p^(k+1)))) := by
  cases k with
  | zero => simp
  | succ k =>
    have hpn : p ∣ n := (dvd_pow_self p (by omega)).trans hd
    have hp2 : p ≠ 2 := fun H => h2 (H ▸ hpn)
    have hp5 : p ≠ 5 := fun H => h5 (H ▸ hpn)
    obtain ⟨d,hdpos,hdle,hper⟩ := prime_quarter hp hp2 hp5
    have hu := orderOf_dvd_of_pow_eq_one (period_lift hper (k+1))
    obtain ⟨s,t,hs,ht,hst⟩ := exists_dvd_and_dvd_of_dvd_mul hu
    obtain ⟨i,hi,rfl⟩ := (Nat.dvd_prime_pow hp).mp hs
    by_contra hbad
    have hik : i ≤ k := by
      by_contra! H
      have heq : i = k+1 := by omega
      exact hbad (hst ▸ heq ▸ dvd_mul_right _ _)
    have hnew : root (ZMod (p^(k+1+1)))^(4*(p^k*d)) = 1 := by
      apply orderOf_dvd_iff_pow_eq_one.mp
      rw [hst, show 4*(p^k*d)=p^k*(4*d) by ring]
      exact mul_dvd_mul (pow_dvd_pow p hik) ht
    have hlow := odd_local_ratio hn h2 h5 hl (Nat.mul_pos (pow_pos hp.pos _) hdpos) hd hnew
    have bnd : (999*(p*p))*(p^k) ≤ (4000*d)*(p^k) := by
      simpa only [pow_succ, mul_assoc,mul_comm,mul_left_comm] using hlow
    have hc := Nat.le_of_mul_le_mul_right bnd (pow_pos hp.pos k)
    have hp3 : 3 ≤ p := by have := hp.two_le; omega
    nlinarith [Nat.mul_le_mul_right p hp3]

lemma odd_no_three {n p q r : ℕ} (hn : 1000 < n) (h2 : ¬2 ∣ n) (h5 : ¬5 ∣ n)
    (hl : OMA.S_oeis_a214796.IsA214795 n (n-8)) (hp : p.Prime) (hq : q.Prime)
    (hr : r.Prime) (hpq : p < q) (hqr : q < r) (hdp : p ∣ n) (hdq : q ∣ n)
    (hdr : r ∣ n) : False := by
  have get {z : ℕ} (hz : z.Prime) (hdz : z ∣ n) :=
    prime_quarter hz (fun H => h2 (H ▸ hdz)) (fun H => h5 (H ▸ hdz))
  obtain ⟨d,hdpos,hdle,hpd⟩ := get hp hdp
  obtain ⟨e,hepos,hele,hpe⟩ := get hq hdq
  obtain ⟨f,hfpos,hfle,hpf⟩ := get hr hdr
  have hp3 : 3 ≤ p := by have := hp.two_le; exact lt_of_le_of_ne this (fun H => h2 (H ▸ hdp))
  have hq5 : 5 ≤ q := by
    have h4 : q ≠ 4 := fun H => (by decide : ¬ Nat.Prime 4) (H ▸ hq)
    omega
  have hc1 := (Nat.coprime_primes hp hq).mpr hpq.ne
  have hc2 : (p*q).Coprime r := Nat.coprime_mul_iff_left.mpr
    ⟨(Nat.coprime_primes hp hr).mpr (lt_trans hpq hqr).ne,
      (Nat.coprime_primes hq hr).mpr hqr.ne⟩
  have hperiod := quarter_crt hc2 (quarter_crt hc1 hpd hpe) hpf
  have hlow := odd_local_ratio hn h2 h5 hl (by positivity : 0 < d*e*f)
    (hc2.mul_dvd_of_dvd_of_dvd (hc1.mul_dvd_of_dvd_of_dvd hdp hdq) hdr) hperiod
  have hh := Nat.mul_le_mul (Nat.mul_le_mul (show 3*d ≤ 2*p by omega)
    (show 5*e ≤ 3*q by omega)) (show 5*f ≤ 3*r by omega)
  nlinarith [Nat.mul_pos (Nat.mul_pos hp.pos hq.pos) hr.pos]

lemma seven_le_prime {p m : ℕ} (hp : p.Prime) (hd : p ∣ m) (h2 : ¬2 ∣ m)
    (h3 : ¬3 ∣ m) (h5 : ¬5 ∣ m) : 7 ≤ p := by
  by_contra! h
  interval_cases p <;> contradiction

lemma even_no_two {m p q : ℕ} (hn : 1000 < 2*m) (h2 : ¬2 ∣ m) (h3 : ¬3 ∣ m)
    (h5 : ¬5 ∣ m) (hl : OMA.S_oeis_a214796.IsA214795 (2*m) (2*m-8))
    (hp : p.Prime) (hq : q.Prime) (hpq : p < q) (hdp : p ∣ m) (hdq : q ∣ m) : False := by
  have hp7 := seven_le_prime hp hdp h2 h3 h5
  have hq7 := seven_le_prime hq hdq h2 h3 h5
  obtain ⟨d,hdpos,hdle,hpd⟩ := prime_quarter hp (by omega) (by omega)
  obtain ⟨e,hepos,hele,hpe⟩ := prime_quarter hq (by omega) (by omega)
  have hc1 := (Nat.coprime_primes hp hq).mpr hpq.ne
  have hc2 : Nat.Coprime 2 (p*q) := Nat.coprime_mul_iff_right.mpr
    ⟨(Nat.coprime_primes Nat.prime_two hp).mpr (by omega),
      (Nat.coprime_primes Nat.prime_two hq).mpr (by omega)⟩
  have hper2 : root (ZMod 2)^(4*3) = 1 := by
    exact period_succ_iff.mpr (by decide : Nat.ModEq 2 (Nat.fib 11) 1 ∧ Nat.ModEq 2 (Nat.fib 12) 0)
  have hper := quarter_crt hc2 hper2 (quarter_crt hc1 hpd hpe)
  have hlow := even_local_ratio hn h2 h5 hl (by positivity : 0 < 3*(d*e))
    (hc1.mul_dvd_of_dvd_of_dvd hdp hdq) hper
  have hh := Nat.mul_le_mul (show 7*d ≤ 4*p by omega) (show 7*e ≤ 4*q by omega)
  nlinarith [Nat.mul_pos hp.pos hq.pos]

lemma odd_decomposition {n : ℕ} (hn : 1000 < n) (h2 : ¬2 ∣ n) (h5 : ¬5 ∣ n)
    (hl : OMA.S_oeis_a214796.IsA214795 n (n-8)) :
    (∃ p e : ℕ, p.Prime ∧ 0<e ∧ n=p^e) ∨
    (∃ p q e f : ℕ, p.Prime ∧ q.Prime ∧ p<q ∧ 0<e ∧ 0<f ∧ n=p^e*q^f) := by
  rcases factor_shapes (by omega : 1 < n) with h | h | ⟨p,q,r,hp,hq,hr,hpq,hqr,hdp,hdq,hdr⟩
  · exact Or.inl h
  · exact Or.inr h
  · exact (odd_no_three hn h2 h5 hl hp hq hr hpq hqr hdp hdq hdr).elim

lemma even_decomposition {m : ℕ} (hn : 1000 < 2*m) (h2 : ¬2 ∣ m) (h3 : ¬3 ∣ m)
    (h5 : ¬5 ∣ m) (hl : OMA.S_oeis_a214796.IsA214795 (2*m) (2*m-8)) :
    ∃ p e : ℕ, p.Prime ∧ 0<e ∧ m=p^e := by
  rcases factor_shapes_two (by omega : 1 < m) with h | ⟨p,q,hp,hq,hpq,hdp,hdq⟩
  · exact h
  · exact (even_no_two hn h2 h3 h5 hl hp hq hpq hdp hdq).elim

/- Even candidates with one odd prime factor. -/

lemma star_root {R : Type*} [CommRing R] : star (root R) = 1-root R := by
  apply QuadraticAlgebra.ext <;> simp [root, QuadraticAlgebra.re_one, QuadraticAlgebra.im_one]

lemma eleven_split : root (ZMod 11)^11 = root (ZMod 11) := by
  apply QuadraticAlgebra.ext <;> decide +kernel

lemma iterated_frobenius {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) (hp5 : p ≠ 5) (e : ℕ) :
    root (ZMod p)^(p^e) = root (ZMod p) ∨
      p ≠ 11 ∧ root (ZMod p)^(p^e) = star (root (ZMod p)) := by
  let x := root (ZMod p)
  change x ^ (p^e) = x ∨ p ≠ 11 ∧ x ^ (p^e) = star x
  by_cases hs : x^p = x
  · left
    induction e with
    | zero => simp
    | succ e ih => rw [pow_succ, pow_mul, ih, hs]
  · have hn : x^p = star x := by
      rw [star_root]
      exact (root_frobenius p hp2 hp5).resolve_left hs
    have h11 : p ≠ 11 := by
      rintro rfl
      exact hs eleven_split
    induction e with
    | zero => left; simp
    | succ e ih =>
      rw [pow_succ, pow_mul]
      rcases ih with h | ⟨_,h⟩
      · exact Or.inr ⟨h11, by rw [h, hn]⟩
      · left
        rw [h, ← star_pow, hn, star_star]

lemma even_im_candidates {p e : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) (hp5 : p ≠ 5)
    (hn : 9 ≤ 2*p^e) :
    (root (ZMod p)^(2*p^e-9)).im = 13 ∨
    p ≠ 11 ∧ (root (ZMod p)^(2*p^e-9)).im = 89 := by
  let x := root (ZMod p)
  let w := x-1
  have hw : x*w = 1 := root_mul_pred
  have hq : x^(2*p^e-9) = x^(2*p^e) * w^9 := by
    rw [← Nat.sub_add_cancel hn] at ⊢
    simp only [Nat.add_sub_cancel, pow_add, mul_assoc, ← mul_pow, hw, one_pow, mul_one]
  have hpow : x^(2*p^e) = (x^(p^e))^2 := by rw [← pow_mul, Nat.mul_comm]
  rw [hpow] at hq
  change (x^(2*p^e-9)).im = 13 ∨ p ≠ 11 ∧ (x^(2*p^e-9)).im = 89
  rcases iterated_frobenius hp2 hp5 e with h | ⟨hp,h⟩
  · left
    change x^(p^e) = x at h
    rw [h] at hq
    have he : x^2 * w^9 = w^7 := by
      calc
        x^2*w^9 = (x*w)^2*w^7 := by ring
        _ = _ := by simp [hw]
    rw [hq, he]
    norm_num [w, x, root, pow_succ, QuadraticAlgebra.re_mul, QuadraticAlgebra.im_mul,
      QuadraticAlgebra.re_one, QuadraticAlgebra.im_one]
  · refine ⟨hp, ?_⟩ |> Or.inr
    change x^(p^e) = star x at h
    have hs : star x = -w := by dsimp [x,w]; rw [star_root]; ring
    rw [h,hs] at hq
    have he : (-w)^2 * w^9 = w^11 := by ring
    rw [hq,he]
    norm_num [w, x, root, pow_succ, QuadraticAlgebra.re_mul, QuadraticAlgebra.im_mul,
      QuadraticAlgebra.re_one, QuadraticAlgebra.im_one]

lemma even_power_impossible {p e : ℕ} (hp : Nat.Prime p) (he : 0 < e) (h7 : 7 ≤ p)
    (hn : 1000 < 2*p^e) (hl : OMA.S_oeis_a214796.IsA214795 (2*p^e) (2*p^e-8)) : False := by
  have : Fact p.Prime := ⟨hp⟩
  have hdiv : p ∣ 2*p^e := dvd_mul_of_dvd_right (dvd_pow_self p he.ne') _
  have hf := hit_iff.mp (hdiv.trans (hit_of_least hl))
  rw [fibPair_first, ← im_pow_fib] at hf
  have h17 : p = 17 := by
    rcases even_im_candidates (e := e) (p := p) (by omega) (by omega) (by omega) with h | ⟨hc,h⟩
    · rw [h] at hf
      have hd : p ∣ 34 := (ZMod.natCast_eq_zero_iff 34 p).mp (by push_cast; linear_combination hf)
      have hsmall : ∀ q : Fin 35, q.val.Prime → 7 ≤ q.val → q.val ∣ 34 → q.val = 17 := by decide +kernel
      exact hsmall ⟨p, by have := Nat.le_of_dvd (by decide : 0<34) hd; omega⟩ hp h7 hd
    · rw [h] at hf
      have hd : p ∣ 110 := (ZMod.natCast_eq_zero_iff 110 p).mp (by push_cast; linear_combination hf)
      have hsmall : ∀ q : Fin 111, q.val.Prime → 7 ≤ q.val → q.val ∣ 110 → q.val = 11 := by decide +kernel
      exact (hc (hsmall ⟨p, by have := Nat.le_of_dvd (by decide : 0<110) hd; omega⟩ hp h7 hd)).elim
  subst p
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero he.ne'
  let T := 17^k * 36
  have h2 : root (ZMod 2)^T = 1 := by
    apply period_of_dvd_exp (root_period_of_pair (T := 3) (by decide) (by decide +kernel))
    exact dvd_mul_of_dvd_right (by decide : 3 ∣ 36) _
  have hpow : root (ZMod (17^(k+1)))^T = 1 :=
    period_lift (root_period_of_pair (T := 36) (by decide) (by decide +kernel)) k
  have hper := period_crt ((by decide : Nat.Coprime 2 17).pow_right (k+1)) h2 hpow
  have ht : 0 < T := by dsimp [T]; positivity
  have hlow := even_period_lower (period_gt_eight (by omega) ht hper) (by omega)
    (even_two_mul _) hper hl
  dsimp [T] at hlow
  rw [pow_succ] at hn hlow
  omega

/- The determinant obstruction at repeated odd primes. -/

lemma local_hit {n d j : ℕ} (hd : d ∣ n) (hh : n ∣ Nat.fib j + 21) :
    ((root (ZMod d))^j).im = -21 := by
  rw [im_pow_fib]
  have hz := (ZMod.natCast_eq_zero_iff (Nat.fib j + 21) d).mpr (hd.trans hh)
  push_cast at hz
  linear_combination hz

lemma root_re_cast_int {m t : ℕ} :
    (((root ℤ ^ t).re : ℤ) : ZMod m) = (root (ZMod m)^t).re := by
  let f := fibRingMap (Int.castRingHom (ZMod m))
  have h : f (root ℤ ^ t) = root (ZMod m)^t := by simp [f, fibRingMap_root]
  exact congrArg QuadraticAlgebra.re h

lemma local_det_dvd {n j : ℕ} (hjev : Even j) (hh : n ∣ Nat.fib j + 21) :
    (n : ℤ) ∣ ((root ℤ ^ j).re - 34) * ((root ℤ ^ j).re + 13) := by
  have hnrm : (root (ZMod n)^j).norm = 1 := by
    rw [map_pow, show (root (ZMod n)).norm = -1 by simp [root, QuadraticAlgebra.norm_def],
      hjev.neg_one_pow]
  apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp
  push_cast
  rw [root_re_cast_int]
  exact determinant_factor _ hnrm (local_hit dvd_rfl hh)

lemma local_det_period {d j : ℕ} (hj : 8 ≤ j) (hh : d ∣ Nat.fib j + 21)
    (hd : (d : ℤ) ∣ (root ℤ ^ j).re - 34 ∨ (d : ℤ) ∣ (root ℤ ^ j).re + 13) :
    root (ZMod d)^(j+8) = 1 ∨ root (ZMod d)^(2*(j-8)) = 1 := by
  have hr : (root (ZMod d)^j).re = 34 ∨ (root (ZMod d)^j).re = -13 := by
    rcases hd with ha | hb
    · left
      have h := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr ha
      push_cast at h
      rw [root_re_cast_int] at h
      exact sub_eq_zero.mp h
    · right
      have h := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr hb
      push_cast at h
      rw [root_re_cast_int] at h
      linear_combination h
  rcases determinant_period_cases j hj (local_hit dvd_rfl hh) hr with ha | hb
  · exact Or.inl ha
  · right
    rw [Nat.mul_comm, pow_mul, hb]
    ring

lemma odd_n_det_full {n p k : ℕ} (hp : Nat.Prime p) (hp47 : p ≠ 47)
    (hodd : Odd n) (hn : 21 < n) (hd : p^k ∣ n) (hh : n ∣ Nat.fib (n-9) + 21) :
    root (ZMod (p^k))^(n-1) = 1 ∨ root (ZMod (p^k))^(2*(n-17)) = 1 := by
  let j := n-9
  let y := (root ℤ ^ j).re
  have hje : Even j := by
    obtain ⟨w, hw⟩ := hodd
    exact ⟨w-4, by dsimp [j]; omega⟩
  have hab : (p : ℤ)^k ∣ (y - 34)*(y + 13) := by
    have hdn : (p : ℤ)^k ∣ (n : ℤ) := by exact_mod_cast hd
    exact hdn.trans (local_det_dvd hje hh)
  have hor := split_power (p := (p : ℤ)) (a := y - 34) (b := y + 13)
    (Nat.prime_iff_prime_int.mp hp) k (by
      rw [show y-34-(y+13) = -47 by ring, dvd_neg]
      have hp' : ¬ p ∣ 47 := fun h => hp47 ((Nat.prime_dvd_prime_iff_eq hp (by decide)).mp h)
      exact_mod_cast hp') hab
  have hdp : ((p^k : ℕ) : ℤ) ∣ y-34 ∨ ((p^k : ℕ) : ℤ) ∣ y+13 := by simpa using hor
  have H := local_det_period (d := p^k) (j := j) (by dsimp [j]; omega) (hd.trans hh) hdp
  simpa only [show j+8 = n-1 by dsimp [j]; omega, show j-8 = n-17 by dsimp [j]; omega] using H

lemma odd_n_det_47 {n k : ℕ} (hodd : Odd n) (hn : 21 < n)
    (hd : 47^(k+1) ∣ n) (hh : n ∣ Nat.fib (n-9) + 21) :
    root (ZMod (47^k))^(n-1) = 1 ∨ root (ZMod (47^k))^(2*(n-17)) = 1 := by
  let j := n-9
  let y := (root ℤ ^ j).re
  have hje : Even j := by
    obtain ⟨w, hw⟩ := hodd
    exact ⟨w-4, by dsimp [j]; omega⟩
  have hab : (47 : ℤ)^(k+1) ∣ (y - 34)*(y + 13) := by
    have hdn : (47 : ℤ)^(k+1) ∣ (n : ℤ) := by exact_mod_cast hd
    exact hdn.trans (local_det_dvd hje hh)
  have hor := split_power_lose_one (p := (47 : ℤ)) (a := y - 34) (b := y + 13)
    (by norm_num) k (by rw [show y-34-(y+13) = -47 by ring]; norm_num) hab
  have hdp : ((47^k : ℕ) : ℤ) ∣ y-34 ∨ ((47^k : ℕ) : ℤ) ∣ y+13 := by simpa using hor
  have hd' : 47^k ∣ n := (pow_dvd_pow 47 (by omega : k ≤ k+1)).trans hd
  have H := local_det_period (d := 47^k) (j := j) (by dsimp [j]; omega) (hd'.trans hh) hdp
  simpa only [show j+8 = n-1 by dsimp [j]; omega, show j-8 = n-17 by dsimp [j]; omega] using H

lemma cofactor_obstruction {n d : ℕ} (hn : 21 < n) (hd : d ∣ n)
    (hp : d ∣ n-1 ∨ d ∣ 2*(n-17)) : d ∣ 34 := by
  rcases hp with ha | hb
  · have h1 := Nat.dvd_sub hd ha
    rw [show n-(n-1) = 1 by omega] at h1
    exact h1.trans (one_dvd _)
  · have h2 := Nat.dvd_sub (hd.trans (dvd_mul_left n 2)) hb
    simpa only [show 2*n - 2*(n-17) = 34 by omega] using h2

lemma repeated_prime_restriction {n p e : ℕ} (hodd : Odd n) (hn : 21 < n)
    (hh : n ∣ Nat.fib (n-9) + 21) (hp : Nat.Prime p) (hp2 : p ≠ 2) (he : 2 ≤ e)
    (hd : p^e ∣ n) (ht : p^(e-1) ∣ orderOf (root (ZMod (p^e)))) :
    (p = 17 ∨ p = 47) ∧ e = 2 := by
  rcases e with _ | _ | k <;> try omega
  by_cases h47 : p = 47
  · subst p
    refine ⟨Or.inr rfl, ?_⟩
    by_contra hne
    cases k with
    | zero => simp at hne
    | succ l =>
      have hor := odd_n_det_47 (k := l+2) hodd hn hd hh
      have h47n : 47 ∣ n := (dvd_pow_self _ (by omega)).trans hd
      have h47sq : 47^2 ∣ orderOf (root (ZMod (47^(l+3)))) :=
        (pow_dvd_pow _ (by omega : 2 ≤ l+3-1)).trans ht
      have step {s : ℕ} (hs : root (ZMod (47^(l+2)))^s = 1) : 47 ∣ s := by
        have hbig := period_lift_step (p := 47) (k := l+1) hs
        have hdiv := h47sq.trans (orderOf_dvd_of_pow_eq_one hbig)
        obtain ⟨w,hw⟩ := hdiv
        exact ⟨w, by omega⟩
      have h34 := cofactor_obstruction hn h47n (hor.imp step step)
      norm_num at h34
  · have hor := odd_n_det_full hp h47 hodd hn hd hh
    have hdiv : p^(k+1) ∣ 34 := cofactor_obstruction hn
      ((pow_dvd_pow _ (by omega : k+1 ≤ k+2)).trans hd)
      (hor.imp (fun h => ht.trans (orderOf_dvd_of_pow_eq_one h))
        (fun h => ht.trans (orderOf_dvd_of_pow_eq_one h)))
    have hp34 := (dvd_pow_self p (by omega : k+1 ≠ 0)).trans hdiv
    rw [show 34 = 2*17 by decide, hp.dvd_mul] at hp34
    have h17 : p = 17 := hp34.elim
      (fun h => False.elim (hp2 ((Nat.prime_dvd_prime_iff_eq hp (by decide)).mp h)))
      ((Nat.prime_dvd_prime_iff_eq hp (by decide)).mp)
    subst p
    refine ⟨Or.inl rfl, ?_⟩
    by_contra hne
    have hsq := (pow_dvd_pow 17 (by omega : 2 ≤ k+1)).trans hdiv
    norm_num at hsq

/- Period divisibilities for a prime and its cofactor. -/

lemma pair_minus_ne {q : ℕ} (hq : q.Prime) (h2 : q ≠ 2) :
    (1 : FibRing (ZMod q)) ≠ -1 := by
  intro H
  have h : (1 : ZMod q) = -1 := by
    simpa only [QuadraticAlgebra.re_one, QuadraticAlgebra.re_neg] using congrArg QuadraticAlgebra.re H
  have hz : ((2 : ℕ) : ZMod q) = 0 := by push_cast; linear_combination h
  exact h2 ((Nat.prime_dvd_prime_iff_eq hq (by decide : Nat.Prime 2)).mp
    ((ZMod.natCast_eq_zero_iff _ _).mp hz))

lemma pair_order_even {q : ℕ} (hq : q.Prime) (h2 : q ≠ 2) : 2 ∣ (orderOf (root (ZMod q))) := by
  by_contra hn
  have ho : Odd ((orderOf (root (ZMod q)))) := Nat.not_even_iff_odd.mp (by simpa [even_iff_two_dvd] using hn)
  have h := congrArg QuadraticAlgebra.norm (pow_orderOf_eq_one (root (ZMod q)))
  have hr : (root (ZMod q)).norm = -1 := by simp [QuadraticAlgebra.norm_def, root]
  change (QuadraticAlgebra.norm ((root (ZMod q)) ^ (orderOf (root (ZMod q))))) = _ at h
  rw [map_pow, hr, ho.neg_one_pow, map_one] at h
  exact pair_minus_ne hq h2 (QuadraticAlgebra.ext (by simpa only [QuadraticAlgebra.re_one, QuadraticAlgebra.re_neg] using h.symm) (by simp only [QuadraticAlgebra.im_one, QuadraticAlgebra.im_neg, neg_zero]))

lemma pair_period_info {c q : ℕ} (hc : Odd c) (hc1 : 1 ≤ c) (hq : q.Prime)
    (hq2 : q ≠ 2) (hq5 : q ≠ 5) (hn : 17 ≤ c*q)
    (hit : c*q ∣ Nat.fib (c*q-9) + 21) :
    ((orderOf (root (ZMod q))) ∣ q-1 ∧ ((orderOf (root (ZMod q))) ∣ c-1 ∨ c ≠ 17 ∧ (orderOf (root (ZMod q))) ∣ 2*Nat.dist c 17)) ∨
    ((∃ k : ℕ, Odd k ∧ 2*(q+1) = (orderOf (root (ZMod q)))*k) ∧
      ((orderOf (root (ZMod q))) ∣ 2*(c+1) ∨ (orderOf (root (ZMod q))) ∣ c+17)) := by
  let : Fact q.Prime := ⟨hq⟩
  let x := root (ZMod q)
  have him : (x^(c*q-9)).im = -21 := by
    rw [im_pow_fib]
    have h := (ZMod.natCast_eq_zero_iff _ q).mpr ((dvd_mul_left q c).trans hit)
    push_cast at h
    linear_combination h
  have hev : Even (c*q-9) := by
    have ho := hc.mul (hq.odd_of_ne_two hq2)
    obtain ⟨a,ha⟩ := ho
    exact ⟨a-4, by omega⟩
  have hnorm : (x^(c*q-9)).norm = 1 := by
    have hx : x.norm = -1 := by simp [x, root, QuadraticAlgebra.norm_def]
    rw [map_pow, hx, hev.neg_one_pow]
  have hd := periodic_or_antiperiodic_mod_prime q (c*q-9) (by omega) him hnorm
  change x^((c*q-9)+8) = 1 ∨ x^(c*q-9-8) = -1 at hd
  rw [show c*q-9+8 = c*q-1 by omega, show c*q-9-8 = c*q-17 by omega] at hd
  rcases period_at_prime q hq2 hq5 with ⟨hs, hso⟩ | ⟨hs, hk⟩
  · left
    refine ⟨hso, ?_⟩
    change x^(q-1) = 1 at hs
    have hs' : x^(c*(q-1)) = 1 := by rw [Nat.mul_comm, pow_mul, hs, one_pow]
    have hpos := Nat.pos_of_dvd_of_pos hso (show 0<q-1 by have := hq.two_le; omega)
    have hfinite : IsOfFinOrder x := orderOf_pos_iff.mp hpos
    have hbase : c*(q-1) + c = c*q := by
      rw [← Nat.mul_succ, show (q-1).succ = q by have := hq.one_le; omega]
    rcases hd with hd | hd
    · left
      apply orderOf_dvd_of_pow_eq_one (x := x)
      have he : c*q-1 = c*(q-1) + (c-1) := by omega
      rwa [he, pow_add, hs', one_mul] at hd
    · have heq : x^c = -(x^17) := by
        calc
          x^c = x^(c*q) := by rw [← hbase, pow_add, hs', one_mul]
          _ = -(x^17) := by rw [← Nat.sub_add_cancel hn, pow_add, hd, neg_one_mul]
      have hnoteq : c ≠ 17 := by
        rintro rfl
        have hu : IsUnit (x^17) := (IsUnit.of_mul_eq_one (x-1) (root_mul_pred (R := ZMod q))).pow _
        have he : (1 : FibRing (ZMod q))*x^17 = (-1)*x^17 := by simpa using heq
        exact pair_minus_ne hq hq2 ((hu.mul_left_inj).mp he)
      right
      refine ⟨hnoteq, ?_⟩
      have hsq : x^(2*c) = x^(2*17) := by
        rw [Nat.mul_comm 2 c, Nat.mul_comm 2 17, pow_mul, pow_mul, heq, neg_sq]
      have hm := hfinite.pow_eq_pow_iff_modEq.mp hsq
      rcases le_total c 17 with h | h
      · rw [Nat.dist_eq_sub_of_le h, Nat.mul_sub]
        exact (Nat.modEq_iff_dvd' (by omega)).mp hm
      · rw [Nat.dist_eq_sub_of_le_right h, Nat.mul_sub]
        exact (Nat.modEq_iff_dvd' (by omega)).mp hm.symm
  · right
    refine ⟨hk, ?_⟩
    change x^(q+1) = -1 at hs
    have he : x^(c*q+c) = -1 := by
      rw [← Nat.mul_succ, Nat.mul_comm, pow_mul, hs, hc.neg_one_pow]
    rcases hd with hd | hd
    · left
      apply orderOf_dvd_of_pow_eq_one (x := x)
      have hneg : x^(c+1) = -1 := by
        rwa [show c*q+c = (c*q-1)+(c+1) by omega, pow_add, hd, one_mul] at he
      rw [Nat.mul_comm, pow_mul, hneg]
      ring
    · right
      apply orderOf_dvd_of_pow_eq_one (x := x)
      rwa [show c*q+c = (c*q-17)+(c+17) by omega, pow_add, hd, neg_one_mul, neg_inj] at he

/- Eliminating the squarefree odd composites. -/

def PairInfo (c q t : ℕ) : Prop :=
  (t ∣ q-1 ∧ (t ∣ c-1 ∨ c ≠ 17 ∧ t ∣ 2*Nat.dist c 17)) ∨
  ((∃ k : ℕ, Odd k ∧ 2*(q+1) = t*k) ∧ (t ∣ 2*(c+1) ∨ t ∣ c+17))

lemma pair_order_range {c q t : ℕ} (h : PairInfo c q t) (hq : 2 ≤ q) :
    0 < t ∧ t ≤ 2*(q+1) := by
  rcases h with ⟨hs,_⟩ | ⟨⟨k,_,hk⟩,_⟩
  · have h1 := Nat.pos_of_dvd_of_pos hs (show 0<q-1 by omega)
    have h2 := Nat.le_of_dvd (show 0<q-1 by omega) hs
    omega
  · have hd : t ∣ 2*(q+1) := ⟨k,hk⟩
    exact ⟨Nat.pos_of_dvd_of_pos hd (by omega), Nat.le_of_dvd (by omega) hd⟩

lemma pair_lower_product {p q a b : ℕ} (hcop : p.Coprime q)
    (hn : 1000 < p*q) (hl : OMA.S_oeis_a214796.IsA214795 (p*q) (p*q-8))
    (ha : root (ZMod p)^a = 1) (hb : root (ZMod q)^b = 1)
    (hap : 0<a) (hbp : 0<b) (hae : 2 ∣ a) (hbe : 2 ∣ b) :
    2*(p*q-1) ≤ a*b := by
  have h := period_crt hcop (period_of_dvd_exp ha (Nat.dvd_lcm_left a b))
    (period_of_dvd_exp hb (Nat.dvd_lcm_right a b))
  have hfirst := period_lower (period_gt_eight (by omega) (Nat.lcm_pos hap hbp) h) (by omega) h hl
  have hg : 2 ≤ Nat.gcd a b := Nat.le_of_dvd (Nat.gcd_pos_of_pos_left b hap) (Nat.dvd_gcd hae hbe)
  exact (Nat.mul_le_mul hg hfirst).trans_eq (Nat.gcd_mul_lcm a b)

lemma pair_full_nonsplit {p q a b k : ℕ} (hp : 3≤p) (hq : 3≤q) (hn : 1000<p*q)
    (hl : 2*(p*q-1) ≤ a*b) (hb : b ≤ 2*(q+1))
    (hk : Odd k) (he : 2*(p+1) = a*k) : a = 2*(p+1) := by
  by_cases h1 : k = 1
  · simpa [h1] using he.symm
  have h3 : 3≤k := by obtain ⟨r,hr⟩ := hk; omega
  have h : 3*(2*(p*q-1)) ≤ 2*(p+1)*(2*(q+1)) := calc
    _ ≤ k*(a*b) := Nat.mul_le_mul h3 hl
    _ = (a*k)*b := by ring
    _ ≤ _ := by rw [← he]; exact Nat.mul_le_mul_left _ hb
  zify [show 1≤p*q by omega] at h
  have hpos : (0:ℤ) ≤ ((p:ℤ)-3)*((q:ℤ)-3) :=
    mul_nonneg (by omega) (by omega)
  zify at hn
  nlinarith only [h,hpos,hn]

lemma pair_mixed_impossible {p q a b : ℕ} (hp : 3 ≤ p) (hq : 3 ≤ q) (hne : p ≠ q)
    (hn : 1000 < p*q) (hl : 2*(p*q-1) ≤ a*b) (hb : b = 2*(q+1))
    (hsp : a ∣ p-1) (hsc : a ∣ q-1 ∨ q ≠ 17 ∧ a ∣ 2*Nat.dist q 17)
    (hnc : b ∣ 2*(p+1) ∨ b ∣ p+17) : False := by
  subst b
  have hlow : p*q-1 ≤ a*(q+1) := by nlinarith only [hl]
  have ha := Nat.le_of_dvd (show 0<p-1 by omega) hsp
  obtain ⟨k,hk⟩ := hsp
  have hle := hlow.trans (Nat.mul_le_mul_right (q+1) ha)
  have hqm : q < p := by
    zify [show 1 ≤ p*q by omega, show 1 ≤ p by omega] at hle
    by_contra! H
    have H' : p < q := by omega
    zify at H'
    nlinarith only [hle,H']
  have hak : a = p-1 := by
    by_cases h : k=1
    · simpa [h] using hk.symm
    have h2 : 2≤k := by
      by_contra! hk2
      have : k=0 := by omega
      simp [this] at hk
      omega
    have H : 2*(p*q-1) ≤ (p-1)*(q+1) := calc
      _ ≤ k*(a*(q+1)) := Nat.mul_le_mul h2 hlow
      _ = (a*k)*(q+1) := by ring
      _ = _ := by rw [← hk]
    have H' := H.trans (Nat.mul_le_mul_right (q+1) (Nat.sub_le p 1))
    nlinarith [Nat.sub_add_cancel (show 1≤p*q by omega), Nat.mul_le_mul_left p hq]
  rw [hak] at hsc
  rcases hsc with h | ⟨hq17,h⟩
  · have := Nat.le_of_dvd (show 0<q-1 by omega) h
    omega
  · have hpos : 0 < 2*Nat.dist q 17 := by unfold Nat.dist; omega
    have hbnd := Nat.le_of_dvd hpos h
    by_cases hs : q≤17
    · rw [Nat.dist_eq_sub_of_le hs] at hbnd
      have hp' : p≤29 := by omega
      have := Nat.mul_le_mul hp' hs
      omega
    · rw [Nat.dist_eq_sub_of_le_right (by omega)] at hbnd
      have hp' : p+17 < 2*(q+1) := by omega
      rcases hnc with hc | hc
      · have hd : q+1 ∣ p+1 := (Nat.mul_dvd_mul_iff_left (by decide : 0<2)).mp hc
        obtain ⟨k,hk⟩ := hd
        have hk2 : k ≠ 0 ∧ k ≠ 1 := by
          constructor
          · rintro rfl
            simp at hk
          · rintro rfl
            simp at hk
            omega
        have := Nat.mul_le_mul_left (q+1) (show 2≤k by omega)
        omega
      · have := Nat.le_of_dvd (show 0<p+17 by omega) hc
        omega

lemma pair_impossible {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hlt : p < q)
    (hp2 : p ≠ 2) (hq2 : q ≠ 2) (hp5 : p ≠ 5) (hq5 : q ≠ 5) (hn : 1000 < p*q)
    (hl : OMA.S_oeis_a214796.IsA214795 (p*q) (p*q-8)) : False := by
  let a := orderOf (root (ZMod p))
  let b := orderOf (root (ZMod q))
  have hqp : 17 ≤ q*p := by rw [Nat.mul_comm]; omega
  have hit := hit_of_least hl
  have hP : PairInfo q p a := pair_period_info (hq.odd_of_ne_two hq2) hq.one_le hp hp2 hp5 hqp
    (by simpa only [Nat.mul_comm q p] using hit)
  have hQ : PairInfo p q b := pair_period_info (hp.odd_of_ne_two hp2) hp.one_le hq hq2 hq5 (by omega) hit
  have ⟨ha,ham⟩ := pair_order_range hP hp.two_le
  have ⟨hb,hbm⟩ := pair_order_range hQ hq.two_le
  have hc := (Nat.coprime_primes hp hq).mpr hlt.ne
  have hlo : 2*(p*q-1) ≤ a*b := pair_lower_product hc hn hl
    (pow_orderOf_eq_one _) (pow_orderOf_eq_one _) ha hb (pair_order_even hp hp2) (pair_order_even hq hq2)
  have hp3 : 3 ≤ p := by have := hp.two_le; omega
  have hq3 : 3 ≤ q := by omega
  have hn' : 1000 < q*p := by rwa [Nat.mul_comm]
  have hlo' : 2*(q*p-1) ≤ b*a := by simpa only [Nat.mul_comm q p, Nat.mul_comm b a] using hlo
  rcases hP with ⟨hs,hs'⟩ | ⟨⟨k,hk,he⟩,hc'⟩ <;>
    rcases hQ with ⟨ht,ht'⟩ | ⟨⟨j,hj,hf⟩,hd'⟩
  · have h1 := Nat.le_of_dvd (show 0<p-1 by omega) hs
    have h2 := Nat.le_of_dvd (show 0<q-1 by omega) ht
    have := hlo.trans (Nat.mul_le_mul (h1.trans (Nat.sub_le p 1)) (h2.trans (Nat.sub_le q 1)))
    omega
  · exact pair_mixed_impossible hp3 hq3 hlt.ne hn hlo
      (pair_full_nonsplit hq3 hp3 hn' hlo' ham hj hf) hs hs' hd'
  · exact pair_mixed_impossible hq3 hp3 hlt.ne' hn' hlo'
      (pair_full_nonsplit hp3 hq3 hn hlo hbm hk he) ht ht' hc'
  · rw [pair_full_nonsplit hq3 hp3 hn' hlo' ham hj hf] at hd'
    rcases hd' with h | h
    · have := Nat.le_of_dvd (show 0<2*(p+1) by omega) h
      omega
    · have := Nat.le_of_dvd (show 0<p+17 by omega) h
      have hq15 : q ≤ 15 := by omega
      have := Nat.mul_le_mul (show p≤15 by omega) hq15
      omega

/- Finite certificates for the two possible squared prime factors. -/

lemma square_sieve_17 :
    ∀ i : Fin 36, (fibPair (R := ZMod 17) i.val).1 + 21 = 0 →
      i.val ∈ [7, 26, 28, 29] := by decide +kernel

def square_filter_17 (q : ℕ) : Bool :=
  decide ((289*q-9)%36 ∈ [7, 26, 28, 29]) && decide q.Prime && decide (q ≠ 2) &&
    decide (q ≠ 5) && decide (q ≠ 17)

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 100000 in
lemma square_residual_17 :
    ∀ q : Fin 1297, (square_filter_17 q.val && terminal (289*q.val)) = false := by decide +kernel

lemma check_square17 (q : Fin 1297) (hp : q.val.Prime)
    (h2 : q.val ≠ 2) (h5 : q.val ≠ 5) (hq : q.val ≠ 17) :
    terminal (289*q.val) = false := by
  by_contra! h
  have hhit := terminal_iff_hit.mp (Bool.eq_true_of_not_eq_false h)
  have hmod : 17 ∣ 289*q.val := dvd_mul_of_dvd_left (by decide) _
  have hred := hit_at_residue hmod (root_period_of_pair (T := 36) (by decide)
    (by decide +kernel)) hhit
  have hr := square_sieve_17 ⟨_,Nat.mod_lt _ (by decide)⟩ hred
  have hfilter : square_filter_17 q.val = true := by
    simp [square_filter_17, hr, hp, h2, h5, hq]
  have hf := square_residual_17 q
  rw [hfilter, Bool.true_and] at hf
  exact h hf

lemma square_sieve_47 :
    ∀ i : Fin 32, (fibPair (R := ZMod 47) i.val).1 + 21 = 0 →
      i.val ∈ [24] := by decide +kernel

def square_filter_47 (q : ℕ) : Bool :=
  decide ((2209*q-9)%32 ∈ [24]) && decide q.Prime && decide (q ≠ 2) &&
    decide (q ≠ 5) && decide (q ≠ 47)

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 100000 in
lemma square_residual_47 :
    ∀ q : Fin 3032, (square_filter_47 q.val && terminal (2209*q.val)) = false := by decide +kernel

lemma check_square47 (q : Fin 3032) (hp : q.val.Prime)
    (h2 : q.val ≠ 2) (h5 : q.val ≠ 5) (hq : q.val ≠ 47) :
    terminal (2209*q.val) = false := by
  by_contra! h
  have hhit := terminal_iff_hit.mp (Bool.eq_true_of_not_eq_false h)
  have hmod : 47 ∣ 2209*q.val := dvd_mul_of_dvd_left (by decide) _
  have hred := hit_at_residue hmod (root_period_of_pair (T := 32) (by decide)
    (by decide +kernel)) hhit
  have hr := square_sieve_47 ⟨_,Nat.mod_lt _ (by decide)⟩ hred
  have hfilter : square_filter_47 q.val = true := by
    simp [square_filter_47, hr, hp, h2, h5, hq]
  have hf := square_residual_47 q
  rw [hfilter, Bool.true_and] at hf
  exact h hf

/- Bounding the cofactor of a squared prime. -/

lemma square_pair_bound {c q T : ℕ} (hc : 17<c) (hodd : Odd c) (hq : q.Prime)
    (hq2 : q ≠ 2) (hq5 : q ≠ 5) (hcop : c.Coprime q) (hn : 1000<c*q)
    (hl : OMA.S_oeis_a214796.IsA214795 (c*q) (c*q-8))
    (ht : 0 < T) (hper : root (ZMod c)^T = 1) :
    c*q-1 ≤ T*(2*(c+17)) := by
  let b := orderOf (root (ZMod q))
  have hQ : PairInfo c q b :=
    pair_period_info hodd (by omega) hq hq2 hq5 (by omega) (hit_of_least hl)
  obtain ⟨hb,_⟩ := pair_order_range hQ hq.two_le
  have hmax : b ≤ 2*(c+17) := by
    rcases hQ with ⟨_,h | ⟨_,h⟩⟩ | ⟨_,h | h⟩
    · have := Nat.le_of_dvd (show 0<c-1 by omega) h
      omega
    · rw [Nat.dist_eq_sub_of_le_right hc.le] at h
      have := Nat.le_of_dvd (show 0<2*(c-17) by omega) h
      omega
    · have := Nat.le_of_dvd (show 0<2*(c+1) by omega) h
      omega
    · have := Nat.le_of_dvd (show 0<c+17 by omega) h
      omega
  have H : root (ZMod (c*q))^(T*b) = 1 := period_crt hcop
    (period_mul_exp hper b)
    (by rw [Nat.mul_comm]; exact period_mul_exp (pow_orderOf_eq_one _) T)
  exact (period_lower (period_gt_eight (by omega) (Nat.mul_pos ht hb) H) (by omega) H hl).trans
    (Nat.mul_le_mul_left T hmax)

lemma square_pair_impossible {c q : ℕ} (hc : c=289 ∨ c=2209) (hq : q.Prime)
    (hcop : c.Coprime q) (hq2 : q≠2) (hq5 : q≠5) (hn : 1000<c*q)
    (hl : OMA.S_oeis_a214796.IsA214795 (c*q) (c*q-8)) : False := by
  have hh := terminal_iff_hit.mpr (hit_of_least hl)
  rcases hc with rfl | rfl
  · have h := square_pair_bound (by decide) (by decide) hq hq2 hq5 hcop hn hl
      (by decide : 0<612) (root_period_of_pair (by decide) period_square17)
    have hneq : q ≠ 17 := by rintro rfl; exact absurd hcop (by decide)
    have hf := check_square17 ⟨q,by omega⟩ hq hq2 hq5 hneq
    simp only at hf
    simp [hf] at hh
  · have h := square_pair_bound (by decide) (by decide) hq hq2 hq5 hcop hn hl
      (by decide : 0<1504) (root_period_of_pair (by decide) period_square47)
    have hneq : q ≠ 47 := by rintro rfl; exact absurd hcop (by decide)
    have hf := check_square47 ⟨q,by omega⟩ hq hq2 hq5 hneq
    simp only at hf
    simp [hf] at hh

/- Combining the odd factorization cases. -/

lemma odd_factor_choices {n p e : ℕ} (hn : 1000 < n) (h2 : ¬2 ∣ n)
    (h5 : ¬5 ∣ n) (hl : OMA.S_oeis_a214796.IsA214795 n (n-8)) (hp : p.Prime) (he : 0<e)
    (hd : p^e ∣ n) :
    e=1 ∨ e=2 ∧ (p=17 ∨ p=47) := by
  by_cases h1 : e=1
  · exact Or.inl h1
  · have hodd : Odd n := Nat.not_even_iff_odd.mp (fun h => h2 (even_iff_two_dvd.mp h))
    have hdp : p ∣ n := (dvd_pow_self p he.ne').trans hd
    have hp2 : p ≠ 2 := fun h => h2 (h ▸ hdp)
    obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero he.ne'
    have H := repeated_prime_restriction hodd (by omega) (hit_of_least hl) hp hp2
      (by omega : 2 ≤ k+1) hd (by simpa using local_order_full hn h2 h5 hl hp hd)
    exact Or.inr ⟨H.2, H.1⟩

lemma odd_finish {n : ℕ} (hn : 1000 < n) (h2 : ¬2 ∣ n) (h5 : ¬5 ∣ n)
    (hl : OMA.S_oeis_a214796.IsA214795 n (n-8))
    : n.Prime := by
  have hshape := odd_decomposition hn h2 h5 hl
  rcases hshape with ⟨p,e,hp,he,hen⟩ | ⟨p,q,e,f,hp,hq,hpq,he,hf,hen⟩
  · have H := odd_factor_choices hn h2 h5 hl hp he (dvd_of_eq hen.symm)
    rcases H with rfl | ⟨rfl,rfl | rfl⟩
    · simpa [hen] using hp
    · norm_num at hen
      omega
    · exfalso
      rw [hen] at hl
      exact disprove_by_early_hit (i := 24) (by decide) (by decide) early_hit47 hl
  · have hdp : p^e ∣ n := hen ▸ dvd_mul_right _ _
    have hdq : q^f ∣ n := hen ▸ dvd_mul_left _ _
    have hpn := (dvd_pow_self p he.ne').trans hdp
    have hqn := (dvd_pow_self q hf.ne').trans hdq
    have hp2 : p ≠ 2 := fun h => h2 (h ▸ hpn)
    have hq2 : q ≠ 2 := fun h => h2 (h ▸ hqn)
    have hp5 : p ≠ 5 := fun h => h5 (h ▸ hpn)
    have hq5 : q ≠ 5 := fun h => h5 (h ▸ hqn)
    have hpe := odd_factor_choices hn h2 h5 hl hp he hdp
    have hqf := odd_factor_choices hn h2 h5 hl hq hf hdq
    have sqleft : p^2 = 289 ∨ p^2 = 2209 → n=p^2*q → False := by
      intro hc heq
      have hcq : (p^2).Coprime q := by simpa using Nat.coprime_pow_primes 2 1 hp hq hpq.ne
      exact square_pair_impossible hc hq hcq hq2 hq5 (heq ▸ hn) (heq ▸ hl)
    have sqright : q^2 = 289 ∨ q^2 = 2209 → n=p*q^2 → False := by
      intro hc heq
      have hcq : (q^2).Coprime p := by simpa using Nat.coprime_pow_primes 2 1 hq hp hpq.ne'
      rw [Nat.mul_comm] at heq
      exact square_pair_impossible hc hp hcq hp2 hp5 (heq ▸ hn) (heq ▸ hl)
    exfalso
    rcases hpe with rfl | ⟨rfl,hpchoice⟩ <;> rcases hqf with rfl | ⟨rfl,hqchoice⟩
    · simp only [pow_one] at hen
      exact pair_impossible hp hq hpq hp2 hq2 hp5 hq5 (hen ▸ hn) (hen ▸ hl)
    · exact sqright (hqchoice.imp (fun h => by rw [h]; decide)
        (fun h => by rw [h]; decide)) (by simpa only [pow_one] using hen)
    · exact sqleft (hpchoice.imp (fun h => by rw [h]; decide)
        (fun h => by rw [h]; decide)) (by simpa only [pow_one] using hen)
    · have hp17 : p = 17 := by clear * - hpq hpchoice hqchoice; omega
      have hq47 : q = 47 := by clear * - hpq hpchoice hqchoice; omega
      have hnBoth : n = (17*47)^2 := by rw [hen,hp17,hq47]; decide
      have hh := terminal_iff_hit.mpr (hit_of_least hl)
      rw [hnBoth] at hh
      exact Bool.noConfusion (hh.symm.trans lone_squares.2)

end A214796Proof

open A214796Proof

theorem OMA.solution : type_of% @OMA.S_oeis_a214796.main := by
  intro n hn hl
  by_cases hsmall : n ≤ 1000
  · exact prime_small hn hsmall hl
  have hlarge : 1000 < n := by omega
  have hh := hit_of_least hl
  have h5 := screen_five hlarge hh
  by_cases h2 : 2 ∣ n
  · have h4 := screen_four hlarge hh
    have h3 := screen_six hlarge hh h2
    obtain ⟨m,rfl⟩ := h2
    have hm2 : ¬2 ∣ m := by omega
    have hmn : m ∣ 2*m := dvd_mul_left m 2
    have hm3 : ¬3 ∣ m := fun hd => h3 (hd.trans hmn)
    have hm5 : ¬5 ∣ m := fun hd => h5 (hd.trans hmn)
    obtain ⟨p,e,hp,he,hm⟩ := even_decomposition hlarge hm2 hm3 hm5 hl
    have hpm : p ∣ m := hm ▸ dvd_pow_self p he.ne'
    exact (even_power_impossible hp he (seven_le_prime hp hpm hm2 hm3 hm5)
      (hm ▸ hlarge) (hm ▸ hl)).elim
  · exact odd_finish hlarge h2 h5 hl
