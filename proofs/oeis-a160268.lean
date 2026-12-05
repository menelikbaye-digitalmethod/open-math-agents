import OMAStatements.S_oeis_a160268

/-!
Disproof of OEIS A160268 conjecture (Shevelev's conjecture):
`k = 149` satisfies `InSeq 149` (`A006694 74 ≤ 1 < A006694 3`),
whereas `149 ^ 2 = 22201` does not satisfy `InSeq (149 ^ 2)` (`A006694 8325 ≤ 1 ≤ A006694 11100`),
since `2` is a primitive root modulo both primes `149` and `16651 = A000265 (3 * 149 ^ 2 + 1)`.
-/

namespace OMA.P_oeis_a160268

open OMA.S_oeis_a160268

private def mpowAux (n a : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 1 % n
  | fuel + 1, k =>
    if k = 0 then 1 % n
    else
      let half := mpowAux n a fuel (k / 2)
      let sq := (half * half) % n
      if k % 2 = 0 then sq else (sq * a) % n

private lemma zmod_two_pow (n fuel k : ℕ) (hk : k < 2 ^ fuel) :
    (2 : ZMod n) ^ k = (mpowAux n 2 fuel k : ZMod n) := by
  symm
  induction fuel generalizing k with
  | zero =>
    have hk0 : k = 0 := by omega
    subst hk0
    simp [mpowAux]
  | succ fuel ih =>
    simp only [mpowAux]
    split_ifs with hk0 hk2
    · subst hk0; simp
    · have hk2' : k / 2 < 2 ^ fuel := by
        rw [Nat.pow_succ] at hk
        omega
      have hih := ih (k / 2) hk2'
      rw [ZMod.natCast_mod, Nat.cast_mul, hih, ← pow_add]
      congr 1
      omega
    · have hk2' : k / 2 < 2 ^ fuel := by
        rw [Nat.pow_succ] at hk
        omega
      have hih := ih (k / 2) hk2'
      rw [ZMod.natCast_mod, Nat.cast_mul, ZMod.natCast_mod, Nat.cast_mul, hih]
      change ((2 : ZMod n) ^ (k / 2) * (2 : ZMod n) ^ (k / 2) * ((2 : ℕ) : ZMod n)) = (2 : ZMod n) ^ k
      rw [Nat.cast_ofNat, ← pow_add, ← pow_succ]
      congr 1
      omega

private lemma units_two_orderOf (p : ℕ) [Fact p.Prime] (hp2 : 2 < p)
    (h2ne : (2 : ZMod p) ≠ 0)
    (hpow1 : (2 : ZMod p) ^ (p - 1) = 1)
    (hpow_ne : ∀ q : ℕ, Nat.Prime q → q ∣ p - 1 → (2 : ZMod p) ^ ((p - 1) / q) ≠ 1) :
    orderOf (Units.mk0 (2 : ZMod p) h2ne) = p - 1 := by
  let u := Units.mk0 (2 : ZMod p) h2ne
  have hu1 : u ^ (p - 1) = 1 := by
    ext
    simpa [u] using hpow1
  have hd_dvd : orderOf u ∣ p - 1 := orderOf_dvd_of_pow_eq_one hu1
  by_contra hne
  set m := (p - 1) / orderOf u
  have hmul : orderOf u * m = p - 1 := Nat.mul_div_cancel' hd_dvd
  have hm_gt1 : 1 < m := by
    rcases Nat.lt_or_ge 1 m with h | h
    · exact h
    · exfalso
      rcases Nat.eq_zero_or_pos m with hm0 | hmpos
      · rw [hm0, mul_zero] at hmul; omega
      · have hm1 : m = 1 := Nat.le_antisymm h hmpos
        rw [hm1, mul_one] at hmul; exact hne hmul
  set q := m.minFac
  have hq_prime : Nat.Prime q := Nat.minFac_prime (ne_of_gt hm_gt1)
  have hq_dvd_m : q ∣ m := Nat.minFac_dvd m
  have hq_dvd : q ∣ p - 1 := dvd_trans hq_dvd_m ⟨orderOf u, by rw [mul_comm]; exact hmul.symm⟩
  have hdiv : (p - 1) / q = orderOf u * (m / q) := by
    rw [← hmul, Nat.mul_div_assoc _ hq_dvd_m]
  have hpow_q1 : (2 : ZMod p) ^ ((p - 1) / q) = 1 := by
    have huq : u ^ ((p - 1) / q) = 1 := by
      rw [hdiv, pow_mul, pow_orderOf_eq_one, one_pow]
    simpa [u] using congrArg Units.val huq
  exact hpow_ne q hq_prime hq_dvd hpow_q1

private lemma zmod_two_pow_surj (p : ℕ) [Fact p.Prime] (hp2 : 2 < p)
    (h2ne : (2 : ZMod p) ≠ 0)
    (hpow1 : (2 : ZMod p) ^ (p - 1) = 1)
    (hpow_ne : ∀ q : ℕ, Nat.Prime q → q ∣ p - 1 → (2 : ZMod p) ^ ((p - 1) / q) ≠ 1)
    (x : ZMod p) (hx : x ≠ 0) : ∃ k : ℕ, x = (2 : ZMod p) ^ k := by
  let u := Units.mk0 (2 : ZMod p) h2ne
  have hord : orderOf u = p - 1 := units_two_orderOf p hp2 h2ne hpow1 hpow_ne
  let f : Fin (p - 1) → (ZMod p)ˣ := fun k => u ^ (k : ℕ)
  have hinj : Function.Injective f := by
    intro a b hab
    dsimp only [f] at hab
    rcases le_total (a : ℕ) (b : ℕ) with hle | hle
    · have hmul : u ^ (a : ℕ) * u ^ ((b : ℕ) - (a : ℕ)) = u ^ (a : ℕ) * 1 := by
        rw [← pow_add, Nat.add_sub_of_le hle, mul_one, hab]
      have h1 : u ^ ((b : ℕ) - (a : ℕ)) = 1 := mul_left_cancel hmul
      have hdvd : orderOf u ∣ (b : ℕ) - (a : ℕ) := orderOf_dvd_of_pow_eq_one h1
      rw [hord] at hdvd
      have hzero : (b : ℕ) - (a : ℕ) = 0 := Nat.eq_zero_of_dvd_of_lt hdvd (by omega)
      exact Fin.ext (by omega)
    · have hmul : u ^ (b : ℕ) * u ^ ((a : ℕ) - (b : ℕ)) = u ^ (b : ℕ) * 1 := by
        rw [← pow_add, Nat.add_sub_of_le hle, mul_one, ← hab]
      have h1 : u ^ ((a : ℕ) - (b : ℕ)) = 1 := mul_left_cancel hmul
      have hdvd : orderOf u ∣ (a : ℕ) - (b : ℕ) := orderOf_dvd_of_pow_eq_one h1
      rw [hord] at hdvd
      have hzero : (a : ℕ) - (b : ℕ) = 0 := Nat.eq_zero_of_dvd_of_lt hdvd (by omega)
      exact Fin.ext (by omega)
  have hcard : Fintype.card (Fin (p - 1)) = Fintype.card (ZMod p)ˣ := by
    rw [Fintype.card_fin, ZMod.card_units]
  have hsurj : Function.Surjective f :=
    ((Fintype.bijective_iff_injective_and_card f).mpr ⟨hinj, hcard⟩).2
  obtain ⟨k, hk⟩ := hsurj (Units.mk0 x hx)
  refine ⟨k, ?_⟩
  have hk' := congrArg Units.val hk
  simpa [f, u] using hk'.symm

private lemma a006694_le_one_of_primitive (m : ℕ) [Fact (2 * m + 1).Prime] (hm0 : 0 < m)
    (h2ne : (2 : ZMod (2 * m + 1)) ≠ 0)
    (hpow1 : (2 : ZMod (2 * m + 1)) ^ (2 * m) = 1)
    (hpow_ne : ∀ q : ℕ, Nat.Prime q → q ∣ 2 * m → (2 : ZMod (2 * m + 1)) ^ (2 * m / q) ≠ 1) :
    A006694 m ≤ 1 := by
  have hp2 : 2 < 2 * m + 1 := by omega
  have hpow1' : (2 : ZMod (2 * m + 1)) ^ (2 * m + 1 - 1) = 1 := by simpa using hpow1
  have hpow_ne' : ∀ q : ℕ, Nat.Prime q → q ∣ 2 * m + 1 - 1 →
      (2 : ZMod (2 * m + 1)) ^ ((2 * m + 1 - 1) / q) ≠ 1 := by simpa using hpow_ne
  let x1 : {x : ZMod (2 * m + 1) // x ≠ 0} := ⟨1, one_ne_zero⟩
  have hsub : Subsingleton (Quot (fun x y : {x : ZMod (2 * m + 1) // x ≠ 0} =>
      SameCoset (2 * m + 1) x.1 y.1)) := by
    refine ⟨fun a b => ?_⟩
    refine Quot.inductionOn a fun x => Quot.inductionOn b fun y => ?_
    obtain ⟨kx, hkx⟩ := zmod_two_pow_surj (2 * m + 1) hp2 h2ne hpow1' hpow_ne' x.1 x.2
    obtain ⟨ky, hky⟩ := zmod_two_pow_surj (2 * m + 1) hp2 h2ne hpow1' hpow_ne' y.1 y.2
    have hx : Quot.mk (fun u v : {z : ZMod (2 * m + 1) // z ≠ 0} =>
        SameCoset (2 * m + 1) u.1 v.1) x1 = Quot.mk _ x :=
      Quot.sound ⟨kx, by simpa [x1] using hkx⟩
    have hy : Quot.mk (fun u v : {z : ZMod (2 * m + 1) // z ≠ 0} =>
        SameCoset (2 * m + 1) u.1 v.1) x1 = Quot.mk _ y :=
      Quot.sound ⟨ky, by simpa [x1] using hky⟩
    exact hx.symm.trans hy
  have hne_q : Nonempty (Quot (fun x y : {x : ZMod (2 * m + 1) // x ≠ 0} =>
      SameCoset (2 * m + 1) x.1 y.1)) := ⟨Quot.mk _ x1⟩
  have hcard1 : Nat.card (Quot (fun x y : {x : ZMod (2 * m + 1) // x ≠ 0} =>
      SameCoset (2 * m + 1) x.1 y.1)) = 1 := @Nat.card_unique _ hne_q hsub
  simp only [A006694, hcard1, le_refl]

private lemma a000265_two_pow_mul {e m : ℕ} (hm : m % 2 = 1) :
    A000265 (2 ^ e * m) = m := by
  have hm0 : m ≠ 0 := by omega
  have h2e : 2 ^ e ≠ 0 := by positivity
  have hnotdvd : ¬ 2 ∣ m := by omega
  have hfac : (2 ^ e * m).factorization 2 = e := by
    rw [Nat.factorization_mul h2e hm0, Finsupp.add_apply, Nat.factorization_pow,
      Finsupp.smul_apply, smul_eq_mul, Nat.Prime.factorization_self Nat.prime_two, mul_one,
      Nat.factorization_eq_zero_of_not_dvd hnotdvd, add_zero]
  simp only [A000265, hfac]
  exact Nat.mul_div_right m (by positivity)

private lemma two_ne_zero_149 : (2 : ZMod 149) ≠ 0 := by decide
private lemma two_pow_148_149 : (2 : ZMod 149) ^ 148 = 1 := by
  rw [zmod_two_pow 149 8 148 (by norm_num)]
  decide
private lemma two_pow_74_149 : (2 : ZMod 149) ^ 74 ≠ 1 := by
  rw [zmod_two_pow 149 8 74 (by norm_num)]
  decide
private lemma two_pow_4_149 : (2 : ZMod 149) ^ 4 ≠ 1 := by decide

private lemma a006694_74_le_one : A006694 74 ≤ 1 := by
  have hprime : Nat.Prime 149 := by norm_num
  have : Fact (2 * 74 + 1).Prime := ⟨by simpa using hprime⟩
  refine a006694_le_one_of_primitive 74 (by omega) two_ne_zero_149 two_pow_148_149 ?_
  intro q hq hdvd
  have hq_cases : q = 2 ∨ q = 37 := by
    have hdvd' : q ∣ 2 ^ 2 * 37 := by simpa using hdvd
    rcases hq.dvd_mul.mp hdvd' with h | h
    · left; exact (Nat.dvd_prime Nat.prime_two).mp (hq.dvd_of_dvd_pow h) |>.resolve_left hq.ne_one
    · right; exact (Nat.dvd_prime (by norm_num : Nat.Prime 37)).mp h |>.resolve_left hq.ne_one
  rcases hq_cases with rfl | rfl
  · exact two_pow_74_149
  · exact two_pow_4_149

private lemma two_ne_zero_16651 : (2 : ZMod 16651) ≠ 0 := by decide
private lemma two_pow_16650_16651 : (2 : ZMod 16651) ^ 16650 = 1 := by
  rw [zmod_two_pow 16651 15 16650 (by norm_num)]
  decide
private lemma two_pow_8325_16651 : (2 : ZMod 16651) ^ 8325 ≠ 1 := by
  rw [zmod_two_pow 16651 15 8325 (by norm_num)]
  decide
private lemma two_pow_5550_16651 : (2 : ZMod 16651) ^ 5550 ≠ 1 := by
  rw [zmod_two_pow 16651 15 5550 (by norm_num)]
  decide
private lemma two_pow_3330_16651 : (2 : ZMod 16651) ^ 3330 ≠ 1 := by
  rw [zmod_two_pow 16651 15 3330 (by norm_num)]
  decide
private lemma two_pow_450_16651 : (2 : ZMod 16651) ^ 450 ≠ 1 := by
  rw [zmod_two_pow 16651 15 450 (by norm_num)]
  decide

private lemma a006694_8325_le_one : A006694 8325 ≤ 1 := by
  have hprime : Nat.Prime 16651 := by norm_num
  have : Fact (2 * 8325 + 1).Prime := ⟨by simpa using hprime⟩
  refine a006694_le_one_of_primitive 8325 (by omega) two_ne_zero_16651 two_pow_16650_16651 ?_
  intro q hq hdvd
  have hq_cases : q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 37 := by
    have hdvd' : q ∣ 2 * 3 ^ 2 * 5 ^ 2 * 37 := by simpa using hdvd
    rcases hq.dvd_mul.mp hdvd' with h123 | h37
    · rcases hq.dvd_mul.mp h123 with h12 | h5
      · rcases hq.dvd_mul.mp h12 with h2 | h3
        · left; exact (Nat.dvd_prime Nat.prime_two).mp h2 |>.resolve_left hq.ne_one
        · right; left; exact (Nat.dvd_prime (by norm_num : Nat.Prime 3)).mp
            (hq.dvd_of_dvd_pow h3) |>.resolve_left hq.ne_one
      · right; right; left; exact (Nat.dvd_prime (by norm_num : Nat.Prime 5)).mp
          (hq.dvd_of_dvd_pow h5) |>.resolve_left hq.ne_one
    · right; right; right; exact (Nat.dvd_prime (by norm_num : Nat.Prime 37)).mp h37 |>.resolve_left hq.ne_one
  rcases hq_cases with rfl | rfl | rfl | rfl
  · exact two_pow_8325_16651
  · exact two_pow_5550_16651
  · exact two_pow_3330_16651
  · exact two_pow_450_16651

private lemma one_lt_a006694_3 : 1 < A006694 3 := by
  let r : {x : ZMod 7 // x ≠ 0} → {x : ZMod 7 // x ≠ 0} → Prop :=
    fun x y => SameCoset 7 x.1 y.1
  let f : Quot r → ZMod 7 := Quot.lift (fun x => x.1 ^ 3) (fun x y h => by
    rcases h with ⟨k, hk⟩
    have h23 : (2 : ZMod 7) ^ 3 = 1 := by decide
    calc x.1 ^ 3
        = 1 ^ k * x.1 ^ 3 := by simp
      _ = ((2 : ZMod 7) ^ 3) ^ k * x.1 ^ 3 := by rw [h23]
      _ = ((2 : ZMod 7) ^ k) ^ 3 * x.1 ^ 3 := by rw [← pow_mul, mul_comm 3 k, pow_mul]
      _ = ((2 : ZMod 7) ^ k * x.1) ^ 3 := by rw [mul_pow]
      _ = y.1 ^ 3 := by rw [← hk])
  have hne : Quot.mk r ⟨1, by decide⟩ ≠ Quot.mk r ⟨3, by decide⟩ := by
    intro heq
    have hval := congrArg f heq
    have h16 : (1 : ZMod 7) ^ 3 ≠ (3 : ZMod 7) ^ 3 := by decide
    exact h16 hval
  have : Nontrivial (Quot r) := ⟨⟨_, _, hne⟩⟩
  have : Finite (Quot r) := Finite.of_surjective (Quot.mk r) Quot.mk_surjective
  simpa [A006694, r] using Finite.one_lt_card (α := Quot r)

private lemma a006694_11100_pos : 0 < A006694 11100 := by
  let r : {x : ZMod 22201 // x ≠ 0} → {x : ZMod 22201 // x ≠ 0} → Prop :=
    fun x y => SameCoset 22201 x.1 y.1
  have : Nonempty (Quot r) := ⟨Quot.mk r ⟨1, by decide⟩⟩
  have : Finite (Quot r) := Finite.of_surjective (Quot.mk r) Quot.mk_surjective
  simp only [A006694]
  exact Nat.card_pos (α := Quot r)

end OMA.P_oeis_a160268

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a160268.main) := by
  intro hmain
  have h149 : OMA.S_oeis_a160268.InSeq 149 := by
    refine ⟨⟨74, by norm_num⟩, ?_⟩
    have hodd : OMA.S_oeis_a160268.A000265 (3 * 149 + 1) = 7 := by
      have h448 : 3 * 149 + 1 = 2 ^ 6 * 7 := by norm_num
      rw [h448]
      exact OMA.P_oeis_a160268.a000265_two_pow_mul (by decide)
    have hm1 : (149 - 1) / 2 = 74 := by norm_num
    have hm2 : (OMA.S_oeis_a160268.A000265 (3 * 149 + 1) - 1) / 2 = 3 := by
      rw [hodd]
    rw [hm1, hm2]
    exact lt_of_le_of_lt OMA.P_oeis_a160268.a006694_74_le_one OMA.P_oeis_a160268.one_lt_a006694_3
  have hsq : OMA.S_oeis_a160268.InSeq (149 ^ 2) := hmain 149 h149
  have hodd_sq : OMA.S_oeis_a160268.A000265 (3 * 149 ^ 2 + 1) = 16651 := by
    have h66604 : 3 * 149 ^ 2 + 1 = 2 ^ 2 * 16651 := by norm_num
    rw [h66604]
    exact OMA.P_oeis_a160268.a000265_two_pow_mul (by decide)
  have hm1_sq : (149 ^ 2 - 1) / 2 = 11100 := by norm_num
  have hm2_sq : (OMA.S_oeis_a160268.A000265 (3 * 149 ^ 2 + 1) - 1) / 2 = 8325 := by
    rw [hodd_sq]
  have hlt := hsq.2
  rw [hm1_sq, hm2_sq] at hlt
  have hpos := OMA.P_oeis_a160268.a006694_11100_pos
  have hle := OMA.P_oeis_a160268.a006694_8325_le_one
  omega
