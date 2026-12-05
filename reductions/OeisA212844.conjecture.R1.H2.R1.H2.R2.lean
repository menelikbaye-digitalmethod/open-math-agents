import OMAReductions.R_OeisA212844_conjecture_R1_H2_R1
import Mathlib

/-!
# Inverse congruences for OEIS A212844

For an even target `2^(s+2)*h`, choose an odd divisor `m > h` of
`2^s*h-1` such that the order of two modulo `m` divides `2^(s+2)*m`.
The index `2^(s+2)*m` then gives the target. Explicit powers of
`2^(2^j)+1` realize an infinite family in the upper half of the parent's
range, where the positive difference from the threshold has no divisor
larger than the odd part. Finite residue certificates also give the complete
even rays of odd parts 19 and 21. The construction uses the prime-part
lemma from the parent chain and works independently of the proposed
reduction for odd parts 13, 15 and 17 in PR #115372.
-/

namespace A212Lift

theorem power_lift {b d q : ℕ} (h : b^d ≡ 1 [MOD q]) (r : ℕ) :
    b^(d*q^r) ≡ 1 [MOD q^r] := by
  have step (r : ℕ) : (q : ℤ) ∣ (b : ℤ)^(d*q^r)-1 := by
    have hh := ((h.pow (q^r)).symm)
    rw [one_pow, ← pow_mul, Nat.modEq_iff_dvd] at hh
    simpa only [Nat.cast_pow, Nat.cast_one] using hh
  suffices hd : (q : ℤ)^r ∣ (b : ℤ)^(d*q^r)-1 by
    symm
    apply Nat.modEq_iff_dvd.mpr
    simpa only [Nat.cast_pow, Nat.cast_one] using hd
  induction r with
  | zero => simp
  | succ r ih =>
    have hh := mul_dvd_mul (dvd_geom_sum₂_self (step r)) ih
    rw [geom_sum₂_mul, one_pow, ← pow_mul] at hh
    rw [pow_succ, pow_succ, ← Nat.mul_assoc, mul_comm ((q : ℤ)^r)]
    exact hh

theorem plus_one_power_lift {L v r : ℕ} (h : 2*L ∣ 2^v) :
    2^(2^v*(2^L+1)^r) ≡ 1 [MOD (2^L+1)^r] := by
  let q := 2^L+1
  have hb : (2:ℕ)^(2*L) ≡ 1 [MOD q] := by
    apply Nat.ModEq.symm
    apply Nat.modEq_iff_dvd.mpr
    push_cast
    rw [mul_comm 2 L, pow_mul]
    exact ⟨(2:ℤ)^L-1, by dsimp [q]; ring⟩
  obtain ⟨j,hj⟩ := h
  apply power_lift
  rw [hj,pow_mul]
  simpa using hb.pow j

end A212Lift

/- Inverse-based witnesses for OEIS A212844. -/

namespace A212Inverse

theorem inverse_witness {s m h : ℕ} (ho : Odd m) (hlt : h < m)
    (hc : 2^(2^(s+2)*m) ≡ 1 [MOD m]) (hi : 2^s*h ≡ 1 [MOD m]) :
    OeisA212844.a (2^(s+2)*m) = 2^(s+2)*h := by
  have hm : 0 < m := by omega
  have hd : s+2 ≤ 2^(s+2)*m+2 := by
    have bound (j : ℕ) : j ≤ 2^j := by
      induction j with
      | zero => simp
      | succ j ih =>
        rw [pow_succ]
        have : 0 < (2:ℕ)^j := by positivity
        omega
    have hb := Nat.mul_le_mul_left (2^(s+2)) (show 1 ≤ m by omega)
    rw [mul_one] at hb
    have hj := bound (s+2)
    omega
  have h2 : 2^(2^(s+2)*m+2) ≡ 2^(s+2)*h [MOD 2^(s+2)] :=
    (Nat.modEq_zero_iff_dvd.mpr (pow_dvd_pow 2 hd)).trans
      (Nat.modEq_zero_iff_dvd.mpr (dvd_mul_right _ _)).symm
  have hm' : 2^(2^(s+2)*m+2) ≡ 2^(s+2)*h [MOD m] := by
    conv_lhs => rw [pow_add, show (2:ℕ)^2 = 4 by decide]
    conv_rhs => rw [pow_add, show (2:ℕ)^2 = 4 by decide]
    rw [show (2:ℕ)^s*4*h = (2^s*h)*4 by ring]
    exact (hc.mul_right 4).trans (hi.mul_right 4).symm
  change 2^(2^(s+2)*m+2) % (2^(s+2)*m) = 2^(s+2)*h
  apply Nat.mod_eq_of_modEq _ (Nat.mul_lt_mul_of_pos_left hlt (by positivity))
  exact (Nat.modEq_and_modEq_iff_modEq_mul (ho.coprime_two_left.pow_left _)).mp ⟨h2, hm'⟩

theorem height_inverse {t m : ℕ} (ht : 2 ≤ t) (hm : 1 < m) (hd : 2*t ∣ m-1) :
    let h := m-(m-1)/t
    Odd m ∧ Odd h ∧ h < m ∧ t*h ≡ 1 [MOD m] := by
  obtain ⟨z,hz⟩ := hd
  have hmz : m = 2*t*z+1 := by omega
  have hzpos : 0 < z := by by_contra! hh; interval_cases z; simp at hmz; omega
  have hdiv : (m-1)/t = 2*z := by
    rw [hz, show 2*t*z = t*(2*z) by ring, Nat.mul_div_cancel_left _ (by omega)]
  let h := m-(m-1)/t
  change Odd m ∧ Odd h ∧ h < m ∧ t*h ≡ 1 [MOD m]
  have hzl : z ≤ t*z := by simpa using (Nat.mul_le_mul_right z (show 1 ≤ t by omega))
  have hmz' : m = 2*(t*z)+1 := by rwa [← Nat.mul_assoc]
  have hh : h + 2*z = m := by dsimp [h]; rw [hdiv]; omega
  refine ⟨⟨t*z,hmz'⟩, ⟨t*z-z,by omega⟩, by omega, ?_⟩
  have hth : t*h = 1 + (t-1)*m := by
    have ht' : t-1+1=t := by omega
    have he := congrArg (t*·) hh
    have he' := congrArg (·*m) ht'
    nlinarith only [he, he', hmz]
  rw [hth]
  exact ((Nat.modEq_iff_dvd' (by omega : 1 ≤ 1 + (t-1)*m)).mpr (by simp)).symm

end A212Inverse

private theorem a212_pow_upper (B r : ℕ) (hr : r ≤ B) :
    (B + 1)^r * (B - r) ≤ B^r * B := by
  induction r with
  | zero => simp
  | succ r ih =>
    have ih' := Nat.mul_le_mul_left B (ih (by omega))
    have he : B - r = (B - (r+1)) + 1 := by omega
    have hc : (B + 1) * (B - (r+1)) ≤ B * (B-r) := by
      conv_rhs => rw [he]
      have hs : B - (r+1) ≤ B := Nat.sub_le .. 
      nlinarith only [hs]
    calc
      (B + 1)^(r+1) * (B - (r+1)) = (B + 1)^r * ((B+1)*(B-(r+1))) := by rw [pow_succ, mul_assoc]
      _ ≤ (B+1)^r * (B*(B-r)) := Nat.mul_le_mul_left _ hc
      _ = B * ((B+1)^r * (B-r)) := by ring
      _ ≤ B * (B^r * B) := ih'
      _ = B^(r+1) * B := by rw [pow_succ]; ring

private theorem a212_pow_lower (B n : ℕ) :
    B^(n+1) + (n+1)*B^n ≤ (B+1)^(n+1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hi := Nat.mul_le_mul_right (B+1) ih
    have hz : 0 ≤ (n+1)*B^n := Nat.zero_le _
    rw [pow_succ (B+1)] 
    calc
      B^(n+1+1) + (n+1+1)*B^(n+1) ≤ (B^(n+1)+(n+1)*B^n)*(B+1) := by
        rw [pow_succ B (n+1), pow_succ B n]
        nlinarith only [hz]
      _ ≤ _ := hi

theorem a212_height_bounds (B t r : ℕ) (hBt : B = 2*t) (ht : 4 ≤ t)
    (hr : 4 ≤ r) (hrB : 3*r ≤ B) :
    let m := (B+1)^r
    B^r ≤ m-(m-1)/t ∧ m-(m-1)/t < 2*B^r := by
  let m := (B+1)^r
  change B^r ≤ m-(m-1)/t ∧ m-(m-1)/t < 2*B^r
  have hB : 0 < B := by omega
  have hpos : 0 < t := by omega
  constructor
  · obtain ⟨n, hn⟩ : ∃ n, r = n+1 := ⟨r-1, by omega⟩
    have hlo : B^r + r*B^n ≤ m := by
      dsimp [m]
      rw [hn]
      exact a212_pow_lower B n
    have hcoef : B ≤ (t-1)*r := by
      have hmul := Nat.mul_le_mul_left (t-1) hr
      have he : t-1+1 = t := by omega
      nlinarith only [hmul, he, ht, hBt]
    have hscaled := Nat.mul_le_mul_left (t-1) hlo
    have hcoef' := Nat.mul_le_mul_right (B^n) hcoef
    have he : B^r = B * B^n := by rw [hn, pow_succ, mul_comm]
    rw [← he, mul_assoc] at hcoef'
    have hsub : m - B^r + B^r = m := Nat.sub_add_cancel (by omega)
    have ht' : t-1+1 = t := by omega
    have hmain : m ≤ (m-B^r)*t := by
      nlinarith only [hscaled, hcoef', hsub, ht', congrArg (fun x => x * (t-1)) hsub]
    have hd : (m-1)/t ≤ m-B^r := Nat.div_le_of_le_mul (by rw [mul_comm t]; omega)
    omega
  · have hu : m*(B-r) ≤ B^r*B := a212_pow_upper B r (by omega)
    have hs : B < 2*(B-r) := by omega
    have hstrict := Nat.mul_lt_mul_of_pos_right hs (pow_pos hB r)
    have hprod : m*(B-r) < (2*B^r)*(B-r) := by
      calc
        m*(B-r) ≤ B^r*B := hu
        _ < (2*B^r)*(B-r) := by
          calc
            B^r*B = B*B^r := mul_comm ..
            _ < (2*(B-r))*B^r := hstrict
            _ = _ := by ring
    have hm : m < 2*B^r := by
      by_contra! hh
      exact (not_le_of_gt hprod) (Nat.mul_le_mul_right (B-r) hh)
    exact lt_of_le_of_lt (Nat.sub_le ..) hm

namespace A212UpperFamily

private theorem parameters (s : ℕ) (hs : 3 ≤ s) :
    let L := 2^s
    let B := 2^L
    let t := 2^(L-1)
    let v := L+1
    let r := 2^(v-s)-1
    B = 2*t ∧ 4 ≤ t ∧ 4 ≤ r ∧ 3*r ≤ B ∧
      L*r+1 = 2^v+2-v ∧ 2*L ∣ 2^v := by
  dsimp only
  let L := 2^s
  let B := 2^L
  let t := 2^(L-1)
  let v := L+1
  let r := 2^(v-s)-1
  change B = 2*t ∧ 4 ≤ t ∧ 4 ≤ r ∧ 3*r ≤ B ∧
    L*r+1 = 2^v+2-v ∧ 2*L ∣ 2^v
  have hL : 8 ≤ L := Nat.pow_le_pow_right (n := 2) (by decide) hs
  have hsL : s < L := Nat.lt_two_pow_self
  have hBt : B = 2*t := by
    dsimp [B,t]
    conv_lhs => rw [show L = (L-1)+1 by omega, pow_succ]
    omega
  have ht : 4 ≤ t := Nat.pow_le_pow_right (n := 2) (by decide) (show 2 ≤ L-1 by omega)
  have hv : s+1 ≤ v := by dsimp [v]; omega
  have hbig (j : ℕ) (hj : 3 ≤ j) : j+3 ≤ 2^j := by
    induction j,hj using Nat.le_induction with
    | base => decide
    | succ j hj ih => rw [pow_succ]; omega
  have hv3 : 3 ≤ v-s := by dsimp [v]; have := hbig s hs; dsimp [L]; omega
  have hpow : 8 ≤ 2^(v-s) := Nat.pow_le_pow_right (n := 2) (by decide) hv3
  have hr : r+1 = 2^(v-s) := by dsimp [r]; omega
  have heq : L*(r+1) = 2^v := by
    rw [hr]; change 2^s * 2^(v-s) = 2^v
    rw [← pow_add]; congr 1; omega
  have h2B : 2^v = 2*B := by dsimp [v,B]; rw [pow_succ]; omega
  have h3r : 3*r ≤ B := by
    have hmul := Nat.mul_le_mul_right (r+1) hL
    rw [heq, h2B] at hmul
    omega
  have he : L*r+1 = 2^v+2-v := by
    rw [Nat.mul_add, Nat.mul_one] at heq
    dsimp [v] at *
    omega
  have hd : 2*L ∣ 2^v := by
    change 2*2^s ∣ 2^v
    rw [mul_comm, ← pow_succ]
    exact pow_dvd_pow 2 hv
  exact ⟨hBt, ht, by omega, h3r, he, hd⟩


/-- In every row v = 2^s + 1, s ≥ 3, the upper half of the smooth-difference
range contains an explicit odd part. The displayed index realizes its target. -/
theorem upper_family (s : ℕ) (hs : 3 ≤ s) :
    let L := 2^s
    let v := L+1
    let r := 2^(v-s)-1
    let m := (2^L+1)^r
    let h := m-(m-1)/2^(L-1)
    let P := 2^(2^v+2-v)
    Odd h ∧ 13 ≤ h ∧ 300 < 2^v*h ∧ h < P ∧ P ≤ 2*h ∧
      (∀ p : ℕ, p.Prime → p ∣ P-h → p ≤ h) ∧
      OeisA212844.a (2^v*m) = 2^v*h := by
  let L := 2^s
  let B := 2^L
  let t := 2^(L-1)
  let v := L+1
  let r := 2^(v-s)-1
  let m := (B+1)^r
  let h := m-(m-1)/t
  let P := 2^(2^v+2-v)
  change Odd h ∧ 13 ≤ h ∧ 300 < 2^v*h ∧ h < P ∧ P ≤ 2*h ∧
    (∀ p : ℕ, p.Prime → p ∣ P-h → p ≤ h) ∧ OeisA212844.a (2^v*m) = 2^v*h
  obtain ⟨hBt, ht, hr, hrB, he, hd⟩ := parameters s hs
  change B = 2*t at hBt
  change 4 ≤ t at ht
  change 4 ≤ r at hr
  change 3*r ≤ B at hrB
  change L*r+1 = 2^v+2-v at he
  change 2*L ∣ 2^v at hd
  have hL : 8 ≤ L := Nat.pow_le_pow_right (n := 2) (by decide) hs
  have hB : 256 ≤ B := Nat.pow_le_pow_right (n := 2) (by decide) hL
  have hbase : B ≤ B^r := by
    simpa using Nat.pow_le_pow_right (show 0 < B by omega) (show 1 ≤ r by omega)
  have hm : 1 < m := one_lt_pow' (by omega : 1 < B+1) (by omega : r ≠ 0)
  have hmd : 2*t ∣ m-1 := by
    rw [← hBt]
    apply (Nat.modEq_iff_dvd' (by omega : 1 ≤ m)).mp
    simpa [m] using ((Nat.add_modEq_left : B+1 ≡ 1 [MOD B]).pow r).symm
  obtain ⟨hmOdd, hhOdd, hlt, hi⟩ := A212Inverse.height_inverse (by omega : 2 ≤ t) hm hmd
  change Odd h at hhOdd
  change h < m at hlt
  change 2^(L-1)*h ≡ 1 [MOD m] at hi
  have hc : 2^(2^v*m) ≡ 1 [MOD m] := A212Lift.plus_one_power_lift hd
  have hv : L-1+2 = v := by dsimp [v]; omega
  have hw := A212Inverse.inverse_witness (s := L-1) hmOdd hlt (by rwa [hv]) hi
  rw [hv] at hw
  obtain ⟨hlo,hup⟩ := a212_height_bounds B t r hBt ht hr hrB
  change B^r ≤ h at hlo
  change h < 2*B^r at hup
  have hP : P = 2*B^r := by
    dsimp [P,B]; rw [← he, pow_succ, pow_mul]; omega
  have hbig : 300 < 2^v*h := by
    have hv' : 2 ≤ 2^v := Nat.pow_le_pow_right (n := 2) (by decide) (show 1 ≤ v by dsimp [v]; omega)
    have := Nat.mul_le_mul_right h hv'
    omega
  refine ⟨hhOdd, by omega, hbig, by omega, by omega, ?_, hw⟩
  intro p _ hp
  have := Nat.le_of_dvd (by omega : 0 < P-h) hp
  omega

end A212UpperFamily


private def a212FactorStep (B x : ℕ) : ℕ :=
  Nat.gcd x (2^(B*x)-1)

private def a212FactorIterate (B : ℕ) : ℕ → ℕ → ℕ
  | 0, x => x
  | fuel+1, x =>
    let y := a212FactorStep B x
    if y = x then x else a212FactorIterate B fuel y

private def a212MaxFactor (N B : ℕ) : ℕ :=
  a212FactorIterate B N N

theorem a212_step_fixed_iff (B x : ℕ) :
    a212FactorStep B x = x ↔ 2^(B*x) ≡ 1 [MOD x] := by
  have hpow : 1 ≤ (2:ℕ)^(B*x) := pow_pos (by decide : 0 < (2 : ℕ)) _

  unfold a212FactorStep
  constructor
  · intro h
    apply Nat.ModEq.symm
    apply (Nat.modEq_iff_dvd' hpow).mpr
    rw [← h] at hpow ⊢
    simpa only [h] using Nat.gcd_dvd_right x (2^(B*x)-1)
  · intro h
    exact Nat.gcd_eq_left ((Nat.modEq_iff_dvd' hpow).mp h.symm)

private theorem a212_step_preserves {B m x : ℕ} (hm : m ∣ x)
    (hmod : 2^(B*m) ≡ 1 [MOD m]) : m ∣ a212FactorStep B x := by
  apply Nat.dvd_gcd hm
  have hpow : 1 ≤ (2:ℕ)^(B*x) := pow_pos (by decide : 0 < (2 : ℕ)) _
  apply (Nat.modEq_iff_dvd' hpow).mp
  obtain ⟨k, hk⟩ := hm
  rw [hk, ← mul_assoc, pow_mul]
  simpa using (hmod.pow k).symm

private theorem a212_iterate_spec (B fuel x : ℕ) (hx : 0 < x)
    (hf : x ≤ fuel) :
    let y := a212FactorIterate B fuel x
    y ∣ x ∧ a212FactorStep B y = y ∧
      ∀ m, m ∣ x → (2^(B*m) ≡ 1 [MOD m]) → m ∣ y := by
  induction fuel generalizing x with
  | zero => omega
  | succ fuel ih =>
    by_cases he : a212FactorStep B x = x
    · simp only [a212FactorIterate, if_pos he]
      exact ⟨dvd_refl x, he, fun _ hm _ => hm⟩
    · simp only [a212FactorIterate, if_neg he]
      have hd : a212FactorStep B x ∣ x := Nat.gcd_dvd_left _ _
      have hp : 0 < a212FactorStep B x := Nat.gcd_pos_of_pos_left _ hx
      have hlt : a212FactorStep B x < x :=
        lt_of_le_of_ne (Nat.le_of_dvd hx hd) he
      obtain ⟨hyx, hyfix, hyp⟩ := ih (a212FactorStep B x) hp (by omega)
      exact ⟨dvd_trans hyx hd, hyfix, fun m hm hg => hyp m (a212_step_preserves hm hg) hg⟩

theorem a212_maxFactor_spec (N B : ℕ) (hN : 0 < N) :
    let y := a212MaxFactor N B
    y ∣ N ∧ (2^(B*y) ≡ 1 [MOD y]) ∧
      ∀ m, m ∣ N → (2^(B*m) ≡ 1 [MOD m]) → m ∣ y := by
  obtain ⟨hd, hf, hm⟩ := a212_iterate_spec B N N hN le_rfl
  exact ⟨hd, (a212_step_fixed_iff _ _).mp hf, hm⟩

theorem a212_existsUnique_maxFactor (N B : ℕ) (hN : 0 < N) :
    ∃! y, y ∣ N ∧ (2^(B*y) ≡ 1 [MOD y]) ∧
      ∀ m, m ∣ N → (2^(B*m) ≡ 1 [MOD m]) → m ∣ y := by
  have hy := a212_maxFactor_spec N B hN
  refine ⟨a212MaxFactor N B, hy, ?_⟩
  intro x hx
  exact Nat.dvd_antisymm (hy.2.2 x hx.1 hx.2.1) (hx.2.2 _ hy.1 hy.2.1)

/- Modular certificates for the odd parts 19 and 21 of A212844. -/
namespace A212844AdditionalRays

private theorem fold {a m k : ℕ} (hk : a^k ≡ 1 [MOD m]) (e : ℕ) :
    a^e ≡ a^(e%k) [MOD m] := by
  conv_lhs => rw [← Nat.mod_add_div e k, pow_add, pow_mul]
  simpa only [one_pow, mul_one] using (hk.pow (e/k)).mul_left (a^(e%k))

private structure Row where
  q : ℕ
  t : ℕ
  ps : List ℕ
  mask : ℕ

-- A bit at position x marks the residue x in the multiplicative monoid
-- generated by ps modulo q*t.
private def rows21 : List Row := [
  ⟨1, 8, [5, 13, 17], 34⟩,
  ⟨17, 64, [11], 16509204097989538948510618278641143953713978938631621580457480374580508563739856486438890600401138699233258245470147965454608385721382530711723285198045652695679680684839674904397624799261680236207525480162611632656765361592033271754889021911734757998759383090321164810⟩,
  ⟨5, 8, [11, 13], 137447877250⟩,
  ⟨3, 8, [19], 524290⟩,
  ⟨241, 8, [11, 19], 741962071724915167230233310124101328052284927353332630521862382497633987972460447794123408100705171715734327776242063202804559120326732662376766793122963156466193473059046254151570178696556197629075551876259131538285002420286845475875845250358351203679911452075397825572834602116048798023849529696642407160141258146117472810664400289437139153602451545680017779875077802305637750122636372177838378237903604043794347786698106131149759827655603919515715089060627492323475668361851775008979259677701679822692520322877018818953804545082022232108699010432962706973823500716272519170⟩,
  ⟨193, 16, [11, 19], 46522235520619768006194424714018930556745051367766282970004001589734258571117149748328739683649920970437672646136742152117792620250395047030165588653310058040848146635371720827503051972441270201241764365253664316009265020610808072419867388590208329165729603886077843120670349721022265072310777218451665108927408328673028936956464606148463257677198466396877344384178783966850946533971719669126679677874918996708036523276199602816607523879538653241246833343650490257301957450667396745318687118252577077200395466342765273185143340988538993868161379310747273832280290911345453378307427079377393077322389289943188437609709110001830334526072325933128282861510078833708152022222631641956549268331820471514691366988343519612265618518413268163811781887595321398202197728170614521321886421487356795880193166654408789407135227918189014590529771880064172845383376649967266431199416615107149053962389177342332116613103986141325890612103170⟩,
  ⟨577, 8, [11, 19], 1518204564469703290149447787432769684914147939108774293852698675264167504584043033110413768017666822669614299819235058572380735655128584993927058739097937708016241671331629154902211042662582293463962077557700766972651778274934325485902862932797736696021849345540245304529495508160011398410914750100403684075286840153384442150116919419498767268553959701429495696417274738431509809995035484598498358602810035859070382656925662944669868069541011429360641643598304687543724507798620383426780855428716691506883710198599414274732566959506675412181202334879823551786064516681889762864699975545503747730576556653508505365326700673493808824759500590980226937041003176512363411007876773986874756533999157580860881448602462275962210106301502010099622724168305514102995484324856137094221677419809936180780970189142773904052351420390966677039569386558871618721147158268796062107320397831782168700718245858752083996260024324033811490563493885954224928654981398138453006613815916273759438055987289816780484157709966621511272433642209241537796859744659607968551216354677797244200435168359917247704747688659618153416619263083713304400246898422299984365300243396507907662894848451469440012642759236980983908721522343164462045928287796411561154534857008285187310020668139216104367133857466872315265910072764778204851694240012085384801742797427638999944385540133794258786828870915847621130⟩,
  ]

private def closed (s : Row) : Bool :=
  let m := s.q*s.t
  s.mask.testBit (1%m) &&
    (List.range m).all fun i =>
      !s.mask.testBit i || s.ps.all fun p => s.mask.testBit ((p*i)%m)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem valid21 : rows21.all (fun s =>
    decide (Nat.Coprime s.q s.t ∧ s.t ∣ 64 ∧ (2:ℕ)^1440 ≡ 1 [MOD s.q] ∧ 0 < s.q*s.t)
      && closed s) = true := by decide +kernel

private theorem productMember {s : Row} (hclosed : closed s = true)
    (hm : 0 < s.q*s.t) {l : List ℕ} (hl : ∀ p ∈ l, p ∈ s.ps) :
    s.mask.testBit (l.prod % (s.q*s.t)) = true := by
  simp only [closed, Bool.and_eq_true, List.all_eq_true] at hclosed
  induction l with
  | nil => exact hclosed.1
  | cons p l ih =>
    have hi := ih (fun r hr => hl r (List.mem_cons_of_mem _ hr))
    have hc := hclosed.2 (l.prod % (s.q*s.t))
        (List.mem_range.mpr (Nat.mod_lt _ hm))
    simp [hi] at hc
    have hp := hc p (hl p (by simp))
    simpa only [List.prod_cons, Nat.mul_mod_mod] using hp

private def primes : List ℕ := [3,5,7,11,13,17,19]

private def rowCheck (h r : ℕ) (s : Row) : Bool :=
  primes.all (fun p => (64*2^r)%p != h%p || s.ps.contains p) &&
    !s.mask.testBit ((64*2^r+h*(s.q*s.t)-h) % (s.q*s.t))

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem covers21 : (List.range 1440).all (fun r => rows21.any (rowCheck 21 r)) = true := by
  decide +kernel

set_option maxRecDepth 10000 in
private theorem primePeriod : primes.all (fun p =>
    decide ((2:ℕ)^1440 ≡ 1 [MOD p])) = true := by decide +kernel

private theorem smallFactors {h e : ℕ} (hh : h=19 ∨ h=21) (he : 6 ≤ e)
    (hlarge : h < 2^e) {p : ℕ} (hp : p.Prime) (hd : p ∣ 2^e-h) (hp21 : p ≤ 21) :
    p ∈ primes := by
  have hp2 := hp.two_le
  have hres : 2^e ≡ h [MOD p] :=
    ((Nat.modEq_iff_dvd' hlarge.le).mpr hd).symm
  have hnot2 : p ≠ 2 := by
    intro hp2
    subst p
    have hz : 2^e ≡ 0 [MOD 2] := Nat.modEq_zero_iff_dvd.mpr (dvd_pow_self 2 (by omega))
    have H := hres.symm.trans hz
    rcases hh with rfl|rfl <;> contradiction
  interval_cases p <;> norm_num [primes] at *

private theorem hex (e : ℕ) (he : 6 ≤ e) : 2^e = 64*2^(e-6) := by
  nth_rw 1 [show e = 6+(e-6) by omega]
  rw [pow_add]
  rfl

private theorem reduce {e p : ℕ} (he : 6 ≤ e) (hp : (2:ℕ)^1440 ≡ 1 [MOD p]) :
    2^e ≡ 64*2^((e-6)%1440) [MOD p] := by
  rw [hex e he]
  exact (fold hp (e-6)).mul_left 64

private theorem rowExcludes {h e : ℕ} (hh : h=19 ∨ h=21) (he : 6 ≤ e)
    (hlarge : h < 2^e) (hsmooth : ∀ p : ℕ, p.Prime → p ∣ 2^e-h → p ≤ 21)
    {s : Row} (hvalid : Nat.Coprime s.q s.t ∧ s.t ∣ 64 ∧
      (2:ℕ)^1440 ≡ 1 [MOD s.q] ∧ 0 < s.q*s.t)
    (hsclosed : closed s = true) (hscheck : rowCheck h ((e-6)%1440) s = true) : False := by
  let N := 2^e-h
  let r := (e-6)%1440
  have hsum : N+h = 2^e := Nat.sub_add_cancel hlarge.le
  obtain ⟨hc, ht, hq, hm⟩ := hvalid
  have allFactors (p : ℕ) (hp : p.Prime) (hd : p ∣ N) : p ∈ s.ps := by
    have hpm := smallFactors hh he hlarge hp hd (hsmooth p hp hd)
    have hres : 2^e ≡ h [MOD p] :=
      ((Nat.modEq_iff_dvd' hlarge.le).mpr hd).symm
    have hper : (2:ℕ)^1440 ≡ 1 [MOD p] :=
      of_decide_eq_true (List.all_eq_true.mp primePeriod p hpm)
    have heq : (64*2^r)%p = h%p := (reduce he hper).symm.trans hres
    simp only [rowCheck, Bool.and_eq_true, List.all_eq_true] at hscheck
    simpa [show (64*2^((e-6)%1440))%p = h%p from heq] using hscheck.1 p hpm
  have hprod := productMember hsclosed hm
    (l := N.primeFactorsList) (fun p hp => allFactors p
      (Nat.prime_of_mem_primeFactorsList hp) (Nat.dvd_of_mem_primeFactorsList hp))
  rw [Nat.prod_primeFactorsList (Nat.sub_pos_of_lt hlarge).ne'] at hprod
  have h64 {a : ℕ} : 64*2^a ≡ 0 [MOD s.t] :=
    Nat.modEq_zero_iff_dvd.mpr (ht.trans (dvd_mul_right _ _))
  have hred : 2^e ≡ 64*2^r [MOD s.q*s.t] :=
    (Nat.modEq_and_modEq_iff_modEq_mul hc).mp
      ⟨reduce he hq, by rw [hex e he]; exact h64.trans h64.symm⟩
  let X := 64*2^r + h*(s.q*s.t) - h
  have hx : X+h = 64*2^r + h*(s.q*s.t) := by
    have := Nat.mul_le_mul_left h (show 1 ≤ s.q*s.t by omega)
    simp only [Nat.mul_one] at this
    dsimp [X]
    omega
  have hn : N ≡ X [MOD s.q*s.t] := by
    apply Nat.ModEq.add_right_cancel' h
    rw [hsum, hx]
    exact hred.trans (by simp [Nat.ModEq, Nat.add_mod, Nat.mul_mod])
  rw [show N % (s.q*s.t) = X % (s.q*s.t) from hn] at hprod
  simp [rowCheck, ← show r = (e-6)%1440 from rfl, X, hprod] at hscheck

theorem largePrimeDivisor21 (e : ℕ) (he : 6 ≤ e) :
    ∃ p : ℕ, p.Prime ∧ 21 < p ∧ p ∣ 2^e-21 := by
  have hlarge : 21 < 2^e := lt_of_lt_of_le (by decide : 21 < 2^6)
    (Nat.pow_le_pow_right (by decide) he)
  by_contra! hnone
  have hrows := List.all_eq_true.mp covers21 ((e-6)%1440)
    (List.mem_range.mpr (Nat.mod_lt _ (by decide)))
  obtain ⟨s, hs, hscheck⟩ := List.any_eq_true.mp hrows
  have hv := List.all_eq_true.mp valid21 s hs
  simp only [Bool.and_eq_true] at hv
  exact rowExcludes (Or.inr rfl) he hlarge
    (fun p hp hd => le_of_not_gt (fun h => hnone p hp h hd))
    (of_decide_eq_true hv.1) hv.2 hscheck

private def rows19 : List Row := [
  ⟨1, 8, [3, 11, 17], 10⟩,
  ⟨31, 8, [11, 13], 14152947535457843491599136281903601976134614133195758141128641306196716170⟩,
  ⟨151, 8, [11, 13, 17], 2249879169980888517773483195441463906420685134432558447796728675578335728260159584917592680256668499020836246334264737701093520255583785976298633880424272821940592720825639694244899571748870468745281520161977799467432687909939908635383458423657230063172040452103492461225010765149118213681670600659693526134605199044270674375609513624041188720661335809290614254210⟩,
  ⟨97, 64, [13], 1187526106753706566560676827974888826689288701295592575630160199820136431514220411834550817844860789794222611895411997266464919520619952083731351698618857426376707887478715319190503594141742721485893350618099031547981962276529832620144217528045883537533683162042329075107963242391386995077942897397725370233530643349470365644230067872855815937519678074918310446395776002258640098021404438993550085231142600554835443505321376468666648382830848944866586313357874782018930623190048327655066425075143731362158542472076976353898092261577888722790117607664620586747473067778790686930520498425059174619132762376854828499716566614747357731353233627413259131466631379086212432170644558309422361575197206769785340383213820515888630244680212597377336424090832219791922671870535983741616777069760624730507082541745523608490521919780933712154168831197424950037717716946145099444577658998137066881348166880237290780665172288498224562315004290638001760128412375698231790629826363520598969718415612938840734880413642720886658955504519988188010875446964767291874089011959919923204960339241896827701457285973397299943449113590956641543412893659306511616909602611821962473713052067188111478117345583306475594973580731756208526283426830261424439960382068354640930562682348326927887112273427018687637948781744304818711486560513143760260260735412956808492811166942440752628628945593129147865726631648768822984730107481828917532416853578758003312955970276238108332049124041603192884344793273072704947849238381977365983167058078266772556503742267726148870737909774890436746792498531740249079326911173295725561668397148692967760132422494677379586449594830127706004717439517518685701838614320640145013343304485371977889718477403638312423509628955631352236856146928935231937765293366561489203641913809595686142725927832761182432603338244601257860500936033335957845838291043622500778322698242⟩,
  ⟨257, 16, [13, 17], 2096937050962464000611314216642516111095716109410795594359466576088732748306874306870711480229894029497914352790057832171703009599180642835624276754046807225126111094603707965714787419860722079267822237215545082267345716667543764455944712724801827129124835619645103731424361855571187348439496171489602667773620138910772189282012955885531422001983838692962369421674114136926580746078191774911643757742085332957587143700195618847239390731983142915998701343359930007133019845895526835716301030282087187984349692435882265730952633840968359703083873493565625976395793273010140457259374888015384467636192361960205006112819216332810558774306599394064844882569698734877959848589357123617885812985529290791545131068519339062747845625110834654014307213917239476527573011343969028602486845458833299325087417031749903764876399325697827512982188830658941475479870427176544877518948940837681478053841529919938745182161608719946073340103572855062176357266656812746601482271177991780193831880030169010483084916224827848081381640207800888238969517721454270315041251223472445079750828416169570805987682585988547578977255200951022798839586747282624256419665457636765287011201715170324813049781935910583464596570207259735808354708359095754662654582595586⟩,
  ⟨257, 16, [3, 5], 45053502859736759492908543284991850605721402343007780632329402751351812214213136950317331235027421960443809463298226314160157563844389969034311217072270904717559243218381186137865590763904635031633546228476519761717759521617586439664875232411308366658827191602513578883873107744566773843479036010863051142026396340433632644094522873273456346863228893358717734850114084909028539793090331037442744433437571616225246106280289815103324930927061177715918753200898761179600974752308199846614093187204140825527064850224053565487517168469546707009191947932759308200101858804454669347264801288762636039251056152348473657923824500521931254293357956566307418131264502235799931769745661449769927641764151938050964004663109753766174976270359565008176075470157693242521697249206814896025095860619798784767737751022244471581397680489964181455096151775247148951110554449302375015328143567739821186585644386414294668305834363279437061535241133653567254339309636093213090526467511508473045175554471347693594121784183307388558249902363891439634509325506967616798191966760605058084907656676195742750201254738124974326184010942141996186362462055343482468341271445552286684853600503425789341985329685463692773951890381731540970988562784221813056731634087920170⟩,
  ⟨61, 8, [3, 5], 97554644015891196519935067121275915914307317118406021574440161454398663059883253215290683702501024278998237218007484782823549929324644663853610⟩,
  ⟨181, 8, [3, 5], 3802803449271748128043905130551665412562262668776380541194435658283932295783514622384049717845850187268127330190097099016158364837513147500508810402140270243108963450010600897156070111274613920522417653262206755161410209326678258071488190625569439056491181329150268846186844301097906241661226042471724682474706025828755248360001441386429990891605587960605184967085001641084216094237903270053214685957162030999963322734699520286827050⟩,
  ⟨433, 8, [3, 5], 7265214671883973644401829531666042568871976890159509720986602762126892727447104958345150327633980926096285838744234476483823137352237468351152805369359509471138176212923837397256881732782596018788115537128417007596872058407832628388909983705542881019151739202164913241297871871363280667318564884128942435596775658071949865251480427060096594563261000961439979667958444302241817764847786424477907684354260857960152805836706173992863140101507245315191290021809070826756128896520771857516955219964299543251587320751580011863503114368687315787961854853135610134815231827827024458054851813210657470204785384997489092664475414435235380278683550335940527227124398846750093053672504901940868749185458557768296393960788227020434080872997592340003502178631675684588755136057237218681136725537825872817172636738702433301573316260210176593047993674193781777827386013329506730358261027707069926935383094646490225970644542548285550627880276883407839383200433868935790487920691997088337836109915007379642577837053423879819969462561976339572369471653972650⟩,
  ⟨31, 8, [3, 5], 297948460613735567423706778266544381997897425429672537634406284320466569770⟩,
  ⟨1, 8, [3, 11, 17], 10⟩,
  ⟨1, 8, [11, 17], 10⟩,
  ]
private theorem valid19 : rows19.all (fun s =>
    decide (Nat.Coprime s.q s.t ∧ s.t ∣ 64 ∧ (2:ℕ)^1440 ≡ 1 [MOD s.q] ∧ 0 < s.q*s.t)
      && closed s) = true := by decide +kernel



private def exceptionCheck (r : ℕ) : Bool :=
  (r % 720 == 0) &&
  primes.all (fun p => (64*2^r)%p != 19%p || ([3,5] : List ℕ).contains p)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem covers19 : (List.range 1440).all
    (fun r => rows19.any (rowCheck 19 r) || exceptionCheck r) = true := by
  decide +kernel

private theorem boundedSmooth {N : ℕ} (hN : 0 < N)
    (hs : ∀ p : ℕ, p.Prime → p ∣ N → p=3 ∨ p=5)
    (h3 : ¬27 ∣ N) (h5 : ¬25 ∣ N) : N ≤ 45 := by
  have factor (l : List ℕ) (h : ∀ p ∈ l, p=3 ∨ p=5) :
      ∃ a b : ℕ, l.prod = 3^a*5^b := by
    induction l with
    | nil => exact ⟨0,0,by simp⟩
    | cons p l ih =>
      obtain ⟨a,b,hab⟩ := ih fun q hq => h q (by simp [hq])
      rcases h p (by simp) with rfl|rfl
      · exact ⟨a+1,b,by simp [hab,pow_succ]; ring⟩
      · exact ⟨a,b+1,by simp [hab,pow_succ]; ring⟩
  obtain ⟨a,b,hab⟩ := factor N.primeFactorsList (fun p hp =>
    hs p (Nat.prime_of_mem_primeFactorsList hp) (Nat.dvd_of_mem_primeFactorsList hp))
  rw [Nat.prod_primeFactorsList hN.ne'] at hab
  have ha : a ≤ 2 := by
    by_contra! h
    apply h3
    rw [hab]
    exact (pow_dvd_pow 3 (show 3 ≤ a by omega)).trans (dvd_mul_right _ _)
  have hb : b ≤ 1 := by
    by_contra! h
    apply h5
    rw [hab]
    exact (pow_dvd_pow 5 (show 2 ≤ b by omega)).trans (dvd_mul_left _ _)
  rw [hab]
  exact Nat.mul_le_mul (Nat.pow_le_pow_right (by decide) ha)
    (Nat.pow_le_pow_right (by decide) hb)

set_option maxRecDepth 3000 in
theorem largePrimeDivisor19 (e : ℕ) (he : 7 ≤ e) :
    ∃ p : ℕ, p.Prime ∧ 19 < p ∧ p ∣ 2^e-19 := by
  have hlarge : 19 < 2^e := lt_of_lt_of_le (by decide : 19 < 2^7)
    (Nat.pow_le_pow_right (by decide) he)
  have he6 : 6 ≤ e := by omega
  by_contra! hnone
  have hsmall (p : ℕ) (hp : p.Prime) (hd : p ∣ 2^e-19) : p ≤ 21 :=
    le_trans (le_of_not_gt (fun h => hnone p hp h hd)) (by decide : 19 ≤ 21)
  have hrow := List.all_eq_true.mp covers19 ((e-6)%1440)
    (List.mem_range.mpr (Nat.mod_lt _ (by decide)))
  simp only [Bool.or_eq_true] at hrow
  rcases hrow with hrow|hExcept
  · obtain ⟨s, hs, hscheck⟩ := List.any_eq_true.mp hrow
    have hv := List.all_eq_true.mp valid19 s hs
    simp only [Bool.and_eq_true] at hv
    exact rowExcludes (Or.inl rfl) he6 hlarge hsmall
      (of_decide_eq_true hv.1) hv.2 hscheck
  · simp only [exceptionCheck, Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at hExcept
    have he720 : (e-6)%720 = 0 := by omega
    have hsome (p : ℕ) (hp : p.Prime) (hd : p ∣ 2^e-19) : p=3 ∨ p=5 := by
      have hpMem := smallFactors (Or.inl rfl) he6 hlarge hp hd (hsmall p hp hd)
      have hper : (2:ℕ)^1440 ≡ 1 [MOD p] :=
        of_decide_eq_true (List.all_eq_true.mp primePeriod p hpMem)
      have hres : 2^e ≡ 19 [MOD p] :=
        ((Nat.modEq_iff_dvd' hlarge.le).mpr hd).symm
      have heq : (64*2^((e-6)%1440))%p = 19%p := (reduce he6 hper).symm.trans hres
      simpa [heq] using hExcept.2 p hpMem
    have notDiv {m : ℕ} (hper : (2:ℕ)^720 ≡ 1 [MOD m])
        (hne : ¬(64 ≡ 19 [MOD m])) : ¬m ∣ 2^e-19 := by
      intro hd
      have hres : 2^e ≡ 19 [MOD m] :=
        ((Nat.modEq_iff_dvd' hlarge.le).mpr hd).symm
      rw [hex e he6] at hres
      have h64 := (fold hper (e-6)).mul_left 64
      rw [he720, pow_zero, Nat.mul_one] at h64
      exact hne (h64.symm.trans hres)
    have hb := boundedSmooth (Nat.sub_pos_of_lt hlarge) hsome
      (notDiv (m := 27) (by decide +kernel) (by decide))
      (notDiv (m := 25) (by decide +kernel) (by decide))
    have hp := Nat.pow_le_pow_right (by decide : 0 < (2:ℕ)) he
    norm_num at hp
    omega

end A212844AdditionalRays

/- Witness indices for the rays with odd parts 19 and 21. -/

namespace A212844AdditionalRays

private theorem oddRay (h : ℕ) (hh : h = 19 ∨ h = 21)
    (obstruction : ∀ e : ℕ, 7 ≤ e →
      ∃ p : ℕ, p.Prime ∧ h < p ∧ p ∣ 2^e-h)
    (v : ℕ) (hv : 1 ≤ v) : ∃ n : ℕ, 1 ≤ n ∧ OeisA212844.a n = 2^v*h := by
  by_cases hs : v < 3
  · apply OMA.R_OeisA212844_conjecture_R1_H2_R1.even_upto_300
    · exact (dvd_pow_self 2 (by omega : v ≠ 0)).trans (dvd_mul_right _ _)
    · rcases hh with rfl|rfl <;> interval_cases v <;> decide
  let e := 2^v+2-v
  have growth (j : ℕ) (hj : 3 ≤ j) : j+7 ≤ 2^j+2 := by
    induction j,hj using Nat.le_induction with
    | base => decide
    | succ j hj ih => rw [pow_succ]; omega
  have he : 7 ≤ e := by
    dsimp [e]
    have := growth v (by omega)
    omega
  obtain ⟨p,hp,hph,hd⟩ := obstruction e he
  have hlarge : h < 2^e :=
    lt_of_lt_of_le (by rcases hh with rfl|rfl <;> decide : h < 2^7)
      (Nat.pow_le_pow_right (by decide) he)
  have hpmod : 2^e ≡ h [MOD p] := ((Nat.modEq_iff_dvd' hlarge.le).mpr hd).symm
  have h19 : 19 ≤ h := by rcases hh with h|h <;> omega
  exact ⟨_, Nat.mul_pos (by positivity) hp.pos,
    OMA.R_OeisA212844_conjecture_R1.prime_part v h p hp
      (hp.odd_of_ne_two (by omega)) hph hpmod⟩

theorem nineteen_ray (v : ℕ) (hv : 1 ≤ v) :
    ∃ n : ℕ, 1 ≤ n ∧ OeisA212844.a n = 2^v*19 :=
  oddRay 19 (Or.inl rfl) largePrimeDivisor19 v hv

theorem twentyone_ray (v : ℕ) (hv : 1 ≤ v) :
    ∃ n : ℕ, 1 ≤ n ∧ OeisA212844.a n = 2^v*21 :=
  oddRay 21 (Or.inr rfl) (fun e he => largePrimeDivisor21 e (by omega)) v hv

end A212844AdditionalRays

namespace OMA.R_OeisA212844_conjecture_R1_H2_R1_H2_R2

/-- When the inverse difference is prime, only a single modular power
needs to be tested before seeking another index. -/
def H1 : Prop := ∀ h s : ℕ, Odd h → 13 ≤ h → h ≠ 19 → h ≠ 21 → 1 ≤ s →
    let v := s+2
    let N := 2^s*h-1
    300 < 2^v*h → h < 2^(2^v+2-v) →
    (∀ p : ℕ, p.Prime → p ∣ 2^(2^v+2-v)-h → p ≤ h) →
    N.Prime → ¬ 2^(2^v) ≡ 1 [MOD N] →
    ∃ n : ℕ, 1 ≤ n ∧ OeisA212844.a n = 2^v*h

/-- For a composite inverse difference, descent by gcd finds its greatest
divisor satisfying the required period. The remaining targets need an
index outside this inverse-divisor construction. -/
def H2 : Prop := ∀ h s : ℕ, Odd h → 13 ≤ h → h ≠ 19 → h ≠ 21 → 1 ≤ s →
    let v := s+2
    let N := 2^s*h-1
    300 < 2^v*h → h < 2^(2^v+2-v) →
    (∀ p : ℕ, p.Prime → p ∣ 2^(2^v+2-v)-h → p ≤ h) →
    ¬ N.Prime → (∀ m : ℕ, m ∣ N → 2^(2^v*m) ≡ 1 [MOD m] → m ≤ h) →
    ∃ n : ℕ, 1 ≤ n ∧ OeisA212844.a n = 2^v*h

theorem main : H1 → H2 → OMA.R_OeisA212844_conjecture_R1_H2_R1.H2 := by
  intro prime composite h v ho hlo hv htarget hsmall hsmooth
  have hv3 : 3 ≤ v := by
    by_contra! hle
    interval_cases v <;> norm_num at hsmall htarget <;> omega
  let s := v-2
  have hv' : v = s+2 := by dsimp [s]; omega
  have hs : 1 ≤ s := by dsimp [s]; omega
  by_cases h19 : h = 19
  · subst h
    exact A212844AdditionalRays.nineteen_ray v hv
  by_cases h21 : h = 21
  · subst h
    exact A212844AdditionalRays.twentyone_ray v hv
  let N := 2^s*h-1
  have hpow : 2 ≤ 2^s := Nat.pow_le_pow_right (n := 2) (by decide) hs
  have hNh : h < N := by
    have := Nat.mul_le_mul_right h hpow
    dsimp [N]; omega
  have heven : Even (2^s*h) :=
    ((even_two.pow_of_ne_zero (by omega : s ≠ 0))).mul_right h
  have hNodd : Odd N := by
    obtain ⟨j,hj⟩ := heven
    exact ⟨j-1, by dsimp [N]; omega⟩
  have solve (m : ℕ) (hm : m ∣ N) (hlt : h < m)
      (hcycle : 2^(2^v*m) ≡ 1 [MOD m]) :
      ∃ n : ℕ, 1 ≤ n ∧ OeisA212844.a n = 2^v*h := by
    have hi : 2^s*h ≡ 1 [MOD m] :=
      ((Nat.modEq_iff_dvd' (by dsimp [N] at hNh; omega : 1 ≤ 2^s*h)).mpr hm).symm
    have hmOdd : Odd m := hNodd.of_dvd_nat hm
    refine ⟨2^v*m, Nat.mul_pos (by positivity) (by omega), ?_⟩
    rw [hv'] at hcycle ⊢
    exact A212Inverse.inverse_witness hmOdd hlt hcycle hi
  by_cases hp : N.Prime
  · by_cases hc : 2^(2^v) ≡ 1 [MOD N]
    · apply solve N (dvd_refl N) hNh
      simpa only [pow_mul, one_pow] using hc.pow N
    · have branch := prime h s ho hlo h19 h21 hs
      dsimp only at branch
      rw [← hv'] at branch
      exact branch htarget hsmall hsmooth hp hc
  · obtain ⟨hd,hcycle,hmax⟩ := a212_maxFactor_spec N (2^v) (by omega)
    by_cases hlt : h < a212MaxFactor N (2^v)
    · exact solve _ hd hlt hcycle
    · have branch := composite h s ho hlo h19 h21 hs
      dsimp only at branch
      rw [← hv'] at branch
      apply branch htarget hsmall hsmooth hp
      intro m hm hc
      have hpos := Nat.pos_of_dvd_of_pos hd (by omega : 0 < N)
      exact (Nat.le_of_dvd hpos (hmax m hm hc)).trans (le_of_not_gt hlt)

end OMA.R_OeisA212844_conjecture_R1_H2_R1_H2_R2
