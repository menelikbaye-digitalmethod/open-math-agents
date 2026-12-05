import OMAReductions.R_oeis_a230596_R1
import Mathlib

/-!
The class 4 modulo 15 needs separate treatment only when 1 + 2(n − 1)² is prime.
If this norm is composite, conjugating one factor of 1 + (n − 1)√−2
produces a triangular-product witness with x = 1. The two remaining
hypotheses isolate the even and odd inputs of prime norm.
-/

namespace OMA.R_oeis_a230596_R1_H1_R2

private lemma sq_mod_two (a : ℕ) : (a ^ 2) % 2 = a % 2 := by
  rw [Nat.pow_mod]
  have h : a % 2 = 0 ∨ a % 2 = 1 := by omega
  rcases h with h | h <;> rw [h]

lemma witness_one_of_norm {S u v : ℕ} (hu : 1 < u) (h : u ^ 2 + 2 * v ^ 2 = 1 + 2 * S ^ 2) :
    ∃ y z t : ℕ, 0 < y ∧ y ≤ z ∧ y + z = S ∧ y * z = t * (t + 1) / 2 := by
  have hu' : u % 2 = 1 := by
    have hh : (u^2) % 2 = 1 := by omega
    rwa [sq_mod_two] at hh
  let t := u / 2
  have ht : 0 < t := by dsimp [t]; omega
  have hut : u = 2*t+1 := by dsimp [t]; omega
  have hrel : S^2 = v^2 + 2*(t*(t+1)) := by rw [hut] at h; nlinarith
  have hv2 : v^2 < S^2 := by linarith [Nat.mul_pos ht (Nat.succ_pos t)]
  have hv : v < S := lt_of_not_ge fun hge => (not_lt_of_ge (Nat.pow_le_pow_left hge 2)) hv2
  have hm : S % 2 = v % 2 := by
    rw [← sq_mod_two S, ← sq_mod_two v]
    omega
  let y := (S-v) / 2
  let z := (S+v) / 2
  have hy : 2*y+v = S := by dsimp [y]; omega
  have hz : 2*z = S+v := by dsimp [z]; omega
  have hp : 4*(y*z) + v^2 = S^2 := by
    calc
      _ = (2*y)*(2*z) + v^2 := by ring
      _ = (2*y)*(S+v) + v^2 := by rw [hz]
      _ = (2*y+v)*S := by rw [← hy]; ring
      _ = _ := by rw [hy, pow_two]
  refine ⟨y,z,t, by omega, by omega, by omega, ?_⟩
  have htri : t*(t+1) = 2*(y*z) := by omega
  rw [htri, Nat.mul_div_cancel_left _ (by decide : 0 < 2)]

private lemma im_ne_zero_of_nonunit_factor {S : ℕ} {β γ : Zsqrtd (-2)}
    (hm : β * γ = ⟨1, S⟩) (hβ : ¬ IsUnit β) : β.im ≠ 0 := by
  intro h
  have hre := congrArg Zsqrtd.re hm
  change β.re * γ.re + (-2)*β.im*γ.im = 1 at hre
  rw [h] at hre
  simp only [mul_zero, zero_mul, add_zero] at hre
  have hu : IsUnit β.re := isUnit_iff_dvd_one.mpr ⟨γ.re, hre.symm⟩
  have he : (β.re : Zsqrtd (-2)) = β := Zsqrtd.ext rfl (by simpa using h.symm)
  exact hβ (he ▸ (show IsUnit (β.re : Zsqrtd (-2)) from hu.map (Int.castRingHom (Zsqrtd (-2)))))

private lemma witness_one_of_factor {S : ℕ} {β γ : Zsqrtd (-2)} (hm : β * γ = ⟨1, S⟩)
    (hβ : ¬ IsUnit β) (hγ : ¬ IsUnit γ) :
    ∃ y z t : ℕ, 0 < y ∧ y ≤ z ∧ y + z = S ∧ y * z = t * (t + 1) / 2 := by
  have hβim := im_ne_zero_of_nonunit_factor (S := S) hm hβ
  have hγim := im_ne_zero_of_nonunit_factor (S := S) ((mul_comm γ β).trans hm) hγ
  let δ := β * star γ
  have hD : δ.re = 1 + 4*(β.im*γ.im) := by
    have h := congrArg Zsqrtd.re hm
    change β.re * γ.re + (-2)*β.im*γ.im = 1 at h
    change β.re * γ.re + (-2)*β.im*(-γ.im) = _
    linarith
  have hU : 1 < δ.re.natAbs := by
    have hn : β.im * γ.im ≠ 0 := mul_ne_zero hβim hγim
    omega
  have hN : δ.re.natAbs^2 + 2 * δ.im.natAbs^2 = 1 + 2*S^2 := by
    have he : δ.norm = (⟨1, (S : ℤ)⟩ : Zsqrtd (-2)).norm := by
      change (β * star γ).norm = _
      rw [Zsqrtd.norm_mul, Zsqrtd.norm_conj, ← Zsqrtd.norm_mul, hm]
    simp only [Zsqrtd.norm_def] at he
    change δ.re * δ.re - (-2)*δ.im*δ.im = 1*1 - (-2)*(S:ℤ)*(S:ℤ) at he
    have hR := congrArg Int.natAbs (show δ.re^2 + 2*δ.im^2 = 1 + 2*(S:ℤ)^2 by nlinarith)
    rw [Int.natAbs_add_of_nonneg (by positivity) (by positivity), Int.natAbs_add_of_nonneg (by positivity) (by positivity)] at hR
    norm_num [Int.natAbs_pow, Int.natAbs_mul] at hR
    exact hR
  exact witness_one_of_norm hU hN

private lemma norm_nonneg (z : Zsqrtd (-2)) : 0 ≤ z.norm := Zsqrtd.norm_nonneg (by decide) z

private lemma norm_pos {z : Zsqrtd (-2)} (hz : z ≠ 0) : 0 < z.norm :=
  lt_of_le_of_ne (norm_nonneg z) (Ne.symm (fun h => hz ((Zsqrtd.norm_eq_zero_iff (by decide) _).mp h)))

private lemma rat_norm (z : Zsqrtd (-2)) : (z.norm : ℚ) = (z.re : ℚ)^2 + 2*(z.im : ℚ)^2 := by
  simp only [Zsqrtd.norm_def]
  push_cast
  ring

private lemma norm_rem_lt (x : Zsqrtd (-2)) {y q : Zsqrtd (-2)} (hy : y ≠ 0)
    (hq₁ : q.re = round (↑(x * star y).re / (y.norm : ℚ)))
    (hq₂ : q.im = round (↑(x * star y).im / (y.norm : ℚ))) : (x - y * q).norm < y.norm := by
  let z := x * star y
  let N := (y.norm : ℚ)
  have hN : 0 < N := by dsimp [N]; exact_mod_cast norm_pos hy
  have hs : (x - y*q) * star y = z - (y.norm : Zsqrtd (-2))*q := by
    rw [sub_mul, mul_right_comm y q, ← Zsqrtd.norm_eq_mul_conj]
  have he : ((x - y*q).norm : ℚ) * N = ((z.re : ℚ) - N*(q.re : ℚ))^2 +
      2*((z.im : ℚ) - N*(q.im : ℚ))^2 := by
    have hmul : ((x-y*q).norm : ℚ) * N = (((x-y*q)*star y).norm : ℚ) := by
      rw [Zsqrtd.norm_mul, Zsqrtd.norm_conj, Int.cast_mul]
    rw [hmul, hs, rat_norm]
    change (↑(z.re - (y.norm*q.re + (-2)*0*q.im)) : ℚ)^2 +
      2*(↑(z.im - (y.norm*q.im + 0*q.re)) : ℚ)^2 = _
    push_cast
    ring
  have hr (a : ℤ) : ((a : ℚ) - N*(round ((a : ℚ)/N) : ℚ))^2 ≤ N^2/4 := by
    have h := abs_sub_round ((a : ℚ)/N)
    have h' : ((a : ℚ)/N - (round ((a : ℚ)/N) : ℚ))^2 ≤ (1/2 : ℚ)^2 := by
      apply sq_le_sq.mpr
      simpa using h
    rw [show (a : ℚ) - N*(round ((a : ℚ)/N) : ℚ) = N*((a : ℚ)/N - round ((a : ℚ)/N)) by
      rw [mul_sub, mul_div_cancel₀ _ hN.ne'], mul_pow]
    exact (mul_le_mul_of_nonneg_left h' (sq_nonneg N)).trans_eq (by ring)
  change q.re = round ((z.re : ℚ)/N) at hq₁
  change q.im = round ((z.im : ℚ)/N) at hq₂
  have hlt : ((x - y*q).norm : ℚ) * N < N*N := by
    rw [he, hq₁, hq₂]
    nlinarith [hr z.re, hr z.im, sq_pos_of_pos hN]
  have hl : ((x - y*q).norm : ℚ) < (y.norm : ℚ) := lt_of_mul_lt_mul_right hlt hN.le
  exact_mod_cast hl

private lemma norm_dvd_of_alpha_dvd_nat {S m : ℕ} (h : (⟨1, (S:ℤ)⟩ : Zsqrtd (-2)) ∣ ↑m) :
    1+2*S^2 ∣ m := by
  obtain ⟨b,hb⟩ := h
  have hr := congrArg Zsqrtd.re hb
  have hi := congrArg Zsqrtd.im hb
  change (m : ℤ) = 1*b.re + (-2)*(S:ℤ)*b.im at hr
  change (0 : ℤ) = 1*b.im + (S:ℤ)*b.re at hi
  have he : b.im = -(S:ℤ)*b.re := by linarith
  have ht : ((1 : ℤ)+2*(S:ℤ)^2) ∣ (m : ℤ) := ⟨b.re, by rw [he] at hr; nlinarith⟩
  exact_mod_cast ht

/-- The prime-norm restriction comes from an explicit Euclidean algorithm and not a search bound. -/
lemma composite_norm_branch {S : ℕ} (hS : 0 < S) (hc : ¬ (1+2*S^2).Prime) :
    ∃ y z t : ℕ, 0 < y ∧ y ≤ z ∧ y + z = S ∧ y * z = t * (t + 1) / 2 := by
  let quo (x y : Zsqrtd (-2)) : Zsqrtd (-2) :=
    ⟨round (↑(x * star y).re / (y.norm : ℚ)), round (↑(x * star y).im / (y.norm : ℚ))⟩
  let : EuclideanDomain (Zsqrtd (-2)) := {
    __ := (inferInstance : CommRing (Zsqrtd (-2)))
    __ := (inferInstance : Nontrivial (Zsqrtd (-2)))
    quotient := quo
    quotient_zero := by intro x; simp [quo]; rfl
    remainder := fun x y => x - y*quo x y
    quotient_mul_add_remainder_eq := by intro x y; ring
    r := fun x y => x.norm.natAbs < y.norm.natAbs
    r_wellFounded := (measure (Int.natAbs ∘ Zsqrtd.norm)).wf
    remainder_lt := by
      intro a b hb
      have h := norm_rem_lt a (q := quo a b) hb rfl rfl
      exact Int.ofNat_lt.mp (by simpa only [Int.natAbs_of_nonneg (norm_nonneg _)] using h)
    mul_left_not_lt := by
      intro a b hb
      rw [Zsqrtd.norm_mul, Int.natAbs_mul]
      exact not_lt_of_ge (le_mul_of_one_le_right (Nat.zero_le _) (by
        have hp := norm_pos hb
        omega)) }
  let N := 1+2*S^2
  let a₀ : Zsqrtd (-2) := ⟨1,(S : ℤ)⟩
  have hN : 2 ≤ N := by dsimp [N]; have := pow_pos hS 2; omega
  have hN' : ((N : ℕ) : ℤ) = a₀.norm := by
    rw [Zsqrtd.norm_def]
    change ((1+2*S^2 : ℕ) : ℤ) = (1:ℤ)*1 - (-2)*(S:ℤ)*(S:ℤ)
    push_cast
    ring
  have hnu : ¬ IsUnit a₀ := by
    rw [← Zsqrtd.norm_eq_one_iff' (by decide), ← hN']
    omega
  have hni : ¬ Irreducible a₀ := by
    intro hi
    obtain ⟨a,b,ha,hb,hab⟩ := (Nat.not_prime_iff_exists_mul_eq hN).mp hc
    have hD : a₀ ∣ ((N : ℕ) : Zsqrtd (-2)) := by
      refine ⟨star a₀, ?_⟩
      rw [← Zsqrtd.norm_eq_mul_conj, ← hN', Int.cast_natCast]
    rw [← hab, Nat.cast_mul] at hD
    have hp : Prime a₀ := UniqueFactorizationMonoid.irreducible_iff_prime.mp hi
    rcases hp.dvd_mul.mp hD with h | h
    · have hd := norm_dvd_of_alpha_dvd_nat (S := S) h
      exact (not_le_of_gt ha) (Nat.le_of_dvd (Nat.pos_of_ne_zero (by intro h0; rw [h0, zero_mul] at hab; omega)) hd)
    · have hd := norm_dvd_of_alpha_dvd_nat (S := S) h
      exact (not_le_of_gt hb) (Nat.le_of_dvd (Nat.pos_of_ne_zero (by intro h0; rw [h0, mul_zero] at hab; omega)) hd)
  by_contra h
  apply hni
  refine ⟨hnu, fun β γ he => ?_⟩
  by_cases hβ : IsUnit β
  · exact Or.inl hβ
  by_cases hγ : IsUnit γ
  · exact Or.inr hγ
  exact (h (witness_one_of_factor (S := S) he.symm hβ hγ)).elim

/-- Even inputs with prime norm. -/
def H1 : Prop := ∀ n : ℕ, n % 30 = 4 → 4 < n → (1 + 2 * (n - 1) ^ 2).Prime →
  ∃ x y z p t : ℕ, 0 < x ∧ x ≤ y ∧ y ≤ z ∧ x + y + z = n ∧
    x * y * z = t * (t + 1) / 2 ∧ p.Prime ∧ p ≠ 2 ∧ 8 * x + 1 = p ^ 2

/-- Odd inputs with prime norm. -/
def H2 : Prop := ∀ n : ℕ, n % 30 = 19 → (1 + 2 * (n - 1) ^ 2).Prime →
  ∃ x y z p t : ℕ, 0 < x ∧ x ≤ y ∧ y ≤ z ∧ x + y + z = n ∧
    x * y * z = t * (t + 1) / 2 ∧ p.Prime ∧ p ≠ 2 ∧ 8 * x + 1 = p ^ 2

theorem main : H1 → H2 → OMA.R_oeis_a230596_R1.H1 := by
  intro h₁ h₂ n hn hn'
  by_cases hp : (1 + 2 * (n - 1)^2).Prime
  · by_cases hm : n % 30 = 4
    · exact h₁ n hm hn' hp
    · exact h₂ n (by omega) hp
  · obtain ⟨y, z, t, hy, hyz, hsum, hprod⟩ := composite_norm_branch (by omega) hp
    exact ⟨1, y, z, 3, t, by decide, hy, hyz, by omega, by simpa using hprod, Nat.prime_three,
      by decide, by decide⟩

end OMA.R_oeis_a230596_R1_H1_R2
