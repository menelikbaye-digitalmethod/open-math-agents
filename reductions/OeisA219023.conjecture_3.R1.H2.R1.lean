import OMAReductions.R_OeisA219023_conjecture_3_R1
import Mathlib

-- Credit: @i-kacba

/-! # A quarter threshold for Sun's prime triples (OEIS A219023, conjecture 3)

For the open range of @prathameshnium's reduction, weight a prime power
q^k by the square of its normalized von Mangoldt value, namely 1/k².
A true triple contributes one. After removing the impossible square endpoint,
each false positive has an odd exponent at least three. Spacing makes these
exponents distinct within a row, so their total weight is less than one quarter.

The remaining tasks ask for positive correlation in every row and a stronger
bound on the exceptional rows near higher prime powers. These exceptional
rows lie in a set of natural density zero. -/

namespace OMA.R_OeisA219023_conjecture_3_R1_H2_R1

/- The two shifts lie on opposite sides of n². Once the square endpoint
p=n−1 is removed, a composite prime-power shift fixes the order n up to
two consecutive integers near a prime raised to an odd power. -/

namespace SunExceptionalOrder

theorem shift_windows {n p : ℕ} (hn : 2 ≤ n) (hp : p+1 < n) :
    (n-1)^2 < n^2-n-p ∧ n^2-n-p < n^2 ∧
    n^2 < n^2+n+p ∧ n^2+n+p < (n+1)^2 := by
  have h₁ : n^2 = n*n := pow_two _
  have h₂ : (n-1)^2 + 2*n = n^2 + 1 := by
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
    simp only [Nat.succ_sub_one, Nat.succ_eq_add_one]
    ring
  have h₃ : (n+1)^2 = n^2 + 2*n+1 := by ring
  have hn₂ : 2*n ≤ n^2 := by
    rw [pow_two]
    exact Nat.mul_le_mul_right n hn
  omega

theorem genuine_avoids_endpoint {n p : ℕ} (hp : p < n) (hl : (n^2-n-p).Prime) :
    p+1 < n := by
  by_contra! h
  have hn : n=p+1 := by omega
  subst n
  have hform : (p+1)^2 = p^2 + (p+1) + p := by ring
  have hs : (p+1)^2-(p+1)-p = p^2 := by omega
  rw [hs] at hl
  exact Nat.Prime.not_prime_pow (le_refl 2) hl

private theorem not_square_between {m t : ℕ} (hlo : m^2 < t) (hhi : t < (m+1)^2) :
    ¬ IsSquare t := by
  rintro ⟨z,rfl⟩
  rw [← pow_two] at hlo hhi
  have h₁ := (Nat.pow_lt_pow_iff_left (by decide : 2 ≠ 0)).mp hlo
  have h₂ := (Nat.pow_lt_pow_iff_left (by decide : 2 ≠ 0)).mp hhi
  omega

private theorem odd_power_of_exception {t : ℕ} (h : IsPrimePow t)
    (hc : ¬ t.Prime) (hs : ¬ IsSquare t) :
    ∃ q k : ℕ, q.Prime ∧ Odd k ∧ 3 ≤ k ∧ q^k = t := by
  obtain ⟨q,k,hq,hk,ht⟩ := (isPrimePow_nat_iff t).mp h
  have hodd : Odd k := by
    obtain ⟨j,hj⟩ | ho := Nat.even_or_odd k
    · exact (hs ⟨q^j,by rw [← ht,hj,pow_add]⟩).elim
    · exact ho
  refine ⟨q,k,hq,hodd,?_,ht⟩
  by_contra! hh
  obtain ⟨j,hj⟩ := hodd
  have he : k=1 := by omega
  exact hc (by simpa [← ht,he] using hq)

/-- A relaxed witness which fails primality produces a prime odd power in
one of the two windows. The square root locates n and the shift fixes p. -/
theorem locate_bad_witness {n p : ℕ} (hn : 2 ≤ n) (hp : p+1 < n)
    (hl : IsPrimePow (n^2-n-p)) (hu : IsPrimePow (n^2+n+p))
    (hbad : ¬ ((n^2-n-p).Prime ∧ (n^2+n+p).Prime)) :
    ∃ q k : ℕ, q.Prime ∧ Odd k ∧ 3 ≤ k ∧
      ((n = (q^k).sqrt+1 ∧ q^k = n^2-n-p) ∨
       (n = (q^k).sqrt ∧ q^k = n^2+n+p)) := by
  obtain ⟨h₁,h₂,h₃,h₄⟩ := shift_windows hn hp
  have hh : n-1+1=n := by omega
  by_cases hleft : (n^2-n-p).Prime
  · obtain ⟨q,k,hq,hk,h3,he⟩ :=
      odd_power_of_exception hu (fun h => hbad ⟨hleft,h⟩) (not_square_between h₃ h₄)
    have high := Nat.eq_sqrt.mpr (show n*n ≤ q^k ∧ q^k < (n+1)*(n+1) by
      rw [he,← pow_two,← pow_two]; exact ⟨h₃.le,h₄⟩)
    exact ⟨q,k,hq,hk,h3,Or.inr ⟨high,he⟩⟩
  · obtain ⟨q,k,hq,hk,h3,he⟩ :=
      odd_power_of_exception hl hleft (not_square_between h₁ (by rwa [hh]))
    have low := Nat.eq_sqrt.mpr (show (n-1)*(n-1) ≤ q^k ∧ q^k < (n-1+1)*(n-1+1) by
      rw [he,hh,← pow_two,← pow_two]; exact ⟨h₁.le,h₂⟩)
    exact ⟨q,k,hq,hk,h3,Or.inl ⟨by omega,he⟩⟩

end SunExceptionalOrder

namespace SunPrimePowerWindow

private theorem predecessor_square (n : ℕ) (hn : 1 ≤ n) :
    (n-1)^2+2*n = n^2+1 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hn
  rw [show 1+m-1 = m by omega]
  ring

private theorem gap_between_successive_powers {n a k : ℕ} (hn : 6 ≤ n)
    (hk : 3 ≤ k) (hwin : (n-1)^2 ≤ a^k) : a^k+4*n < (a+1)^k := by
  have ha : 0 < a := by
    by_contra! h
    rw [show a = 0 by omega, zero_pow (by omega : k ≠ 0)] at hwin
    exact (not_le_of_gt (pow_pos (by omega : 0 < n-1) _)) hwin
  have hquad : (n-1)^4 ≤ (a^(k-1))^3 := by
    calc
      _ = ((n-1)^2)^2 := pow_mul (n-1) 2 2
      _ ≤ (a^k)^2 := Nat.pow_le_pow_left hwin 2
      _ = a^(k*2) := (pow_mul _ _ _).symm
      _ ≤ a^((k-1)*3) := Nat.pow_le_pow_right ha (by omega)
      _ = _ := pow_mul _ _ _
  have hlin : 64*n^3 < 27*(n-1)^4 := by
    have hN := Nat.pow_le_pow_left (show 5*n ≤ 6*(n-1) by omega) 3
    have ht := Nat.mul_le_mul_right ((n-1)^3) (show 5 ≤ n-1 by omega)
    nlinarith only [hN, ht, pow_pos (by omega : 0 < n-1) 3]
  have h3 : 4*n < 3*a^(k-1) := by
    by_contra! hcontra
    have hh := Nat.pow_le_pow_left hcontra 3
    nlinarith only [hh, hquad, hlin]
  have hb : a^k + k*a^(k-1) ≤ (a+1)^k := by
    simpa using
      (pow_add_mul_le_add_pow_of_sq_nonneg (a := a) (b := (1:ℕ))
        (by positivity) (by positivity) (by positivity) (by positivity) k)
  calc
    _ < a^k+3*a^(k-1) := Nat.add_lt_add_left h3 _
    _ ≤ a^k+k*a^(k-1) := Nat.add_le_add_left (Nat.mul_le_mul_right _ hk) _
    _ ≤ _ := hb

/-- For a fixed exponent at least three, at most one parameter below `n`
can give a power in either of the two shifted intervals. -/
theorem shift_power_injective {n p q k a b : ℕ}
    (hn : 6 ≤ n) (hp : p < n) (hq : q < n) (hk : 3 ≤ k)
    (hA : n^2 - n - p = a^k ∨ n^2 + n + p = a^k)
    (hB : n^2 - n - q = b^k ∨ n^2 + n + q = b^k) : p = q := by
  have hlo := predecessor_square n (by omega)
  have hhi : (n+1)^2 = n^2 + 2*n + 1 := by ring
  have hwidth : (n+1)^2 = (n-1)^2 + 4*n := by nlinarith only [hlo]
  have inWindow (r v : ℕ) (hr : r < n)
      (hv : n^2 - n - r = v ∨ n^2 + n + r = v) :
      (n-1)^2 ≤ v ∧ v < (n+1)^2 := by
    rcases hv with hv | hv <;> omega
  have hAw := inWindow p (a^k) hp hA
  have hBw := inWindow q (b^k) hq hB
  have noTwo (c d : ℕ) (hcd : c < d)
      (hc : (n-1)^2 ≤ c^k) (hd : d^k < (n+1)^2) : False := by
    have hstep : (c+1)^k ≤ d^k := Nat.pow_le_pow_left hcd _
    have hgap := gap_between_successive_powers hn hk hc
    omega
  have hab : a = b := by
    rcases lt_trichotomy a b with h | h | h
    · exact (noTwo a b h hAw.1 hBw.2).elim
    · exact h
    · exact (noTwo b a h hBw.1 hAw.2).elim
  subst b
  rcases hA with hl | hu <;> rcases hB with hl' | hu' <;> omega

end SunPrimePowerWindow

open scoped BigOperators

namespace SunQuarterSum

private theorem inv_sq_le_quarterStep (j : ℕ) :
    (((2 * j + 3 : ℕ) : ℝ) ^ 2)⁻¹ ≤ ((1 / ((j : ℝ) + 1) - 1 / ((j : ℝ) + 2)) / 4) := by
  push_cast
  calc
    _ ≤ 1 / ((2 * (j : ℝ) + 2) * (2 * (j : ℝ) + 4)) := by
      rw [← one_div]
      exact one_div_le_one_div_of_le (by positivity) (by nlinarith)
    _ = ((1 / ((j : ℝ) + 1) - 1 / ((j : ℝ) + 2)) / 4) := by
      field_simp (disch := positivity)
      ring

private theorem sum_quarterStep (n : ℕ) :
    (∑ j ∈ Finset.range n, ((1 / ((j : ℝ) + 1) - 1 / ((j : ℝ) + 2)) / 4)) = (1 - 1 / ((n : ℝ) + 1)) / 4 := by
  simp only [← Finset.sum_div]
  congr 1
  simpa [Nat.cast_add, add_assoc, one_add_one_eq_two] using
    (Finset.sum_range_sub' (fun j : ℕ => 1 / ((j : ℝ) + 1)) n)

/-- Weights bounded by inverse squares of distinct odd exponents at least three
sum to strictly less than one quarter over any finite witness set. -/
theorem sum_lt_quarter {α : Type*} (F : Finset α) (k : α → ℕ) (w : α → ℝ)
    (hinj : Set.InjOn k (↑F : Set α))
    (hodd : ∀ x ∈ F, Odd (k x))
    (hmin : ∀ x ∈ F, 3 ≤ k x)
    (hw : ∀ x ∈ F, w x ≤ ((k x : ℝ) ^ 2)⁻¹) :
    (∑ x ∈ F, w x) < 1 / 4 := by
  let quarterStep (j : ℕ) : ℝ := (1 / ((j : ℝ) + 1) - 1 / ((j : ℝ) + 2)) / 4
  let j (x : α) := (k x - 3) / 2
  have hk (x : α) (hx : x ∈ F) : k x = 2 * j x + 3 := by
    have hmod := Nat.odd_iff.mp (hodd x hx)
    have hge := hmin x hx
    dsimp [j]
    omega
  have hj : Set.InjOn j (↑F : Set α) := by
    intro x hx y hy hxy
    apply hinj hx hy
    rw [hk x hx, hk y hy, hxy]
  let n := F.sup j + 1
  have hsubset : F.image j ⊆ Finset.range n := by
    intro i hi
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hi
    exact Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.le_sup hx))
  calc
    (∑ x ∈ F, w x) ≤ ∑ x ∈ F, quarterStep (j x) := Finset.sum_le_sum fun x hx => by
      refine (hw x hx).trans ?_
      rw [hk x hx]
      exact inv_sq_le_quarterStep (j x)
    _ = ∑ i ∈ F.image j, quarterStep i := (Finset.sum_image hj).symm
    _ ≤ ∑ i ∈ Finset.range n, quarterStep i := by
      apply Finset.sum_le_sum_of_subset_of_nonneg hsubset
      intro i _ _
      exact (by positivity : 0 ≤ (((2 * i + 3 : ℕ) : ℝ) ^ 2)⁻¹).trans
        (inv_sq_le_quarterStep i)
    _ = (1 - 1 / ((n : ℝ) + 1)) / 4 := sum_quarterStep n
    _ < 1 / 4 := by
      have hpos : 0 < (1 : ℝ) / ((n : ℝ) + 1) := by positivity
      linarith

end SunQuarterSum

namespace SunCorrelation

open Finset

/-- No-contamination threshold for the squared, log-normalized von Mangoldt
correlation. The first premise expresses spacing of equal powers, the second
is the finite telescoping inequality over odd exponents. -/
theorem threshold_of_spacing (n : ℕ) (hn : 6 ≤ n)
    (spacing : ∀ {p r k a b : ℕ}, p < n → r < n → 3 ≤ k →
      (n^2-n-p=a^k ∨ n^2+n+p=a^k) → (n^2-n-r=b^k ∨ n^2+n+r=b^k) → p=r)
    (quarter : ∀ (F : Finset ℕ) (k : ℕ → ℕ) (w : ℕ → ℝ),
      Set.InjOn k (↑F) → (∀ x ∈ F, Odd (k x)) → (∀ x ∈ F, 3 ≤ k x) →
      (∀ x ∈ F, w x ≤ ((k x : ℝ)^2)⁻¹) → ∑ x ∈ F, w x < (1:ℝ)/4) :
    let W (m : ℕ) := (ArithmeticFunction.vonMangoldt m / Real.log (m:ℝ))^2
    (1:ℝ)/4 < ∑ p ∈ (range (n-1)).filter Nat.Prime, W (n^2-n-p)*W (n^2+n+p) ↔
      ∃ p : ℕ, p.Prime ∧ p < n ∧ (n^2-n-p).Prime ∧ (n^2+n+p).Prime := by
  classical
  let W (m : ℕ) := (ArithmeticFunction.vonMangoldt m / Real.log (m:ℝ))^2
  let F := (range (n-1)).filter Nat.Prime
  let w (p : ℕ) := W (n^2-n-p)*W (n^2+n+p)
  change (1:ℝ)/4 < ∑ p ∈ F, w p ↔ _
  have nonneg (m) : 0 ≤ W m := sq_nonneg _
  have pp (q k : ℕ) (hq : q.Prime) (hk : k ≠ 0) : W (q^k) = ((k:ℝ)^2)⁻¹ := by
    have hl : Real.log (q:ℝ) ≠ 0 := (Real.log_pos (by exact_mod_cast hq.one_lt)).ne'
    have hk' : (k:ℝ) ≠ 0 := by exact_mod_cast hk
    simp only [W, ArithmeticFunction.vonMangoldt_apply_pow hk,
      ArithmeticFunction.vonMangoldt_apply_prime hq, Nat.cast_pow, Real.log_pow]
    field_simp
  have primeval (p : ℕ) (hp : p.Prime) : W p = 1 := by
    simpa using pp p 1 hp one_ne_zero
  have zero (m : ℕ) (hm : ¬ IsPrimePow m) : W m = 0 := by
    simp [W, ArithmeticFunction.vonMangoldt_eq_zero_iff.mpr hm]
  have leone (m) : W m ≤ 1 := by
    by_cases hm : IsPrimePow m
    · obtain ⟨q,k,hq,hk,rfl⟩ := (isPrimePow_nat_iff _).mp hm
      rw [pp q k hq hk.ne']
      have h1 : (1:ℝ) ≤ k := by exact_mod_cast hk
      exact inv_le_one_of_one_le₀ (one_le_pow₀ h1)
    · simp [zero m hm]
  have wn (p) : 0 ≤ w p := mul_nonneg (nonneg _) (nonneg _)
  constructor
  · intro htotal
    by_contra hnone
    let D := F.filter fun p => 0 < w p
    have value : ∑ p ∈ D, w p = ∑ p ∈ F, w p := by
      apply sum_subset (filter_subset _ _)
      intro p hp hnot
      have hz : ¬ 0 < w p := fun h => hnot (mem_filter.mpr ⟨hp,h⟩)
      exact le_antisymm (le_of_not_gt hz) (wn p)
    have inF {p : ℕ} (h : p ∈ D) : p ∈ F := (mem_filter.mp h).1
    have inrange {p : ℕ} (h : p ∈ D) : p+1 < n := by
      have hh := mem_range.mp (mem_filter.mp (inF h)).1
      omega
    have cert (p : ℕ) (h : p ∈ D) :
        ∃ k : ℕ, Odd k ∧ 3 ≤ k ∧ ∃ q : ℕ, q.Prime ∧
          (n^2-n-p = q^k ∨ n^2+n+p = q^k) := by
      have hprime := (mem_filter.mp (inF h)).2
      have hp := inrange h
      have hpos := (mem_filter.mp h).2
      have hl : IsPrimePow (n^2-n-p) := by
        by_contra hh
        simp [w,zero _ hh] at hpos
      have hr : IsPrimePow (n^2+n+p) := by
        by_contra hh
        simp [w,zero _ hh] at hpos
      have bad : ¬ ((n^2-n-p).Prime ∧ (n^2+n+p).Prime) :=
        fun hgood => hnone ⟨p,hprime,by omega,hgood⟩
      obtain ⟨q,k,hq,hodd,hk,H⟩ := SunExceptionalOrder.locate_bad_witness (by omega) hp hl hr bad
      exact ⟨k,hodd,hk,q,hq,H.imp (fun h => h.2.symm) (fun h => h.2.symm)⟩
    let k (p : ℕ) := if h : p ∈ D then (cert p h).choose else 0
    have spec (p : ℕ) (h : p ∈ D) : Odd (k p) ∧ 3 ≤ k p ∧ ∃ q : ℕ, q.Prime ∧
        (n^2-n-p=q^(k p) ∨ n^2+n+p=q^(k p)) := by
      simpa only [k,dif_pos h] using (cert p h).choose_spec
    have hinj : Set.InjOn k (↑D) := by
      intro p hp r hr heq
      obtain ⟨_,hk,a,_,ha⟩ := spec p hp
      obtain ⟨_,_,b,_,hb⟩ := spec r hr
      rw [←heq] at hb
      exact spacing (by have := inrange hp; omega) (by have := inrange hr; omega) hk ha hb
    have bound (p : ℕ) (h : p ∈ D) : w p ≤ ((k p:ℝ)^2)⁻¹ := by
      obtain ⟨_,hk,q,hq,hl|hr⟩ := spec p h
      · dsimp only [w]
        rw [← pp q (k p) hq (by omega), ← hl]
        simpa using mul_le_mul_of_nonneg_left (leone (n^2+n+p)) (nonneg (n^2-n-p))
      · dsimp only [w]
        rw [← pp q (k p) hq (by omega), ← hr]
        simpa using mul_le_mul_of_nonneg_right (leone (n^2-n-p)) (nonneg (n^2+n+p))
    have hlow := quarter D k w hinj (fun p h => (spec p h).1) (fun p h => (spec p h).2.1) bound
    rw [value] at hlow
    exact (not_lt_of_ge hlow.le) htotal
  · rintro ⟨p,hp,hpn,hl,hr⟩
    have hstrict := SunExceptionalOrder.genuine_avoids_endpoint hpn hl
    have hf : p ∈ F := mem_filter.mpr ⟨mem_range.mpr (by omega),hp⟩
    have one : w p = 1 := by simp [w,primeval _ hl,primeval _ hr]
    have hb := single_le_sum (f := w) (fun i _ => wn i) hf
    rw [one] at hb
    linarith

end SunCorrelation

namespace SunCorrelation

open Finset

theorem positive_or_exception {n : ℕ} (hn : 2 ≤ n) :
    let W (m : ℕ) := (ArithmeticFunction.vonMangoldt m / Real.log (m:ℝ))^2
    0 < ∑ p ∈ (range (n-1)).filter Nat.Prime, W (n^2-n-p)*W (n^2+n+p) →
      (∃ p : ℕ, p.Prime ∧ p<n ∧ (n^2-n-p).Prime ∧ (n^2+n+p).Prime) ∨
      (∃ q k : ℕ, q.Prime ∧ Odd k ∧ 3 ≤ k ∧ (n-1)^2 < q^k ∧ q^k < (n+1)^2) := by
  classical
  let W (m : ℕ) := (ArithmeticFunction.vonMangoldt m / Real.log (m:ℝ))^2
  let F := (range (n-1)).filter Nat.Prime
  change (0 < ∑ p ∈ F, W (n^2-n-p)*W (n^2+n+p)) → _
  intro hsum
  have he : ∃ p ∈ F, 0 < W (n^2-n-p)*W (n^2+n+p) := by
    by_contra! h
    exact (not_le_of_gt hsum) (sum_nonpos h)
  obtain ⟨p,hp,hpos⟩ := he
  obtain ⟨hr,hprime⟩ := mem_filter.mp hp
  have hpn : p+1 < n := by have := mem_range.mp hr; omega
  by_cases hg : (n^2-n-p).Prime ∧ (n^2+n+p).Prime
  · exact Or.inl ⟨p,hprime,by omega,hg⟩
  right
  have hz (m : ℕ) (hm : ¬ IsPrimePow m) : W m=0 := by
    simp [W,ArithmeticFunction.vonMangoldt_eq_zero_iff.mpr hm]
  have hl : IsPrimePow (n^2-n-p) := by by_contra h; simp [hz _ h] at hpos
  have hu : IsPrimePow (n^2+n+p) := by by_contra h; simp [hz _ h] at hpos
  obtain ⟨q,k,hq,ho,hk,h|h⟩ := SunExceptionalOrder.locate_bad_witness hn hpn hl hu hg
  · obtain ⟨h₁,h₂,h₃,h₄⟩ := SunExceptionalOrder.shift_windows hn hpn
    exact ⟨q,k,hq,ho,hk,h.2 ▸ h₁,h.2 ▸ (h₂.trans (h₃.trans h₄))⟩
  · obtain ⟨h₁,h₂,h₃,h₄⟩ := SunExceptionalOrder.shift_windows hn hpn
    exact ⟨q,k,hq,ho,hk,h.2 ▸ (h₁.trans (h₂.trans h₃)),h.2 ▸ h₄⟩

end SunCorrelation

/-- Orders whose adjacent squares enclose a power of exponent at least three
satisfy an explicit finite counting bound and have natural density zero. -/
theorem SunDensityFragment.card_bound_and_density_zero :
    let nearHigherPower (n : ℕ) : Prop :=
      ∃ q k : ℕ, 2 ≤ q ∧ 3 ≤ k ∧ (n - 1) ^ 2 < q ^ k ∧ q ^ k < (n + 1) ^ 2
    let exceptionalOrders (N : ℕ) : Finset ℕ := by
      classical
      exact (Finset.range (N + 1)).filter nearHigherPower
    (∀ {N R : ℕ}, N ≤ R ^ 3 →
      (exceptionalOrders N).card ≤ 2 * (R ^ 2 + 1) * (Nat.log 2 (R ^ 6) + 1)) ∧
    Filter.Tendsto (fun N : ℕ => ((exceptionalOrders N).card : ℝ) / N)
      Filter.atTop (nhds 0) := by
  intro nearHigherPower exceptionalOrders
  have eq_sqrt_or_succ {n x : ℕ}
      (hl : (n - 1) ^ 2 < x) (hu : x < (n + 1) ^ 2) :
      n = Nat.sqrt x ∨ n = Nat.sqrt x + 1 := by
    have h₁ := Nat.le_sqrt'.2 hl.le
    have h₂ := Nat.sqrt_lt'.2 hu
    omega
  -- Insert the upper endpoint separately. The remaining indices are the
  -- positive base, the exponent, and the offset from the square root.
  let powerOrderCover (R : ℕ) : Finset ℕ :=
    insert (R ^ 3) <|
      (((Finset.range (R ^ 2) ×ˢ Finset.range (Nat.log 2 (R ^ 6) + 1)) ×ˢ
          Finset.range 2)).image fun ((q, k), offset) => Nat.sqrt ((q + 1) ^ k) + offset
  have mem_powerOrderCover {R n : ℕ} (hn : n ≤ R ^ 3) (h : nearHigherPower n) :
      n ∈ powerOrderCover R := by
    rcases hn.eq_or_lt with rfl | hn
    · exact Finset.mem_insert_self _ _
    obtain ⟨q, k, hq, hk, hl, hu⟩ := h
    have hp : q ^ k < R ^ 6 := calc
      q ^ k < (n + 1) ^ 2 := hu
      _ ≤ (R ^ 3) ^ 2 := Nat.pow_le_pow_left (by omega) _
      _ = R ^ 6 := by rw [← pow_mul]
    have hqpow : q ^ 3 ≤ q ^ k := pow_right_mono₀ (by omega) hk
    have hqR : q ≤ R ^ 2 := by
      by_contra! h
      have h₁ : (R ^ 2) ^ 3 ≤ q ^ 3 := Nat.pow_le_pow_left h.le _
      have h₂ : R ^ 6 ≤ q ^ 3 := by simpa only [← pow_mul] using h₁
      exact (not_lt_of_ge (h₂.trans hqpow)) hp
    have hkR : k ≤ Nat.log 2 (R ^ 6) :=
      Nat.le_log_of_pow_le (by decide) ((Nat.pow_le_pow_left hq k).trans hp.le)
    have hq' : q - 1 + 1 = q := by omega
    obtain ⟨offset, hoffset, heq⟩ : ∃ d < 2, Nat.sqrt (q ^ k) + d = n := by
      rcases eq_sqrt_or_succ hl hu with h | h
      · exact ⟨0, by decide, by simpa using h.symm⟩
      · exact ⟨1, by decide, h.symm⟩
    apply Finset.mem_insert_of_mem
    refine Finset.mem_image.mpr ⟨((q - 1, k), offset), ?_, ?_⟩
    · exact Finset.mk_mem_product
        (Finset.mk_mem_product (Finset.mem_range.mpr (by omega))
          (Finset.mem_range.mpr (by omega))) (Finset.mem_range.mpr hoffset)
    · simpa only [hq'] using heq
  have card_powerOrderCover (R : ℕ) :
      (powerOrderCover R).card ≤ 2 * (R ^ 2 + 1) * (Nat.log 2 (R ^ 6) + 1) := by
    unfold powerOrderCover
    refine (Finset.card_insert_le _ _).trans ?_
    refine (Nat.add_le_add_right Finset.card_image_le _).trans ?_
    simp only [Finset.card_product, Finset.card_range]
    calc
      _ ≤ R ^ 2 * (Nat.log 2 (R ^ 6) + 1) * 2 + 2 * (Nat.log 2 (R ^ 6) + 1) := by omega
      _ = _ := by ring
  have mem_exceptionalOrders {N n : ℕ} :
      n ∈ exceptionalOrders N ↔ n ≤ N ∧ nearHigherPower n := by
    simp [exceptionalOrders]
  have card_exceptionalOrders_le {N R : ℕ} (hNR : N ≤ R ^ 3) :
      (exceptionalOrders N).card ≤ 2 * (R ^ 2 + 1) * (Nat.log 2 (R ^ 6) + 1) := by
    refine (Finset.card_le_card (s := exceptionalOrders N) (t := powerOrderCover R) ?_).trans
      (card_powerOrderCover R)
    intro n hn
    obtain ⟨hnN, hex⟩ := mem_exceptionalOrders.mp hn
    exact mem_powerOrderCover (hnN.trans hNR) hex
  refine ⟨card_exceptionalOrders_le, ?_⟩
  have card_exceptionalOrders_dyadic_le {N m : ℕ} (hN : N ≤ ((2 : ℕ) ^ m) ^ 3) :
      (exceptionalOrders N).card ≤ 2 * (((2 : ℕ) ^ m) ^ 2 + 1) * (6 * m + 1) := by
    have hlog : Nat.log 2 (((2 : ℕ) ^ m) ^ 6) = 6 * m := by
      rw [pow_right_comm, ← pow_mul, Nat.log_pow (by decide : 1 < (2 : ℕ))]
    simpa only [hlog] using card_exceptionalOrders_le hN
  have exceptionalRatio_le {N : ℕ} (hN : 0 < N) :
      ((exceptionalOrders N).card : ℝ) / N ≤
        10 * (6 * (Nat.log 8 N : ℝ) + 7) / (2 : ℝ) ^ Nat.log 8 N := by
    let m := Nat.log 8 N
    change _ ≤ 10 * (6 * (m : ℝ) + 7) / (2 : ℝ) ^ m
    have hcubes (j : ℕ) : ((2 : ℕ) ^ j) ^ 3 = 8 ^ j := pow_right_comm 2 j 3
    have hlo : ((2 : ℕ) ^ m) ^ 3 ≤ N := by
      rw [hcubes]
      exact Nat.pow_log_le_self 8 hN.ne'
    have hhi : N ≤ ((2 : ℕ) ^ (m + 1)) ^ 3 := by
      rw [hcubes]
      exact (Nat.lt_pow_succ_log_self (by decide) N).le
    have hsq : 1 ≤ ((2 : ℕ) ^ m) ^ 2 := one_le_pow₀ (one_le_pow₀ (by decide))
    have hnext : ((2 : ℕ) ^ (m + 1)) ^ 2 + 1 ≤ 5 * ((2 : ℕ) ^ m) ^ 2 := by
      calc
        _ = 4 * ((2 : ℕ) ^ m) ^ 2 + 1 := by
          rw [pow_succ (2 : ℕ) m, mul_pow]
          ring
        _ ≤ _ := by omega
    have hcount : (exceptionalOrders N).card ≤
        ((2 : ℕ) ^ m) ^ 2 * (10 * (6 * m + 7)) := calc
      _ ≤ 2 * (((2 : ℕ) ^ (m + 1)) ^ 2 + 1) * (6 * (m + 1) + 1) :=
        card_exceptionalOrders_dyadic_le hhi
      _ ≤ 2 * (5 * ((2 : ℕ) ^ m) ^ 2) * (6 * (m + 1) + 1) :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hnext)
      _ = _ := by ring
    have hcast : ((2 : ℝ) ^ m) ^ 3 ≤ (N : ℝ) := by exact_mod_cast hlo
    have hcount' : ((exceptionalOrders N).card : ℝ) ≤
        ((2 : ℝ) ^ m) ^ 2 * (10 * (6 * (m : ℝ) + 7)) := by exact_mod_cast hcount
    calc
      _ ≤ ((exceptionalOrders N).card : ℝ) / ((2 : ℝ) ^ m) ^ 3 :=
        div_le_div_of_nonneg_left (by positivity) (by positivity) hcast
      _ ≤ ((2 : ℝ) ^ m) ^ 2 * (10 * (6 * (m : ℝ) + 7)) / ((2 : ℝ) ^ m) ^ 3 :=
        div_le_div_of_nonneg_right hcount' (by positivity)
      _ = _ := by field_simp
  have hlog : Filter.Tendsto (Nat.log 8) Filter.atTop Filter.atTop := by
    refine Filter.tendsto_atTop.2 fun m => ?_
    filter_upwards [Filter.eventually_ge_atTop ((8 : ℕ) ^ m)] with N hN
    exact Nat.le_log_of_pow_le (by decide) hN
  have hlinear := tendsto_pow_const_div_const_pow_of_one_lt 1 (by norm_num : (1 : ℝ) < 2)
  have hconstant := tendsto_pow_const_div_const_pow_of_one_lt 0 (by norm_num : (1 : ℝ) < 2)
  have hmajor : Filter.Tendsto
      (fun m : ℕ => 10 * (6 * (m : ℝ) + 7) / (2 : ℝ) ^ m) Filter.atTop (nhds 0) := by
    convert (hlinear.const_mul (60 : ℝ)).add (hconstant.const_mul (70 : ℝ)) using 1
    · ext m
      simp only [pow_one, pow_zero]
      ring
    · simp
  refine squeeze_zero' (Filter.Eventually.of_forall fun _ => by positivity) ?_ (hmajor.comp hlog)
  filter_upwards [Filter.eventually_ge_atTop (1 : ℕ)] with N hN
  exact exceptionalRatio_le hN

open Finset

/-- The squared normalized von Mangoldt correlation exceeds one quarter
exactly when the row has a genuine prime triple. -/
theorem quarter_iff_prime_triple (n : ℕ) (hn : 6 ≤ n) :
    let W (m : ℕ) := (ArithmeticFunction.vonMangoldt m / Real.log (m : ℝ)) ^ 2
    (1 : ℝ) / 4 < ∑ p ∈ (range (n - 1)).filter Nat.Prime,
      W (n ^ 2 - n - p) * W (n ^ 2 + n + p) ↔
      ∃ p : ℕ, p.Prime ∧ p < n ∧ (n ^ 2 - n - p).Prime ∧ (n ^ 2 + n + p).Prime :=
  SunCorrelation.threshold_of_spacing n hn
    (fun hp hr hk hL hR => SunPrimePowerWindow.shift_power_injective hn hp hr hk hL hR)
    SunQuarterSum.sum_lt_quarter

/-- Existence of a prime offset with both shifts supported on prime powers. -/
def H1 : Prop :=
  ∀ n : ℕ, 1934 < n →
    let W (m : ℕ) := (ArithmeticFunction.vonMangoldt m / Real.log (m : ℝ)) ^ 2
    0 < ∑ p ∈ (range (n - 1)).filter Nat.Prime, W (n ^ 2 - n - p) * W (n ^ 2 + n + p)

/-- Strengthen positivity to the exact threshold on the exceptional orders. -/
def H2 : Prop :=
  ∀ n : ℕ, 1934 < n →
    (∃ q k : ℕ, q.Prime ∧ Odd k ∧ 3 ≤ k ∧ (n - 1) ^ 2 < q ^ k ∧ q ^ k < (n + 1) ^ 2) →
    let W (m : ℕ) := (ArithmeticFunction.vonMangoldt m / Real.log (m : ℝ)) ^ 2
    let S := ∑ p ∈ (range (n - 1)).filter Nat.Prime, W (n ^ 2 - n - p) * W (n ^ 2 + n + p)
    0 < S → (1 : ℝ) / 4 < S

theorem main : H1 → H2 → OMA.R_OeisA219023_conjecture_3_R1.H2 := by
  intro h₁ h₂ n _ hn
  have hp := h₁ n hn
  rcases SunCorrelation.positive_or_exception (n := n) (by omega) hp with hg | he
  · exact hg
  · exact (quarter_iff_prime_triple n (by omega)).mp (h₂ n hn he hp)

/-- Both residual assumptions follow from the prime-triple assertion. -/
theorem converse (h : OMA.R_OeisA219023_conjecture_3_R1.H2) : H1 ∧ H2 := by
  have threshold (n : ℕ) (hn : 1934 < n) :=
    (quarter_iff_prime_triple n (by omega)).mpr (h n (by omega) hn)
  constructor
  · intro n hn
    exact lt_trans (by norm_num : (0 : ℝ) < 1 / 4) (threshold n hn)
  · intro n hn _
    dsimp only
    exact fun _ => threshold n hn

end OMA.R_OeisA219023_conjecture_3_R1_H2_R1
