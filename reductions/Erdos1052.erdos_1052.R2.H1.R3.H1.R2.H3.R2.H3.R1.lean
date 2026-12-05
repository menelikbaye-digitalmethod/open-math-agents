import OMAReductions.R_Erdos1052_erdos_1052_R2_H1_R3_H1_R2_H3_R2
import Mathlib

/-!
# Matching odd receivers for even-exponent repeated prime powers

For t distinct odd primes p carrying positive even exponents, draw edges to
the odd primes dividing p^e+1. They are all 1 modulo 4. If m is a bound for
the size of a matching, the file proves the unconditional inequality
t ≤ m + 4^m. A maximal matching supplies at most m receiver primes; for
each unmatched p put x=p^(e/2). Its odd prime support in x²+1 is then
contained in that same set, and distinct prime bases give distinct x.

The counting bound for odd x is self-contained. A squarefree kernel of x²+1
necessarily contains 2 to exponent one and the remaining Pell denominator is
odd. The two independent choices of supports of odd primes yield 4^m.
For the underlying smooth-value question see PR 65160 (including the related
full-order matching strategy). PR 76909 previously reduced the cyclotomic
problem to squarefree indices and index four. The use here is a quantitative
matching bound for actual repeated prime sources, with all odd receivers 1 mod 4.
The negative-Pell/Lucas method for x²+1 appears in F. Luca, Acta Acad. Paed.
Agriensis 31 (2004), 19–24; compare C. Sanna, Fibonacci Quarterly 54 (2016),
Corollary 1.6 for the classical odd-prime valuation formula.
-/

/- Integer-order negative Pell parametrization. All powers and inverses used
below are of units of ℤ[√d], including when this order differs from the
full ring of integers of ℚ(√d). -/

namespace SmoothNegativePell

open Zsqrtd

private lemma emb_eq (d : ℕ) (z : ℤ√(d : ℤ)) :
    (Zsqrtd.toReal (show (0 : ℤ) ≤ d by positivity)) z = (z.re : ℝ) + z.im * Real.sqrt (d : ℝ) := by
  change _ + _ * Real.sqrt ((d : ℤ) : ℝ) = _
  norm_cast

private theorem emb_inj {d : ℕ} (hd : 2 ≤ d) (hsq : Squarefree d) :
    Function.Injective ((Zsqrtd.toReal (show (0 : ℤ) ≤ d by positivity))) := by
  apply Zsqrtd.toReal_injective
  intro n h
  have hn : d = n.natAbs * n.natAbs := by
    simpa [Int.natAbs_mul] using congrArg Int.natAbs h
  have hu := hsq n.natAbs (show n.natAbs * n.natAbs ∣ d by rw [hn])
  have h1 := Nat.isUnit_iff.mp hu
  rw [h1] at hn
  omega

/-- An integer-order unit whose positive real embedding exceeds one has
strictly positive integer coordinates. -/
private theorem coords_pos {d : ℕ} (hd : 2 ≤ d) {z : ℤ√(d : ℤ)}
    (hunit : IsUnit z) (hz : 1 < (Zsqrtd.toReal (show (0 : ℤ) ≤ d by positivity)) z) : 0 < z.re ∧ 0 < z.im := by
  let v : ℝ := (z.re : ℝ) + z.im * Real.sqrt (d : ℝ)
  let w : ℝ := (z.re : ℝ) - z.im * Real.sqrt (d : ℝ)
  have hv : 1 < v := by simpa [v, emb_eq] using hz
  have hs : (Real.sqrt (d : ℝ))^2 = d := Real.sq_sqrt (by positivity)
  have hmul : v*w = (z.norm : ℝ) := by
    simp only [v,w,Zsqrtd.norm,Int.cast_sub,Int.cast_mul,Int.cast_natCast]
    nlinarith only [congrArg (fun a : ℝ => (z.im : ℝ)^2 * a) hs]
  have hnorm := (Zsqrtd.isUnit_iff_norm_isUnit z).1 hunit
  have habs := Int.isUnit_iff.mp hnorm
  have hn : (-1:ℝ) ≤ z.norm ∧ (z.norm:ℝ) ≤ 1 := by
    rcases habs with h | h <;> simp [h]
  have hupper : w < 1 := by
    by_contra! h
    have hh := mul_le_mul_of_nonneg_left h (le_of_lt (show 0<v by linarith))
    linarith
  have hlower : -1 < w := by
    by_contra! h
    have hh := mul_le_mul_of_nonneg_left h (le_of_lt (show 0<v by linarith))
    linarith
  have hx : (0:ℝ) < z.re := by dsimp [v,w] at *; linarith
  have hy : (0:ℝ) < z.im * Real.sqrt (d : ℝ) := by dsimp [v,w] at *; linarith
  exact ⟨by exact_mod_cast hx, by exact_mod_cast (pos_of_mul_pos_left hy (Real.sqrt_nonneg _))⟩

/-- Find the least embedded unit above 1 by intersecting the positive
integer lattice with a bounded rectangle. -/
private theorem least_unit {d : ℕ} (hd : 2 ≤ d) (b : ℤ√(d : ℤ))
    (hbu : IsUnit b) (hb : 1 < (Zsqrtd.toReal (show (0 : ℤ) ≤ d by positivity)) b) :
    ∃ z : ℤ√(d : ℤ), IsUnit z ∧ 1 < (Zsqrtd.toReal (show (0 : ℤ) ≤ d by positivity)) z ∧
      ∀ w : ℤ√(d : ℤ), IsUnit w → 1 < (Zsqrtd.toReal (show (0 : ℤ) ≤ d by positivity)) w → (Zsqrtd.toReal (show (0 : ℤ) ≤ d by positivity)) z ≤ (Zsqrtd.toReal (show (0 : ℤ) ≤ d by positivity)) w := by
  classical
  let B := ⌈(Zsqrtd.toReal (show (0 : ℤ) ≤ d by positivity)) b⌉₊
  let box := (Finset.Icc 1 B) ×ˢ (Finset.Icc 1 B)
  let lattice (v : ℕ × ℕ) : ℤ√(d : ℤ) := ⟨v.1, v.2⟩
  let good := (box.image lattice).filter (fun z => IsUnit z ∧ 1 < (Zsqrtd.toReal (show (0 : ℤ) ≤ d by positivity)) z)
  have mem (w : ℤ√(d : ℤ)) (hu : IsUnit w) (hw : 1 < (Zsqrtd.toReal (show (0 : ℤ) ≤ d by positivity)) w)
      (hle : (Zsqrtd.toReal (show (0 : ℤ) ≤ d by positivity)) w ≤ (Zsqrtd.toReal (show (0 : ℤ) ≤ d by positivity)) b) : w ∈ good := by
    obtain ⟨hx,hy⟩ := coords_pos hd hu hw
    have hroot : (1 : ℝ) ≤ Real.sqrt (d : ℝ) := by
      rw [Real.le_sqrt (by norm_num) (by positivity)]
      norm_cast
      omega
    have hs := Nat.le_ceil ((Zsqrtd.toReal (show (0 : ℤ) ≤ d by positivity)) b)
    have hxr : (w.re : ℝ) ≤ B := by
      rw [emb_eq] at hle
      dsimp [B]
      nlinarith [mul_nonneg (show (0:ℝ) ≤ w.im by exact_mod_cast hy.le) (Real.sqrt_nonneg (d : ℝ))]
    have hyr : (w.im : ℝ) ≤ B := by
      rw [emb_eq] at hle
      dsimp [B]
      nlinarith [mul_le_mul_of_nonneg_left hroot (show (0:ℝ) ≤ w.im by exact_mod_cast hy.le),
        (show (0:ℝ) ≤ w.re by exact_mod_cast hx.le)]
    have hxB : w.re ≤ (B : ℤ) := by exact_mod_cast hxr
    have hyB : w.im ≤ (B : ℤ) := by exact_mod_cast hyr
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_image.mpr ⟨(w.re.toNat,w.im.toNat), ?_, ?_⟩, hu, hw⟩
    · apply Finset.mem_product.mpr
      constructor <;> apply Finset.mem_Icc.mpr <;> omega
    · ext <;> simp [lattice,Int.toNat_of_nonneg hx.le,Int.toNat_of_nonneg hy.le]
  have hbmem := mem b hbu hb le_rfl
  obtain ⟨z, hz, min⟩ := Finset.exists_min_image good (fun w => (Zsqrtd.toReal (show (0 : ℤ) ≤ d by positivity)) w) ⟨b,hbmem⟩
  obtain ⟨_, hu, hpos⟩ := Finset.mem_filter.mp hz
  refine ⟨z,hu,hpos,?_⟩
  intro w hwu hw
  by_cases h : (Zsqrtd.toReal (show (0 : ℤ) ≤ d by positivity)) w ≤ (Zsqrtd.toReal (show (0 : ℤ) ≤ d by positivity)) b
  · exact min _ (mem w hwu hw h)
  · exact (min _ hbmem).trans (le_of_not_ge h)

private theorem generated {d : ℕ} (hd : 2 ≤ d) (hsq : Squarefree d)
    {z : ℤ√(d : ℤ)} (hu : IsUnit z) (hz : 1 < (Zsqrtd.toReal (show (0 : ℤ) ≤ d by positivity)) z)
    (min : ∀ w : ℤ√(d : ℤ), IsUnit w → 1 < (Zsqrtd.toReal (show (0 : ℤ) ≤ d by positivity)) w → (Zsqrtd.toReal (show (0 : ℤ) ≤ d by positivity)) z ≤ (Zsqrtd.toReal (show (0 : ℤ) ≤ d by positivity)) w)
    {w : ℤ√(d : ℤ)} (hwu : IsUnit w) (hw : 1 ≤ (Zsqrtd.toReal (show (0 : ℤ) ≤ d by positivity)) w) :
    ∃ n : ℕ, w = z ^ n := by
  obtain ⟨n, hlow, hhigh⟩ := exists_nat_pow_near hw hz
  let e := hu.unit
  have he : (e : ℤ√(d : ℤ)) = z := hu.unit_spec
  let rem : ℤ√(d : ℤ) := w * (↑(e⁻¹ ^ n) : ℤ√(d : ℤ))
  have hrunit : IsUnit rem := hwu.mul (Units.isUnit _)
  have hrel : rem * z^n = w := by
    rw [← he]
    change (w * (↑(e⁻¹^n) : ℤ√(d : ℤ))) * (↑e)^n = w
    have cancel : (↑(e⁻¹ ^ n) : ℤ√(d : ℤ)) * (↑e)^n = 1 := by
      calc
        _ = (↑(e⁻¹ ^ n * e ^ n) : ℤ√(d : ℤ)) := by
          simp only [Units.val_mul, Units.val_pow_eq_pow_val]
        _ = 1 := by simp
    rw [mul_assoc, cancel, mul_one]
  have hr := congrArg ((Zsqrtd.toReal (show (0 : ℤ) ≤ d by positivity))) hrel
  simp only [map_mul,map_pow] at hr
  have pos : 0 < ((Zsqrtd.toReal (show (0 : ℤ) ≤ d by positivity)) z)^n := pow_pos (by linarith) _
  have hrlo : 1 ≤ (Zsqrtd.toReal (show (0 : ℤ) ≤ d by positivity)) rem := by
    apply (le_of_mul_le_mul_right ?_ pos)
    rw [one_mul,hr]
    exact hlow
  have hrhi : (Zsqrtd.toReal (show (0 : ℤ) ≤ d by positivity)) rem < (Zsqrtd.toReal (show (0 : ℤ) ≤ d by positivity)) z := by
    apply (lt_of_mul_lt_mul_right ?_ pos.le)
    rw [hr]
    simpa only [pow_succ'] using hhigh
  have h1 : (Zsqrtd.toReal (show (0 : ℤ) ≤ d by positivity)) rem = 1 := by
    apply le_antisymm _ hrlo
    by_contra! h
    exact (not_le_of_gt hrhi) (min _ hrunit h)
  refine ⟨n,emb_inj hd hsq ?_⟩
  rw [map_pow]
  simpa only [h1,one_mul] using hr.symm

private theorem exists_lucas (P : ℕ) :
    ∃ u : ℕ → ℕ, u 0 = 0 ∧ u 1 = 1 ∧ ∀ k, u (k+2) = P*u (k+1) + u k := by
  let v : ℕ → ℕ × ℕ := Nat.rec (0,1) fun _ z => (z.2, P*z.2+z.1)
  exact ⟨fun k => (v k).1, rfl, rfl, fun _ => rfl⟩

private lemma norm_pow {d : ℕ} (z : ℤ√(d : ℤ)) (n : ℕ) :
    (z^n).norm = z.norm^n := (Zsqrtd.normMonoidHom : ℤ√(d : ℤ) →* ℤ).map_pow z n

private lemma negative_solution {d x y : ℕ} (hd : 2 ≤ d) (hx : 0 < x) (hy : 0 < y)
    (hxy : x^2 + 1 = d*y^2) :
    let w : ℤ√(d : ℤ) := ⟨x,y⟩
    w.norm = -1 ∧ IsUnit w ∧ 1 < (Zsqrtd.toReal (show (0 : ℤ) ≤ d by positivity)) w := by
  intro w
  have hxy' : (x:ℤ)^2+1=(d:ℤ)*(y:ℤ)^2 := by exact_mod_cast hxy
  have hn : w.norm = -1 := by
    change (x:ℤ) * x - (d:ℤ)*y*y = -1
    nlinarith only [hxy']
  refine ⟨hn,(Zsqrtd.isUnit_iff_norm_isUnit w).2 (by simp [hn]),?_⟩
  rw [emb_eq]
  change 1 < ((x : ℤ) : ℝ) + ((y : ℤ) : ℝ) * Real.sqrt (d : ℝ)
  push_cast
  have hroot : 0 < Real.sqrt (d:ℝ) := Real.sqrt_pos.mpr (by positivity)
  have : (0:ℝ) < y * Real.sqrt (d:ℝ) := by positivity
  have : (1:ℝ) ≤ x := by exact_mod_cast hx
  linarith

private lemma imag_power {d : ℕ} {z : ℤ√(d : ℤ)} (hzn : z.norm = -1)
    (hzp : 0 < z.re) {u : ℕ → ℕ} (h0 : u 0 = 0) (h1 : u 1 = 1)
    (hrec : ∀ k, u (k+2) = (2*z.re.toNat)*u (k+1) + u k) (m : ℕ) :
    (z^m).im = z.im * (u m : ℤ) := by
  have quad : z^2 = ((2*z.re : ℤ) : ℤ√(d : ℤ)) * z + 1 := by
    rw [Zsqrtd.norm_def] at hzn
    ext <;> simp [pow_two] <;> nlinarith
  induction m using Nat.twoStepInduction with
  | zero => simp [h0]
  | one => simp [h1]
  | more m hm hm1 =>
    have hnext : z^(m+2) = ((2*z.re : ℤ) : ℤ√(d : ℤ)) * z^(m+1) + z^m := by
      calc
        z^(m+2) = z^m * z^2 := by rw [pow_add]
        _ = _ := by rw [quad, pow_succ]; ring
    have im := congrArg Zsqrtd.im hnext
    simp at im
    rw [im, hm1, hm]
    rw [hrec]
    simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Int.toNat_of_nonneg hzp.le]
    ring

/-- Every positive solution of x²+1=d y² in integers arises at an odd
index of the Lucas sequence of the least positive unit of ℤ[√d].
When there is no solution, the implication is vacuous. -/
theorem parameterize (d : ℕ) (hd : 2 ≤ d) (hsq : Squarefree d) :
    ∃ P : ℕ, 2 ≤ P ∧ Even P ∧ ∃ u f : ℕ → ℕ, u 0 = 0 ∧ u 1 = 1 ∧
      (∀ k : ℕ, u (k+2) = P * u (k+1) + u k) ∧
      ∀ x y : ℕ, 0 < x → 0 < y → x^2+1 = d*y^2 →
        ∃ m : ℕ, Odd m ∧ x = f m ∧ u m ∣ y := by
  classical
  by_cases feasible : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x^2+1=d*y^2
  · obtain ⟨x₀,y₀,hx₀,hy₀,hxy₀⟩ := feasible
    let b : ℤ√(d : ℤ) := ⟨x₀,y₀⟩
    obtain ⟨hbn,hbu,hbv⟩ := negative_solution hd hx₀ hy₀ hxy₀
    obtain ⟨z,hzu,hzv,min⟩ := least_unit hd b hbu hbv
    obtain ⟨m₀,hm₀⟩ := generated hd hsq hzu hzv min hbu hbv.le
    have hzn : z.norm = -1 := by
      have hsign := Int.isUnit_iff.mp ((Zsqrtd.isUnit_iff_norm_isUnit z).mp hzu)
      rcases hsign with hp | hn
      · have h := congrArg Zsqrtd.norm hm₀
        rw [norm_pow, hp, one_pow] at h
        omega
      · exact hn
    obtain ⟨hzx,hzy⟩ := coords_pos hd hzu hzv
    obtain ⟨u,h0,h1,hrec⟩ := exists_lucas (2*z.re.toNat)
    refine ⟨2*z.re.toNat, by omega, even_two.mul_right _, u,
      fun m => (z^m).re.toNat, h0,h1,hrec,?_⟩
    intro x y hx hy hxy
    let w : ℤ√(d : ℤ) := ⟨x,y⟩
    obtain ⟨hwn,hwu,hwv⟩ := negative_solution hd hx hy hxy
    obtain ⟨m,hm⟩ := generated hd hsq hzu hzv min hwu hwv.le
    have ho : Odd m := by
      rcases Nat.even_or_odd m with h | h
      · have hn := congrArg Zsqrtd.norm hm
        rw [norm_pow, hzn, h.neg_one_pow] at hn
        omega
      · exact h
    have re := congrArg (fun t : ℤ√(d : ℤ) => t.re.toNat) hm
    have im := congrArg Zsqrtd.im hm
    change (y : ℤ) = (z^m).im at im
    rw [imag_power hzn hzx h0 h1 hrec] at im
    refine ⟨m,ho,by simpa using re, z.im.toNat, ?_⟩
    zify
    simpa [Int.toNat_of_nonneg hzy.le, mul_comm] using im
  · obtain ⟨u,h0,h1,hrec⟩ := exists_lucas 2
    refine ⟨2,by decide,even_two,u,fun _ => 0,h0,h1,hrec,?_⟩
    intro x y hx hy hxy
    exact (feasible ⟨x,y,hx,hy,hxy⟩).elim


end SmoothNegativePell

/- Odd-prime ranks of apparition and lifting for the Lucas recurrence
u₀ = 0, u₁ = 1, uₙ₊₂ = P uₙ₊₁ + uₙ. -/

namespace SmoothLucas

private theorem add_formula {P : ℕ} {u : ℕ → ℕ} (h0 : u 0 = 0) (h1 : u 1 = 1)
    (recU : ∀ k, u (k+2) = P*u (k+1) + u k) (m n : ℕ) :
    u (m+n+1) = u (m+1)*u (n+1) + u m*u n := by
  induction m using Nat.twoStepInduction with
  | zero => simp [h0,h1]
  | one =>
    have htwo : u 2 = P := by simpa [h0,h1] using recU 0
    rw [show 1+n+1=n+2 by omega, recU n]
    simp [htwo,h1]
  | more m h h' =>
    rw [show m+2+n+1=(m+n+1)+2 by omega, recU (m+n+1)]
    rw [show m+n+1+1=(m+1)+n+1 by omega, h', h]
    rw [show m+2+1=(m+1)+2 by omega,recU (m+1),recU m]
    ring

private theorem consecutive {P : ℕ} {u : ℕ → ℕ} (h1 : u 1 = 1)
    (recU : ∀ k, u (k+2) = P*u (k+1) + u k) {p : ℕ} (hp : p.Prime) (n : ℕ) :
    p ∣ u n → ¬ p ∣ u (n+1) := by
  induction n with
  | zero => simp [h1,hp.not_dvd_one]
  | succ n ih =>
    intro h hn
    have hh : p ∣ P*u (n+1) := dvd_mul_of_dvd_right h _
    have hprev : p ∣ u n := (Nat.dvd_add_iff_right hh).mpr ((recU n) ▸ hn)
    exact ih hprev h

private theorem rank_exists {P : ℕ} {u : ℕ → ℕ} (h0 : u 0 = 0) (h1 : u 1 = 1)
    (recU : ∀ k, u (k+2) = P*u (k+1) + u k) {p : ℕ} (hp : p.Prime) :
    ∃ r : ℕ, 0 < r ∧ ∀ n : ℕ, (p ∣ u n ↔ r ∣ n) := by
  classical
  let _ : NeZero p := ⟨hp.ne_zero⟩
  let s : Equiv.Perm (ZMod p × ZMod p) := {
    toFun z := (z.2, z.1 + P*z.2)
    invFun z := (z.2-P*z.1, z.1)
    left_inv := by rintro ⟨a,b⟩; simp
    right_inv := by rintro ⟨a,b⟩; simp }
  have iterate (n : ℕ) : (s^n) (0,1) = ((u n : ZMod p), (u (n+1) : ZMod p)) := by
    induction n with
    | zero => simp [h0,h1]
    | succ n ih =>
      rw [pow_succ', Equiv.Perm.mul_apply, ih]
      change ((u (n+1) : ZMod p), (u n : ZMod p) + (P : ZMod p)*u (n+1)) = _
      rw [recU n]
      push_cast
      congr 1
      ring
  have existsHit : ∃ k : ℕ, 0 < k ∧ p ∣ u k := by
    have hi := iterate (orderOf s)
    rw [pow_orderOf_eq_one] at hi
    have hzero : (u (orderOf s) : ZMod p) = 0 := (congrArg Prod.fst hi).symm
    exact ⟨orderOf s,orderOf_pos s,(ZMod.natCast_eq_zero_iff _ _).mp hzero⟩
  let r := Nat.find existsHit
  obtain ⟨hrpos,hrp⟩ := Nat.find_spec existsHit
  have hnot : ¬ p ∣ u (r+1) := consecutive h1 recU hp r hrp
  have period (k : ℕ) : p ∣ u (k+r) ↔ p ∣ u k := by
    cases k with
    | zero => simp [h0,show p ∣ u r from hrp]
    | succ k =>
      rw [show k.succ+r=k+r+1 by omega,add_formula h0 h1 recU k r]
      have hsecond : p ∣ u k*u r := dvd_mul_of_dvd_right hrp _
      rw [← Nat.dvd_add_iff_left hsecond,hp.dvd_mul]
      simp [hnot]
  refine ⟨r,hrpos,?_⟩
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases hn : n < r
    · by_cases hz : n = 0
      · simp [hz,h0]
      · have nn : ¬p ∣ u n := fun h => (not_le_of_gt hn) (Nat.find_min' existsHit ⟨by omega,h⟩)
        have nr : ¬r ∣ n := fun h => (not_le_of_gt hn) (Nat.le_of_dvd (by omega) h)
        simp [nn,nr]
    · have hk : n-r < n := by dsimp [r] at *; omega
      calc
        p ∣ u n ↔ p ∣ u ((n-r)+r) := by rw [Nat.sub_add_cancel (by omega : r ≤ n)]
        _ ↔ p ∣ u (n-r) := period _
        _ ↔ r ∣ n-r := ih _ hk
        _ ↔ r ∣ n := by
          conv_rhs => rw [← Nat.sub_add_cancel (by omega : r ≤ n)]
          simp


private theorem block_coordinates {P : ℕ} {u : ℕ → ℕ} (h0 : u 0 = 0) (h1 : u 1 = 1)
    (recU : ∀ k, u (k+2) = P*u (k+1) + u k) (j k : ℕ)
    (v : ℕ → ℕ × ℕ) (v0 : v 0 = (1,0))
    (vs : ∀ k, v (k+1) = (u j *(v k).1 + u (j+1)^2*(v k).2, (v k).1 + (u j+P*u (j+1))*(v k).2)) :
    u ((j+1)*k) = u (j+1)*(v k).2 ∧
    u ((j+1)*k+1) = (v k).1 + P*u (j+1)*(v k).2 := by
  induction k with
  | zero => simp [h0,h1,v0]
  | succ k ih =>
    obtain ⟨ih₀,ih₁⟩ := ih
    constructor
    · rw [show (j+1)*(k+1) = (j+1)*k+j+1 by ring, add_formula h0 h1 recU]
      rw [ih₀,ih₁]
      rw [vs]
      ring
    · rw [show (j+1)*(k+1)+1 = (j+1)*k+(j+1)+1 by ring, add_formula h0 h1 recU]
      rw [ih₀,ih₁,recU j]
      rw [vs]
      ring

private theorem block_first {P a b p : ℕ} (hb : p ∣ b)
    (v : ℕ → ℕ × ℕ) (v0 : v 0 = (1,0))
    (vs : ∀ k, v (k+1) = (a*(v k).1 + b^2*(v k).2, (v k).1 + (a+P*b)*(v k).2)) (k : ℕ) :
    ((v k).1 : ZMod (p*p)) = (a : ZMod (p*p)) ^ k := by
  have hb₂ : (b : ZMod (p*p))^2 = 0 := by
    simpa [pow_two] using (ZMod.natCast_eq_zero_iff (b*b) (p*p)).2 (Nat.mul_dvd_mul hb hb)
  induction k with
  | zero => simp [v0]
  | succ k ih =>
    rw [vs]
    push_cast
    rw [ih,hb₂,pow_succ]
    ring

/-- A second-order expansion of the complementary coordinate. Multiplying
by two avoids division in a ring modulo p². -/
private theorem block_second {P a b p : ℕ} (hb : p ∣ b)
    (v : ℕ → ℕ × ℕ) (v0 : v 0 = (1,0))
    (vs : ∀ k, v (k+1) = (a*(v k).1 + b^2*(v k).2, (v k).1 + (a+P*b)*(v k).2)) (k : ℕ) :
    2 * ((v (k+2)).2 : ℕ) ≡
      2*(k+2)*a^(k+1) + (k+2)*(k+1)*P*b*a^k [MOD p*p] := by
  apply (ZMod.natCast_eq_natCast_iff _ _ _).mp
  push_cast
  have hb₂ : (b : ZMod (p*p))^2 = 0 := by
    simpa [pow_two] using (ZMod.natCast_eq_zero_iff (b*b) (p*p)).2 (Nat.mul_dvd_mul hb hb)
  induction k with
  | zero => simp [vs,v0]; ring
  | succ k ih =>
    let R := ZMod (p*p)
    have next : (v (k.succ+2)).2 =
        (v (k+2)).1 + (a+P*b)*(v (k+2)).2 := by rw [show k.succ+2=(k+2)+1 by omega,vs (k+2)]
    rw [next]
    push_cast
    have ha := block_first (P:=P) (a:=a) hb v v0 vs (k+2)
    rw [ha]
    calc
      _ = 2*(a:R)^(k+2) + ((a:R)+P*b)*(2*((v (k+2)).2 : R)) := by ring
      _ = _ := by
        rw [ih]
        simp only [pow_succ]
        linear_combination ((k:R)+2)*((k:R)+1)*(P:R)^2*(a:R)^k * hb₂


private theorem block_prime {P a b p q : ℕ} (hp : p.Prime) (hn2 : p ≠ 2)
    (hq : q.Prime) (hb : p ∣ b) (ha : ¬ p ∣ a)
    (v : ℕ → ℕ × ℕ) (v0 : v 0 = (1,0))
    (vs : ∀ k, v (k+1) = (a*(v k).1 + b^2*(v k).2, (v k).1 + (a+P*b)*(v k).2)) :
    (v q).2.factorization p = q.factorization p := by
  let k := q-2
  have he : k + 2 = q := by have := hq.two_le; dsimp [k]; omega
  have hcong := block_second (P:=P) (a:=a) hb v v0 vs k
  rw [he] at hcong
  have hpnot2 : ¬p ∣ 2 := fun h => hn2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp h)
  have hnpa : ¬p ∣ a^(k+1) := fun h => ha (hp.dvd_of_dvd_pow h)
  have hsecond : p ∣ q*(k+1)*P*b*a^k :=
    dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hb _) _
  have hfirst : (p ∣ (v q).2) ↔ p=q := by
    calc
      _ ↔ p ∣ 2*(v q).2 := by simp [hp.dvd_mul,hpnot2]
      _ ↔ _ := hcong.dvd_iff (dvd_mul_right p p)
      _ ↔ p ∣ 2*q*a^(k+1) := (Nat.dvd_add_iff_left hsecond).symm
      _ ↔ p=q := by simp [hp.dvd_mul,hpnot2,hnpa,Nat.prime_dvd_prime_iff_eq hp hq]
  by_cases hEq : p=q
  · subst p
    have hsecond₂ : q*q ∣ q*(k+1)*P*b*a^k := by
      obtain ⟨v,hv⟩ := hb
      refine ⟨(k+1)*P*v*a^k,?_⟩
      rw [hv]
      ring
    have hnot : ¬q*q ∣ (v q).2 := by
      intro h
      have hright := (hcong.dvd_iff (dvd_refl _)).mp (dvd_mul_of_dvd_right h 2)
      have hleft := (Nat.dvd_add_iff_left hsecond₂).mpr hright
      rw [show 2*q*a^(k+1)=q*(2*a^(k+1)) by ring] at hleft
      have hbad := Nat.dvd_of_mul_dvd_mul_left hp.pos hleft
      exact (hp.dvd_mul.mp hbad).elim hpnot2 hnpa
    have hne : (v q).2 ≠ 0 := fun h => hnot (h ▸ dvd_zero _)
    have hpos := hp.factorization_pos_of_dvd hne (hfirst.mpr rfl)
    have hsmall : ¬2 ≤ (v q).2.factorization q := by
      intro h
      exact hnot (by simpa [pow_two] using (hp.pow_dvd_iff_le_factorization hne).mpr h)
    rw [hp.factorization_self]
    omega
  · rw [Nat.factorization_eq_zero_of_not_dvd (fun h => hEq (hfirst.mp h))]
    rw [Nat.factorization_eq_zero_of_not_dvd (fun h => hEq ((Nat.prime_dvd_prime_iff_eq hp hq).mp h))]


private theorem term_pos {P : ℕ} {u : ℕ → ℕ} (hP : 0 < P) (h1 : u 1 = 1)
    (recU : ∀ k, u (k+2) = P*u (k+1) + u k) {n : ℕ} (h : 0 < n) : 0 < u n := by
  obtain ⟨a,rfl⟩ := Nat.exists_eq_succ_of_ne_zero h.ne'
  induction a with
  | zero => simp [h1]
  | succ a ih =>
    change 0 < u (a+2)
    rw [recU]
    exact Nat.add_pos_left (Nat.mul_pos hP (ih (Nat.succ_pos a))) _

private theorem multiple_dvd {P : ℕ} {u : ℕ → ℕ} (h0 : u 0 = 0) (h1 : u 1 = 1)
    (recU : ∀ k, u (k+2) = P*u (k+1) + u k) {n : ℕ} (h : 0 < n) (k : ℕ) :
    u n ∣ u (n*k) := by
  obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero h.ne'
  induction k with
  | zero => simp [h0]
  | succ k ih =>
    rw [show (j+1)*(k+1) = (j+1)*k+j+1 by ring, add_formula h0 h1 recU]
    exact dvd_add (dvd_mul_left _ _) (dvd_mul_of_dvd_left ih _)

private theorem lift_prime {P : ℕ} {u : ℕ → ℕ} (hP : 0 < P) (h0 : u 0 = 0) (h1 : u 1 = 1)
    (recU : ∀ k, u (k+2) = P*u (k+1) + u k) {p q n : ℕ}
    (hp : p.Prime) (hn2 : p ≠ 2) (hq : q.Prime) (hn : 0 < n) (hd : p ∣ u n) :
    (u (n*q)).factorization p = (u n).factorization p + q.factorization p := by
  obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  have ha : ¬ p ∣ u j := fun h => consecutive h1 recU hp j h hd
  let a := u j
  let b := u (j+1)
  let v : ℕ → ℕ × ℕ := Nat.rec (1,0) fun _ z =>
    (a*z.1+b^2*z.2, z.1+(a+P*b)*z.2)
  have v0 : v 0 = (1,0) := rfl
  have vs (k : ℕ) : v (k+1) =
      (a*(v k).1+b^2*(v k).2, (v k).1+(a+P*b)*(v k).2) := rfl
  have hh := block_prime (P:=P) hp hn2 hq hd ha v v0 vs
  have hprod := (block_coordinates h0 h1 recU j q v v0 vs).1
  have hu := term_pos hP h1 recU (Nat.mul_pos (Nat.succ_pos j) hq.pos)
  have hb : (v q).2 ≠ 0 := by
    intro hz
    exact hu.ne' (hprod.trans (by rw [hz,mul_zero]))
  rw [hprod, Nat.factorization_mul (term_pos hP h1 recU (Nat.succ_pos j)).ne' hb,
    Finsupp.add_apply,hh]

private theorem lift_all {P : ℕ} {u : ℕ → ℕ} (hP : 0 < P) (h0 : u 0 = 0) (h1 : u 1 = 1)
    (recU : ∀ k, u (k+2) = P*u (k+1) + u k) {p n : ℕ}
    (hp : p.Prime) (hn2 : p ≠ 2) (hn : 0 < n) (hd : p ∣ u n) (k : ℕ) (hk : 0 < k) :
    (u (n*k)).factorization p = (u n).factorization p + k.factorization p := by
  induction k using Nat.strong_induction_on with
  | h k ih =>
    by_cases hone : k=1
    · simp [hone]
    let q := k.minFac
    have hq : q.Prime := Nat.minFac_prime hone
    let t := k/q
    have hqt : t*q=k := Nat.div_mul_cancel (Nat.minFac_dvd _)
    have ht : 0<t := Nat.div_pos (Nat.minFac_le hk) hq.pos
    have htlt : t<k := Nat.div_lt_self hk hq.one_lt
    have hprev := ih t htlt ht
    have hdt := dvd_trans hd (multiple_dvd h0 h1 recU hn t)
    have hnext := lift_prime hP h0 h1 recU hp hn2 hq (Nat.mul_pos hn ht) hdt
    have hkfac : k.factorization p = t.factorization p + q.factorization p := by
      rw [← hqt,Nat.factorization_mul ht.ne' hq.ne_zero,Finsupp.add_apply]
    rw [mul_assoc,hqt] at hnext
    omega

/-- For odd primes, divisibility is periodic at the rank of apparition
and every subsequent multiple gains precisely the prime factors of its
index multiplier. This proof uses the integer recurrence and the
second-order block identity, including when p divides the discriminant. -/
theorem valuation_rank (P : ℕ) (u : ℕ → ℕ) (hP : 2 ≤ P) (_ : Even P)
    (h0 : u 0 = 0) (h1 : u 1 = 1) (recU : ∀ k, u (k+2) = P*u (k+1) + u k)
    (p : ℕ) (hp : p.Prime) (hn2 : p ≠ 2) :
    ∃ r : ℕ, 0 < r ∧ ∀ n : ℕ, 0 < n →
      (p ∣ u n ↔ r ∣ n) ∧
      (r ∣ n → (u n).factorization p + r.factorization p =
        n.factorization p + (u r).factorization p) := by
  obtain ⟨r,hrpos,hperiod⟩ := rank_exists h0 h1 recU hp
  refine ⟨r,hrpos,?_⟩
  intro n hn
  refine ⟨hperiod n,?_⟩
  rintro ⟨k,rfl⟩
  have hk : 0 < k := by
    by_contra! h
    have hk0 : k=0 := by omega
    simp [hk0] at hn
  have hd := (hperiod r).mpr (dvd_refl r)
  have h := lift_all (by omega : 0<P) h0 h1 recU hp hn2 hrpos hd k hk
  rw [Nat.factorization_mul hrpos.ne' hk.ne', Finsupp.add_apply,h]
  omega


end SmoothLucas

/-
# A finite-support bound for values of x²+1 from negative Pell and Lucas data

This file isolates the two classical number-theoretic inputs. The counting and
prime-support injection below are deductions, not axioms. All indices are positive
and odd; the Lucas trace parameter is even. See the accompanying source audit.
-/

namespace SmoothQuadratic

open Finset

private theorem positive_and_parity {P : ℕ} {u : ℕ → ℕ}
    (hP : 2 ≤ P) (heven : Even P) (h0 : u 0 = 0) (h1 : u 1 = 1)
    (hrec : ∀ k : ℕ, u (k+2) = P * u (k+1) + u k) (n : ℕ) :
    0 < u (n+1) ∧ u n % 2 = n % 2 ∧ u (n+1) % 2 = (n+1) % 2 := by
  have hev : P % 2 = 0 := Nat.even_iff.mp heven
  induction n with
  | zero => simp [h0, h1]
  | succ n ih =>
    refine ⟨?_, ih.2.2, ?_⟩
    · change 0 < u (n+2)
      rw [hrec]
      exact Nat.add_pos_left (Nat.mul_pos (by omega) ih.1) _
    · change u (n+2) % 2 = (n+2) % 2
      calc
        u (n+2) % 2 = u n % 2 := by rw [hrec, Nat.add_mod, Nat.mul_mod, hev]; simp
        _ = _ := by omega

private theorem twice_le_next {P : ℕ} {u : ℕ → ℕ} (hP : 2 ≤ P)
    (hrec : ∀ k : ℕ, u (k+2) = P * u (k+1) + u k) {n : ℕ}
    (hn : 0 < n) : 2 * u n ≤ u (n+1) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  change 2 * u (k+1) ≤ u (k+2)
  rw [hrec]
  exact (Nat.mul_le_mul_right (u (k+1)) hP).trans (Nat.le_add_right _ _)

private theorem growth {P : ℕ} {u : ℕ → ℕ} (hP : 2 ≤ P)
    (hrec : ∀ k : ℕ, u (k+2) = P * u (k+1) + u k)
    (g t : ℕ) (hg : 0 < g) : (t + 4) * u g ≤ u (g + (t + 2)) := by
  induction t with
  | zero =>
    have h := twice_le_next hP hrec hg
    have hh := twice_le_next hP hrec (show 0 < g+1 by omega)
    change 2 * u (g+1) ≤ u (g+2) at hh
    change 4 * u g ≤ u (g+2)
    omega
  | succ t ih =>
    have h := twice_le_next hP hrec (show 0 < g+(t+2) by omega)
    have hsmall : u g ≤ (t + 4) * u g := by
      calc
        u g = 1 * u g := by simp
        _ ≤ _ := Nat.mul_le_mul_right _ (by omega)
    rw [show t.succ+4 = t+4+1 by omega, Nat.add_mul, one_mul]
    change (t+4)*u g + u g ≤ u ((g+(t+2))+1)
    omega

/-- For odd indices, equal sets of prime factors force equal indices.
Multiplicities are recovered only at their common rank, via the lifting law. -/
theorem support_injective {P : ℕ} {u : ℕ → ℕ}
    (hP : 2 ≤ P) (heven : Even P) (h0 : u 0 = 0) (h1 : u 1 = 1)
    (hrec : ∀ k : ℕ, u (k+2) = P * u (k+1) + u k)
    {m n : ℕ} (hm : Odd m) (hn : Odd n)
    (hsupp : (u m).primeFactors = (u n).primeFactors) : m = n := by
  have data := positive_and_parity hP heven h0 h1 hrec
  have pos : ∀ i : ℕ, 0 < i → 0 < u i := by
    intro i hi
    obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hi.ne'
    exact (data j).1
  have sub : ∀ i j : ℕ, Odd i → Odd j →
      (u i).primeFactors ⊆ (u j).primeFactors → i = Nat.gcd i j := by
    intro i j hi hj hsubset
    have hio := Nat.odd_iff.mp hi
    have hjo := Nat.odd_iff.mp hj
    have hip : 0 < i := by omega
    have hjp : 0 < j := by omega
    let g := Nat.gcd i j
    have hgi : g ∣ i := Nat.gcd_dvd_left _ _
    have hgj : g ∣ j := Nat.gcd_dvd_right _ _
    have hgp : 0 < g := Nat.gcd_pos_of_pos_left j hip
    obtain ⟨k, hk⟩ := hgi
    have hkp : 0 < k := by
      by_contra! h
      have : k = 0 := by omega
      simp [this] at hk
      omega
    have hdiv : u i ∣ u g * k := by
      apply (Nat.factorization_le_iff_dvd (pos i hip).ne' (Nat.mul_pos (pos g hgp) hkp).ne').mp
      intro p
      rw [Nat.factorization_mul (pos g hgp).ne' hkp.ne', Finsupp.add_apply]
      by_cases hpm : p ∈ (u i).primeFactors
      · have hp := Nat.prime_of_mem_primeFactors hpm
        have hpi := Nat.dvd_of_mem_primeFactors hpm
        have hpj := Nat.dvd_of_mem_primeFactors (hsubset hpm)
        have hp2 : p ≠ 2 := by
          intro h
          subst p
          have hv := (data i).2.1
          have hd := Nat.mod_eq_zero_of_dvd hpi
          omega
        obtain ⟨r, _, hr⟩ := SmoothLucas.valuation_rank P u hP heven h0 h1 hrec p hp hp2
        have ri := (hr i hip).1.mp hpi
        have rj := (hr j hjp).1.mp hpj
        have rg : r ∣ g := Nat.dvd_gcd ri rj
        have vi := (hr i hip).2 ri
        have vg := (hr g hgp).2 rg
        have add : i.factorization p = g.factorization p + k.factorization p := by
          rw [hk, Nat.factorization_mul hgp.ne' hkp.ne', Finsupp.add_apply]
        omega
      · have hzero : (u i).factorization p = 0 := by
          by_cases hpp : p.Prime
          · apply Nat.factorization_eq_zero_of_not_dvd
            exact fun hd => hpm (Nat.mem_primeFactors.mpr ⟨hpp, hd, (pos i hip).ne'⟩)
          · exact Nat.factorization_eq_zero_of_not_prime _ hpp
        omega
    have hle := Nat.le_of_dvd (Nat.mul_pos (pos g hgp) hkp) hdiv
    by_contra hne
    have hodd : Odd k := (Nat.odd_mul.mp (hk ▸ hi)).2
    have hkm := Nat.odd_iff.mp hodd
    have hkl : 3 ≤ k := by
      by_contra! h
      have : k = 1 := by omega
      exact hne (by simpa [this] using hk)
    obtain ⟨l, hl⟩ : ∃ l : ℕ, i = g+(l+2) ∧ k ≤ l+3 := by
      refine ⟨g*(k-1)-2, ?_⟩
      have hmul : g*(k-1) + g = g*k := by rw [← Nat.mul_succ]; congr 1; omega
      have hbig : k-1 ≤ g*(k-1) := Nat.le_mul_of_pos_left _ hgp
      have hdelta : k ≤ g*(k-1)+1 := by omega
      -- When g=1, the gap equals k−1 rather than k.
      omega
    have hgrowth := growth hP hrec g l hgp
    rw [← hl.1] at hgrowth
    have hstrict : u g * k < (l+4)*u g := by
      rw [Nat.mul_comm]
      exact Nat.mul_lt_mul_of_pos_right (by omega) (pos g hgp)
    omega
  have a := sub m n hm hn hsupp.le
  have b := sub n m hn hm hsupp.symm.le
  rw [Nat.gcd_comm n m, ← a] at b
  exact b.symm


/-- If all prime factors of x²+1 belong to T, there are at most 4^|T|
possible positive arguments. The two powerset choices are the squarefree
kernel of x²+1 and the exact support of its Lucas term. -/
theorem count_odd_arguments
    (T V : Finset ℕ) (inputs : ∀ x ∈ V, 0 < x ∧ Odd x ∧ (x^2+1).primeFactors.erase 2 ⊆ T) :
    V.card ≤ 2 ^ T.card * 2 ^ T.card := by
  classical
  let K (C : Finset ℕ) : ℕ := 2*(∏ p ∈ C, p)
  let W (C : Finset ℕ) : Finset ℕ := V.filter fun x =>
    2 ≤ K C ∧ Squarefree (K C) ∧
      ∃ y : ℕ, 0 < y ∧ x^2+1 = K C * y^2 ∧ y.primeFactors ⊆ T
  have cover : V ⊆ T.powerset.biUnion W := by
    intro x hx
    obtain ⟨hxp, hxodd, hxT⟩ := inputs x hx
    have hn : 0 < x^2+1 := by omega
    obtain ⟨d,y,hdp,hyp,hprod,hsq⟩ := Nat.sq_mul_squarefree_of_pos hn
    have hdy : x^2+1 = d * y^2 := by rw [← hprod]; ring
    have hd2 : 2 ≤ d := by
      by_contra! h
      have hd1 : d = 1 := by omega
      rw [hd1, one_mul] at hdy
      by_cases hxy : y ≤ x
      · have hle : y^2 ≤ x^2 := Nat.pow_le_pow_left hxy 2
        omega
      · have hle : (x+1)^2 ≤ y^2 := Nat.pow_le_pow_left (by omega) 2
        nlinarith
    have hdvd : d ∣ x^2+1 := ⟨y^2, hdy⟩
    have hyvd : y ∣ x^2+1 := ⟨d*y, by rw [hdy]; ring⟩
    have residue : (x^2+1)%4=2 := by
      obtain ⟨k,hk⟩ := hxodd
      have heq : x^2+1=4*(k*k+k)+2 := by rw [hk]; ring
      omega
    have hyodd : ¬2 ∣ y := by
      rintro ⟨k,hy⟩
      have h4 : 4 ∣ x^2+1 := ⟨d*k^2, by rw [hdy,hy];ring⟩
      have := Nat.mod_eq_zero_of_dvd h4
      omega
    have hdeven : 2 ∣ d := by
      have h : 2 ∣ d*y^2 := by rw [←hdy];omega
      exact (Nat.prime_two.dvd_mul.mp h).resolve_right
        (fun he => hyodd (Nat.prime_two.dvd_of_dvd_pow he))
    have hdmem : 2 ∈ d.primeFactors := Nat.mem_primeFactors.mpr ⟨Nat.prime_two,hdeven,hdp.ne'⟩
    have hdT : d.primeFactors.erase 2 ⊆ T := by
      intro p hp
      obtain ⟨hp2,hpd⟩ := mem_erase.mp hp
      exact hxT (mem_erase.mpr ⟨hp2,Nat.primeFactors_mono hdvd hn.ne' hpd⟩)
    have hyT : y.primeFactors ⊆ T := by
      intro p hp
      have hp2 : p ≠ 2 := fun hh => hyodd (hh ▸ Nat.dvd_of_mem_primeFactors hp)
      exact hxT (mem_erase.mpr ⟨hp2,Nat.primeFactors_mono hyvd hn.ne' hp⟩)
    refine mem_biUnion.mpr ⟨d.primeFactors.erase 2, mem_powerset.mpr hdT, ?_⟩
    apply mem_filter.mpr
    refine ⟨hx, ?_⟩
    have hK : K (d.primeFactors.erase 2) = d :=
      (Finset.mul_prod_erase d.primeFactors (fun t : ℕ => t) hdmem).trans
        (Nat.prod_primeFactors_of_squarefree hsq)
    rw [hK]
    exact ⟨hd2, hsq, y, hyp, hdy, hyT⟩
  have bound (C : Finset ℕ) : (W C).card ≤ T.powerset.card := by
    by_cases nonempty : (W C).Nonempty
    · obtain ⟨x₀, hx₀⟩ := nonempty
      obtain ⟨_, hd2, hsq, _⟩ := mem_filter.mp hx₀
      obtain ⟨P, hP, hEven, u, f, h0, h1, hrec, param⟩ := SmoothNegativePell.parameterize (K C) hd2 hsq
      have rep : ∀ x : ↥(W C), ∃ m : ℕ, Odd m ∧ x.val = f m ∧ (u m).primeFactors ⊆ T := by
        intro x
        obtain ⟨hxV, _, _, y, hyp, hxy, hyT⟩ := mem_filter.mp x.property
        obtain ⟨m, hm, hxf, hmy⟩ := param x.val y (inputs _ hxV).1 hyp hxy
        exact ⟨m, hm, hxf, (Nat.primeFactors_mono hmy hyp.ne').trans hyT⟩
      choose m hm hxf hT using rep
      let sig (x : ↥(W C)) := (u (m x)).primeFactors
      have inj : Function.Injective sig := by
        intro x z h
        have hz := support_injective hP hEven h0 h1 hrec (hm x) (hm z) h
        exact Subtype.ext ((hxf x).trans ((congrArg f hz).trans (hxf z).symm))
      have lands : ((W C).attach.image sig) ⊆ T.powerset := by
        intro S hS
        obtain ⟨x, _, rfl⟩ := mem_image.mp hS
        exact mem_powerset.mpr (hT x)
      have h := card_le_card lands
      simpa [card_image_of_injective _ inj] using h
    · simp [Finset.not_nonempty_iff_eq_empty.mp nonempty]
  have hcount : V.card ≤ T.powerset.card * T.powerset.card :=
    (card_le_card cover).trans (card_biUnion_le_card_mul _ _ _ (fun C _ => bound C))
  simpa using hcount


end SmoothQuadratic

namespace SmoothMatching

open Finset

/-- A maximum matching saturates an edge at one end or the other. Here no
finiteness of the ambient receiver type is needed. -/
private theorem maximal_sources (B : Finset ℕ) (Edge : ℕ → ℕ → Prop) :
    ∃ A ⊆ B, ∃ f : ℕ → ℕ, Set.InjOn f (A : Set ℕ) ∧ (∀ p ∈ A, Edge p (f p)) ∧
      ∀ p ∈ B \ A, ∀ r, Edge p r → r ∈ A.image f := by
  classical
  let candidates : Finset (Finset ℕ) := B.powerset.filter fun (A : Finset ℕ) => ∃ f : ℕ → ℕ,
    Set.InjOn f (A : Set ℕ) ∧ ∀ p ∈ A, Edge p (f p)
  have empty : ∅ ∈ candidates := by
    apply mem_filter.mpr
    exact ⟨mem_powerset.mpr (empty_subset _),fun _ => 0,by simp,by simp⟩
  obtain ⟨A,hA,hmax⟩ := Finset.exists_max_image candidates Finset.card ⟨∅,empty⟩
  obtain ⟨hAB, f, hinj,hedge⟩ := mem_filter.mp hA
  have hsub := mem_powerset.mp hAB
  refine ⟨A,hsub,f,hinj,hedge,?_⟩
  intro p hp r hpr
  obtain ⟨hpB,hpA⟩ := mem_sdiff.mp hp
  by_contra hmissing
  let g : ℕ → ℕ := fun t => if t=p then r else f t
  have hg : Set.InjOn g (↑(insert p A) : Set ℕ) := by
    intro u hu v hv he
    change u ∈ insert p A at hu
    change v ∈ insert p A at hv
    rcases mem_insert.mp hu with rfl | huA
    · rcases mem_insert.mp hv with rfl | hvA
      · rfl
      · have hvp : v ≠ u := fun h => hpA (h ▸ hvA)
        have eq : r = f v := by simpa [g,hvp] using he
        exact (hmissing (mem_image.mpr ⟨v,hvA,eq.symm⟩)).elim
    · have hup : u ≠ p := fun h => hpA (h ▸ huA)
      rcases mem_insert.mp hv with rfl | hvA
      · have eq : f u = r := by simpa [g,hup] using he
        exact (hmissing (mem_image.mpr ⟨u,huA,eq⟩)).elim
      · have hvp : v ≠ p := fun h => hpA (h ▸ hvA)
        exact hinj huA hvA (by simpa [g,hup,hvp] using he)
  have larger : insert p A ∈ candidates := by
    apply mem_filter.mpr
    refine ⟨mem_powerset.mpr (Finset.insert_subset hpB hsub),g,hg,?_⟩
    intro t ht
    rcases mem_insert.mp ht with rfl | ht
    · simpa [g] using hpr
    · have htp : t ≠ p := fun h => hpA (h ▸ ht)
      simpa [g,htp] using hedge t ht
  have contra := hmax _ larger
  rw [Finset.card_insert_of_notMem hpA] at contra
  omega

private theorem prime_square_receiver {r x : ℕ} (hr : r.Prime) (hr2 : r ≠ 2)
    (hd : r ∣ x^2+1) : r % 4 = 1 := by
  have hz : (x : ZMod r)^2+1 = 0 := by
    simpa using (ZMod.natCast_eq_zero_iff _ _).2 hd
  have hs : IsSquare (-1 : ZMod r) := ⟨x,by linear_combination -hz⟩
  have hm : r ∈ r.primeFactors := by simp [hr.primeFactors]
  have excl := Nat.mod_four_ne_three_of_mem_primeFactors_of_isSquare_neg_one hm hs
  have odd := Nat.odd_iff.mp (hr.odd_of_ne_two hr2)
  omega

/-- Quantitative matching inequality. Edges need only carry primes
congruent to 1 modulo 4, and no receiver 2 is charged to the matching. -/
theorem even_source_count (B : Finset ℕ) (e : ℕ → ℕ) (m : ℕ)
    (source : ∀ p ∈ B, p.Prime ∧ p ≠ 2 ∧ 2 ≤ e p ∧ Even (e p))
    (bound : ∀ A ⊆ B, ∀ f : ℕ → ℕ, Set.InjOn f (A : Set ℕ) →
      (∀ p ∈ A, (f p).Prime ∧ f p % 4 = 1 ∧ f p ∣ p ^ e p + 1) → A.card ≤ m) :
    B.card ≤ m + 2^m * 2^m := by
  classical
  let edge (p r : ℕ) := r.Prime ∧ r%4=1 ∧ r ∣ p^e p+1
  obtain ⟨A,hAB,f,hi,hf,hcover⟩ := maximal_sources B edge
  have hA := bound A hAB f hi hf
  let T := A.image f
  let P := B \ A
  let x (p : ℕ) := p^(e p/2)
  have inj : Set.InjOn x (P : Set ℕ) := by
    intro p hp q hq equal
    have hsp := source p (mem_sdiff.mp hp).1
    have hsq := source q (mem_sdiff.mp hq).1
    have hpe : 0 < e p/2 := by have := hsp.2.2.1;omega
    have hd : p ∣ x p := dvd_pow_self _ hpe.ne'
    have hdq : p ∣ x q := by rwa [←equal]
    exact (Nat.prime_dvd_prime_iff_eq hsp.1 hsq.1).mp (hsp.1.dvd_of_dvd_pow hdq)
  have bounds : ∀ z ∈ P.image x, 0 < z ∧ Odd z ∧ (z^2+1).primeFactors.erase 2 ⊆ T := by
    intro z hz
    obtain ⟨p, hp, rfl⟩ := mem_image.mp hz
    obtain ⟨hpp,hp2,he,heven⟩ := source p (mem_sdiff.mp hp).1
    refine ⟨Nat.pow_pos hpp.pos, (hpp.odd_of_ne_two hp2).pow, ?_⟩
    intro r hr
    obtain ⟨hr2,hmem⟩ := mem_erase.mp hr
    have rp := Nat.prime_of_mem_primeFactors hmem
    have rd := Nat.dvd_of_mem_primeFactors hmem
    have rmod := prime_square_receiver rp hr2 rd
    have hexp : (e p/2)*2=e p := by have := Nat.even_iff.mp heven;omega
    have hpow : x p ^ 2 = p ^ e p := by dsimp [x];rw [←pow_mul, hexp]
    exact hcover p hp r ⟨rp,rmod,by rwa [←hpow]⟩
  have hs := SmoothQuadratic.count_odd_arguments T (P.image x) bounds
  rw [Finset.card_image_iff.mpr inj] at hs
  have hT : T.card ≤ m := card_image_le.trans hA
  have hpow : 2^T.card ≤ 2^m := Nat.pow_le_pow_right (by decide) hT
  have hP := hs.trans (Nat.mul_le_mul hpow hpow)
  have eq : P.card + A.card = B.card := Finset.card_sdiff_add_card_eq_card hAB
  omega

end SmoothMatching

namespace OMA.R_Erdos1052_erdos_1052_R2_H1_R3_H1_R2_H3_R2_H3_R1

open Finset
open scoped Classical

/-- Uniform bound on repeated odd primes of odd exponent. -/
def H1 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    let S := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1)
    let R := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p ≠ 1)
    4 ≤ S.card →
    3 ≤ n.factorization 2 →
    ((1 : ℚ) + ((2 : ℚ) ^ n.factorization 2)⁻¹) *
      (∏ q ∈ R, (1 + ((q : ℚ) ^ n.factorization q)⁻¹)) *
      (∏ p ∈ S, (1 + (p : ℚ)⁻¹)) = 2 →
    (∏ q ∈ R, (1 + ((q : ℚ) ^ n.factorization q)⁻¹)) ≤ 4 / 3 →
    (4 / 3 : ℚ) ≤ ∏ p ∈ S, (1 + (p : ℚ)⁻¹) →
    (16 / 9 : ℚ) ≤
      (∏ q ∈ R, (1 + ((q : ℚ) ^ n.factorization q)⁻¹)) * (∏ p ∈ S, (1 + (p : ℚ)⁻¹)) →
    (∏ q ∈ R, (1 + ((q : ℚ) ^ n.factorization q)⁻¹)) * (∏ p ∈ S, (1 + (p : ℚ)⁻¹)) < 2 →
    ∏ p ∈ S, (1 + p) < 2 * ∏ p ∈ S, p →
    (R.filter (fun p => Odd (n.factorization p))).card ≤ A

/-- Uniform matching bound using only actual receivers congruent to one modulo four. -/
def H2 : Prop :=
  ∃ M : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    let S := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1)
    let R := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p ≠ 1)
    4 ≤ S.card →
    3 ≤ n.factorization 2 →
    ((1 : ℚ) + ((2 : ℚ) ^ n.factorization 2)⁻¹) *
      (∏ q ∈ R, (1 + ((q : ℚ) ^ n.factorization q)⁻¹)) *
      (∏ p ∈ S, (1 + (p : ℚ)⁻¹)) = 2 →
    (∏ q ∈ R, (1 + ((q : ℚ) ^ n.factorization q)⁻¹)) ≤ 4 / 3 →
    (4 / 3 : ℚ) ≤ ∏ p ∈ S, (1 + (p : ℚ)⁻¹) →
    (16 / 9 : ℚ) ≤
      (∏ q ∈ R, (1 + ((q : ℚ) ^ n.factorization q)⁻¹)) * (∏ p ∈ S, (1 + (p : ℚ)⁻¹)) →
    (∏ q ∈ R, (1 + ((q : ℚ) ^ n.factorization q)⁻¹)) * (∏ p ∈ S, (1 + (p : ℚ)⁻¹)) < 2 →
    ∏ p ∈ S, (1 + p) < 2 * ∏ p ∈ S, p →
    ∀ A ⊆ R, ∀ f : ℕ → ℕ, Set.InjOn f (A : Set ℕ) →
      (∀ p ∈ A, Even (n.factorization p) ∧ f p ∈ n.primeFactors ∧ f p % 4 = 1 ∧
        f p ∣ 1 + p ^ n.factorization p) → A.card ≤ M

theorem receiver_mem {n p r : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hp : p ∈ n.primeFactors) (hr : r.Prime) (hclass : r % 4 = 1)
    (hdiv : r ∣ p^n.factorization p+1) : r ∈ n.primeFactors := by
  obtain ⟨hnpos,hsum⟩ := OMA.R_Erdos1052_erdos_1052_R2.sum_udiv_of_isUnitaryPerfect hn
  rw [OMA.R_Erdos1052_erdos_1052_R2.sum_udiv_eq_prod hnpos.ne'] at hsum
  have htarget : 1+p^n.factorization p ∣ 2*n := by
    rw [←hsum]
    exact Finset.dvd_prod_of_mem _ hp
  have hpdiv : r ∣ 2*n := (show r ∣ 1+p^n.factorization p by simpa [Nat.add_comm] using hdiv).trans htarget
  have hrn : r ∣ n := (hr.dvd_mul.mp hpdiv).resolve_left fun hd =>
    (show r ≠ 2 by omega) ((Nat.prime_dvd_prime_iff_eq hr Nat.prime_two).mp hd)
  exact Nat.mem_primeFactors.mpr ⟨hr,hrn,hnpos.ne'⟩

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R2_H1_R3_H1_R2_H3_R2.H3 := by
  classical
  rintro ⟨A, odd⟩ ⟨M, matching⟩
  refine ⟨A+(M+2^M*2^M),?_⟩
  intro n hn
  dsimp only
  intro hS h2 hbal hR hslow hratio hup hprod
  let R := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p ≠ 1)
  let B := R.filter (fun p => Even (n.factorization p))
  let O := R.filter (fun p => Odd (n.factorization p))
  have hO : O.card ≤ A := odd n hn hS h2 hbal hR hslow hratio hup hprod
  have mat := matching n hn hS h2 hbal hR hslow hratio hup hprod
  have hB : B.card ≤ M + 2^M*2^M := by
    apply SmoothMatching.even_source_count B (fun p => n.factorization p) M
    · intro p hp
      obtain ⟨hr,hev⟩ := Finset.mem_filter.mp hp
      obtain ⟨hpn,hp2,hne⟩ := Finset.mem_filter.mp hr
      have pp := Nat.prime_of_mem_primeFactors hpn
      have pos := pp.factorization_pos_of_dvd hn.2.ne' (Nat.dvd_of_mem_primeFactors hpn)
      exact ⟨pp,hp2,by omega,hev⟩
    · intro Z hZ f hi he
      apply mat Z (fun _ h => (Finset.mem_filter.mp (hZ h)).1) f hi
      intro p hp
      have hh := Finset.mem_filter.mp (hZ hp)
      have hpn := (Finset.mem_filter.mp hh.1).1
      obtain ⟨hr,h4,hd⟩ := he p hp
      exact ⟨hh.2,receiver_mem hn hpn hr h4 hd,h4,by simpa [Nat.add_comm] using hd⟩
  have all : R ⊆ O ∪ B := by
    intro p hp
    rcases Nat.even_or_odd (n.factorization p) with h | h
    · exact Finset.mem_union.mpr (Or.inr (Finset.mem_filter.mpr ⟨hp,h⟩))
    · exact Finset.mem_union.mpr (Or.inl (Finset.mem_filter.mpr ⟨hp,h⟩))
  exact (Finset.card_le_card all).trans <|
    (Finset.card_union_le _ _).trans (Nat.add_le_add hO hB)

/-- Neither residual estimate is stronger than the target on this same population. -/
theorem converse (full : OMA.R_Erdos1052_erdos_1052_R2_H1_R3_H1_R2_H3_R2.H3) : H1 ∧ H2 := by
  obtain ⟨K, bound⟩ := full
  constructor
  · refine ⟨K,?_⟩
    intro n hn
    dsimp only
    intro hS h2 hbal hR hslow hratio hup hprod
    exact (Finset.card_filter_le _ _).trans (bound n hn hS h2 hbal hR hslow hratio hup hprod)
  · refine ⟨K,?_⟩
    intro n hn
    dsimp only
    intro hS h2 hbal hR hslow hratio hup hprod Z hZ _ _ _
    exact (Finset.card_le_card hZ).trans (bound n hn hS h2 hbal hR hslow hratio hup hprod)

end OMA.R_Erdos1052_erdos_1052_R2_H1_R3_H1_R2_H3_R2_H3_R1
