import OMAStatements.S_oeis_a267297
import Mathlib

namespace OMA.R_oeis_a267297_R1

open Zsqrtd


private def nn (z : GaussianInt) : ℕ := z.norm.natAbs

private theorem nn_mul (x y : GaussianInt) : nn (x*y) = nn x * nn y := by
  simp [nn, Zsqrtd.norm_mul, Int.natAbs_mul]

private theorem nn_star (x : GaussianInt) : nn (star x) = nn x := by
  simp [nn, Zsqrtd.norm_conj]

private theorem nn_eq_one (x : GaussianInt) : nn x = 1 ↔ IsUnit x :=
  Zsqrtd.norm_eq_one_iff

private theorem nn_dvd {x y : GaussianInt} (h : x ∣ y) : nn x ∣ nn y := by
  obtain ⟨a, rfl⟩ := h
  rw [nn_mul]
  exact dvd_mul_right _ _

private theorem gaussian_prime {x : GaussianInt} (h : (nn x).Prime) : Prime x := by
  apply irreducible_iff_prime.mp
  refine irreducible_iff.mpr ⟨fun hu => h.ne_one ((nn_eq_one x).2 hu), ?_⟩
  intro a b hab
  have hh : nn a * nn b = nn x := by rw [← nn_mul, ← hab]
  have hd : nn a ∣ nn x := ⟨nn b,hh.symm⟩
  rcases h.eq_one_or_self_of_dvd _ hd with ha|ha
  · exact Or.inl ((nn_eq_one a).1 ha)
  · have hcancel : nn x * nn b = nn x * 1 := by simpa only [ha,mul_one] using hh
    exact Or.inr ((nn_eq_one b).1 (Nat.eq_of_mul_eq_mul_left h.pos hcancel))

private theorem star_dvd_star {x y : GaussianInt} (h : x ∣ y) : star x ∣ star y := by
  rcases h with ⟨a, rfl⟩
  exact ⟨star a, by rw [star_mul, mul_comm]⟩

private theorem coprime_conjugates {z : GaussianInt} (hz : z.re = 1 ∨ z.re = -1)
    (hi : Even z.im) {d : GaussianInt} (hd : d ∣ z) (hd' : d ∣ star z) : IsUnit d := by
  have hsum := dvd_add hd hd'
  have hz2 : z + star z = (2*z.re : ℤ) := by
    ext
    · simp; ring
    · simp
  rw [hz2] at hsum
  have hnorm : nn ((2*z.re : ℤ) : GaussianInt) = 4 := by
    unfold nn
    rw [norm_intCast]
    rcases hz with h|h <;> norm_num [h]
  have h₁ : nn d ∣ 4 := hnorm ▸ nn_dvd hsum
  have hodd : Odd (nn z) := by
    rw [nn, GaussianInt.natAbs_norm_eq]
    obtain ⟨k, hk⟩ := hi
    have hrem : z.im.natAbs % 2 = 0 := by omega
    rcases hz with h|h <;> simp only [h, Int.natAbs_one, Int.natAbs_neg, one_mul]
    all_goals exact Nat.odd_iff.mpr (by simp [Nat.add_mod, Nat.mul_mod,hrem])
  have h₂ : ¬ 2 ∣ nn d := by
    intro he
    have hz_even := he.trans (nn_dvd hd)
    rw [Nat.dvd_iff_mod_eq_zero] at hz_even
    rw [Nat.odd_iff] at hodd
    omega
  have h₃ : nn d = 1 := by
    have hb := Nat.le_of_dvd (by decide : 0 < 4) h₁
    interval_cases h : nn d <;> simp_all
  exact (nn_eq_one _).1 h₃

private theorem norm_split {m : ℕ} {z : GaussianInt} (hz : nn z ∣ m^2+1)
    (hlarge : 1 < nn z) (hcomp : ¬ (nn z).Prime) :
    ∃ x y : GaussianInt, z = x*y ∧ ¬ IsUnit x ∧ ¬ IsUnit y := by
  obtain ⟨w, hw, hw₂, hwlt⟩ := Nat.exists_dvd_of_not_prime2 (by omega : 2 ≤ nn z) hcomp
  obtain ⟨p, hp, hpw⟩ := Nat.exists_prime_and_dvd (by omega : w ≠ 1)
  have hpd := hpw.trans hw
  have hpl := (Nat.le_of_dvd (by omega : 0 < w) hpw).trans_lt hwlt
  have hs : IsSquare (-1 : ZMod p) := by
    refine ⟨(m : ZMod p), ?_⟩
    have hc : ((m^2+1 : ℕ) : ZMod p) = 0 := (ZMod.natCast_eq_zero_iff _ _).2 (hpd.trans hz)
    push_cast at hc
    linear_combination -hc
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨a,b,hab⟩ := Nat.Prime.sq_add_sq (ZMod.exists_sq_eq_neg_one_iff.mp hs)
  let g : GaussianInt := ⟨a,b⟩
  have hg : nn g = p := by simpa [nn, g, GaussianInt.natAbs_norm_eq, sq] using hab
  have h₁ : g ∣ (p : GaussianInt) := by
    refine ⟨star g, ?_⟩
    rw [← norm_eq_mul_conj, ← GaussianInt.abs_natCast_norm g]
    change (p : GaussianInt) = (nn g : GaussianInt)
    rw [hg]
  have h₂ : (p : GaussianInt) ∣ z*star z := by
    rw [← norm_eq_mul_conj, ← GaussianInt.abs_natCast_norm z]
    exact_mod_cast hpd
  have hg' : Prime g := gaussian_prime (hg ▸ hp)
  have hfactor : ∃ a : GaussianInt, nn a = p ∧ a ∣ z := by
    rcases hg'.dvd_mul.mp (h₁.trans h₂) with h|h
    · exact ⟨g,hg,h⟩
    · exact ⟨star g,by rw [nn_star,hg],by simpa using star_dvd_star h⟩
  obtain ⟨x,hx,y,rfl⟩ := hfactor
  refine ⟨x,y,rfl,?_,?_⟩
  · rw [← nn_eq_one, hx]
    exact hp.ne_one
  · rw [← nn_eq_one]
    intro h
    rw [nn_mul,hx,h,mul_one] at hpl
    exact (lt_irrefl _ hpl)

private theorem associate_cancel {a x y : GaussianInt} (ha : a ≠ 0)
    (h : Associated (a*x) (a*y)) : Associated x y := by
  obtain ⟨e, he⟩ := h
  exact ⟨e, mul_left_cancel₀ ha (by simpa only [mul_assoc] using he)⟩

private theorem coprime_of_norm_coprime {a b : GaussianInt} (h : (nn a).Coprime (nn b)) :
    IsCoprime a b := by
  rw [← isRelPrime_iff_isCoprime]
  intro d hda hdb
  apply (nn_eq_one d).1
  exact Nat.dvd_one.mp ((show Nat.gcd (nn a) (nn b) = 1 from h) ▸
    Nat.dvd_gcd (nn_dvd hda) (nn_dvd hdb))

private def separates (w u v : GaussianInt) : Prop :=
    ¬ Associated w (u*v) ∧ ¬ Associated w (star (u*v)) ∧
      ¬ Associated w (star u*v) ∧ ¬ Associated w (star (star u*v))

private theorem separation_symm {w u v : GaussianInt} (h : separates w u v) :
    separates w v u := by
  unfold separates at h ⊢
  refine ⟨?_,?_,?_,?_⟩
  · simpa only [mul_comm v u] using h.1
  · simpa only [mul_comm v u] using h.2.1
  · simpa only [star_mul, star_star] using h.2.2.2
  · simpa only [star_mul, star_star] using h.2.2.1

private theorem separate_when_split {u a b : GaussianInt}
    (hu : ¬ IsUnit u) (ha : ¬ IsUnit a) (hb : ¬ IsUnit b)
    (hz : (u*(a*b)).re = 1 ∨ (u*(a*b)).re = -1)
    (hi : Even (u*(a*b)).im) (hc : (nn u).Coprime (nn (a*b))) :
    ∃ w : GaussianInt, nn w = nn (u*(a*b)) ∧ separates w u (a*b) := by
  let w := u*(star a*b)
  have hnorm : nn w = nn (u*(a*b)) := by simp [w, nn_mul, nn_star]
  have hu' : u ∣ u*(a*b) := dvd_mul_right _ _
  have ha' : a ∣ u*(a*b) := dvd_mul_of_dvd_right (dvd_mul_right _ _) _
  have hb' : b ∣ u*(a*b) := dvd_mul_of_dvd_right (dvd_mul_left _ _) _
  have haw : star a ∣ w := dvd_mul_of_dvd_right (dvd_mul_right _ _) _
  have huw : u ∣ w := dvd_mul_right _ _
  have hne : u ≠ 0 := by
    intro h
    rw [h,zero_mul] at hz
    norm_num at hz
  have ha0 : star a ≠ 0 := by
    intro h
    have h' : a = 0 := by simpa using congrArg star h
    rw [h',zero_mul,mul_zero] at hz
    norm_num at hz
  refine ⟨w,hnorm,?_,?_,?_,?_⟩
  · intro hw
    have hua := coprime_conjugates hz hi (haw.trans hw.dvd) (star_dvd_star ha')
    exact ha ((nn_eq_one a).1 (by simpa only [← nn_star a] using (nn_eq_one _).2 hua))
  · intro hw
    exact hu (coprime_conjugates hz hi hu' (huw.trans hw.dvd))
  · intro hw
    have hdu := (coprime_of_norm_coprime hc).dvd_of_dvd_mul_right (huw.trans hw.dvd)
    exact hu (coprime_conjugates hz hi hu' (hdu.trans (star_dvd_star hu')))
  · intro hw
    have h := associate_cancel hne (show Associated (u*(star a*b)) (u*(star a*star b)) by
      simpa only [star_mul, star_star, mul_comm (star b) (star a), mul_comm (star a*star b) u] using hw)
    have h' := associate_cancel ha0 h
    exact hb (coprime_conjugates hz hi hb' (h'.dvd.trans (star_dvd_star hb')))

private theorem gaussian_prime_factor {u z : GaussianInt} (hpr : (nn u).Prime)
    (hdiv : nn u ∣ nn z) : u ∣ z ∨ u ∣ star z := by
  have h₁ : u ∣ ((nn u : ℕ) : GaussianInt) := by
    refine ⟨star u, ?_⟩
    rw [← norm_eq_mul_conj, ← GaussianInt.abs_natCast_norm u]
    rfl
  have h₂ : ((nn u : ℕ) : GaussianInt) ∣ z*star z := by
    rw [← norm_eq_mul_conj, ← GaussianInt.abs_natCast_norm z]
    exact_mod_cast hdiv
  exact (gaussian_prime hpr).dvd_mul.mp (h₁.trans h₂)

private theorem classify_semiprime {u v w : GaussianInt} (hu : (nn u).Prime) (hv : (nn v).Prime)
    (hn : nn w = nn u * nn v) : ¬ separates w u v := by
  have step : ∀ z : GaussianInt, nn z = nn u * nn v → u ∣ z →
      Associated z (u*v) ∨ Associated z (u*star v) := by
    intro z hz h
    obtain ⟨t, rfl⟩ := h
    rw [nn_mul] at hz
    have ht : nn t = nn v := by nlinarith only [hz,hu.pos]
    have ht' : (nn t).Prime := by rwa [ht]
    have hm : nn v ∣ nn t := by rw [ht]
    rcases gaussian_prime_factor hv hm with ht₁ | ht₂
    · exact Or.inl (Associated.mul_left _ ((gaussian_prime hv).associated_of_dvd (gaussian_prime ht') ht₁).symm)
    · have ht₃ : star v ∣ t := by simpa using star_dvd_star ht₂
      have hvs : (nn (star v)).Prime := by rwa [nn_star]
      exact Or.inr (Associated.mul_left _ ((gaussian_prime hvs).associated_of_dvd (gaussian_prime ht') ht₃).symm)
  have hd : nn u ∣ nn w := by rw [hn]; exact dvd_mul_right _ _
  intro h
  rcases gaussian_prime_factor hu hd with hw|hw
  · rcases step w hn hw with h₁|h₂
    · exact h.1 h₁
    · exact h.2.2.2 (by simpa only [star_mul,star_star,mul_comm (star v) u] using h₂)
  · rcases step (star w) (by rwa [nn_star]) hw with h₁|h₂
    · obtain ⟨e, he⟩ := h₁
      apply h.2.1
      refine ⟨star e, ?_⟩
      change w * star (e : GaussianInt) = star (u*v)
      simpa only [star_mul,star_star, mul_comm (star (e : GaussianInt)) w] using congrArg star he
    · obtain ⟨e, he⟩ := h₂
      apply h.2.2.1
      refine ⟨star e, ?_⟩
      change w * star (e : GaussianInt) = star u*v
      simpa only [star_mul,star_star,mul_comm v (star u),mul_comm (star (e : GaussianInt)) w] using congrArg star he

open OMA.S_oeis_a267297

private def pellGen : Pell.Solution₁ 2 := Pell.Solution₁.mk 3 2 (by norm_num)
private def baseUnit : Zsqrtd 2 := ⟨1,1⟩
private def A (n : ℕ) : ℤ := (baseUnit^n).re
private def B (n : ℕ) : ℤ := (baseUnit^n).im

private theorem fundamental : Pell.IsFundamental pellGen := by
  refine ⟨by norm_num [pellGen],by norm_num [pellGen],?_⟩
  intro b hb
  have h := b.prop
  change 3 ≤ b.x
  by_contra! hc
  have hx : b.x = 2 := by omega
  rw [hx] at h
  norm_num at h
  omega

private theorem AB_next (n : ℕ) :
    A (n+1) = A n+2*B n ∧ B (n+1) = A n+B n := by
  unfold A B
  constructor <;> rw [pow_succ] <;> simp [baseUnit, Zsqrtd.re_mul, Zsqrtd.im_mul]

private theorem AB_pos (n : ℕ) : 0 < A n ∧ 0 ≤ B n := by
  induction n with
  | zero => decide
  | succ n ih =>
    have h := AB_next n
    omega

private theorem B_pos {n : ℕ} (hn : 0 < n) : 0 < B n := by
  obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  have hn := AB_pos n
  have h := AB_next n
  change 0 < B (n+1)
  omega

private theorem AB_gap (n : ℕ) : (A n)^2-2*(B n)^2 = (-1 : ℤ)^n := by
  have h : (baseUnit ^ n).norm = (-1 : ℤ)^n := by
    change Zsqrtd.normMonoidHom (baseUnit ^ n) = _
    rw [map_pow]
    rfl
  simpa [Zsqrtd.norm_def,A,B,pow_two, mul_assoc] using h

private theorem AB_signed (n : ℕ) : (A n)^2-2*(B n)^2 = 1 ∨
    (A n)^2-2*(B n)^2 = -1 := by
  rw [AB_gap]
  rcases Nat.even_or_odd n with h|h
  · left
    exact h.neg_one_pow
  · right
    exact h.neg_one_pow

private theorem pell_power (n : ℕ) :
    (pellGen^n).x = (A n)^2+2*(B n)^2 ∧ (pellGen^n).y = 2*A n*B n := by
  have he : ((pellGen^n : Pell.Solution₁ 2) : Zsqrtd 2) = (baseUnit^n)^2 := by
    change ((pellGen : Zsqrtd 2)^n) = (baseUnit^n)^2
    rw [← pow_mul, mul_comm n 2, pow_mul]
    rfl
  constructor
  · have h := congrArg Zsqrtd.re he
    simp only [Pell.Solution₁.x,pow_two,Zsqrtd.re_mul] at *
    unfold A B
    linear_combination h
  · have h := congrArg Zsqrtd.im he
    simp only [Pell.Solution₁.y, pow_two, Zsqrtd.im_mul] at *
    unfold A B
    linear_combination h

private def squareTri (n : ℕ) : ℕ := (A n*B n).natAbs ^ 2

private theorem to_squareTri {N : ℕ} (h : sqTri N) : ∃ n, N = squareTri n := by
  obtain ⟨⟨s, hs⟩, k,hk⟩ := h
  change k*(k+1)/2 = N at hk
  have hh : k*(k+1) % 2 = 0 := by
    obtain h₀ | h₀ : k % 2 = 0 ∨ k % 2 = 1 := by omega
    · rw [Nat.mul_mod,h₀,zero_mul,Nat.zero_mod]
    · have h₁ : (k+1)%2 = 0 := by omega
      rw [Nat.mul_mod,h₁,mul_zero,Nat.zero_mod]
  have hk2 : k*(k+1)=2*N := by omega
  have hs' : (N:ℤ) = (s:ℤ)^2 := by exact_mod_cast (by simpa [pow_two] using hs : N = s^2)
  have hk' : (k:ℤ)*((k:ℤ)+1)=2*(N:ℤ) := by exact_mod_cast hk2
  let p : Pell.Solution₁ 2 := Pell.Solution₁.mk (2*k+1) (2*s) (by
    nlinarith only [hk',hs'])
  obtain ⟨n,hn⟩ := fundamental.eq_pow_of_nonneg (a:=p) (by simp [p]) (by simp [p])
  have hfound : 2*(s : ℤ) = 2*A n*B n := (congrArg Pell.Solution₁.y hn).trans (pell_power n).2
  have hs'' : s = (A n*B n).natAbs := by
    apply Int.ofNat.inj
    change (s:ℤ) = ((A n*B n).natAbs:ℤ)
    rw [Int.natAbs_of_nonneg (mul_nonneg (AB_pos n).1.le (AB_pos n).2)]
    nlinarith only [hfound]
  simpa [squareTri,hs''] using (show ∃ n, N = (A n * B n).natAbs ^ 2 from ⟨n,by simpa [hs'',pow_two] using hs⟩)

private theorem ab_grows {n : ℕ} (hn : 0 < n) :
    A n*B n < A (n+1)*B (n+1) := by
  have hp := AB_pos n
  have hb := B_pos hn
  obtain ⟨h₁,h₂⟩ := AB_next n
  rw [h₁,h₂]
  nlinarith only [sq_nonneg (A n),sq_pos_of_pos hp.1,sq_nonneg (B n),mul_nonneg hp.1.le hb.le]

private theorem squareTri_is_sqTri (n : ℕ) : sqTri (squareTri n) := by
  constructor
  · exact ⟨(A n*B n).natAbs, by simp [squareTri,pow_two]⟩
  let x := A n
  let y := B n
  have hcase : ∃ k : ℤ, 0 ≤ k ∧ k*(k+1) = 2*(x*y)^2 := by
    rcases AB_signed n with h|h
    · refine ⟨2*y^2,by positivity,?_⟩
      linear_combination -2*y^2*h
    · have hpos : 0 < y := by
        have hy : 0 ≤ y := (AB_pos n).2
        by_contra! hh
        have hz : y = 0 := by omega
        change x^2-2*y^2 = -1 at h
        rw [hz] at h
        nlinarith [sq_nonneg x]
      refine ⟨2*y^2-1,by nlinarith only [hpos,mul_nonneg hpos.le (by omega : 0 ≤ y-1)],?_⟩
      linear_combination -2*y^2*h
  obtain ⟨k,hk,hprod⟩ := hcase
  lift k to ℕ using hk
  use k
  have h : (k:ℤ)*((k:ℤ)+1) = 2*(squareTri n : ℤ) := by
    change (k:ℤ)*((k:ℤ)+1) = 2*(((A n*B n).natAbs : ℤ)^2)
    rw [Int.natCast_natAbs,sq_abs]
    exact hprod
  have h' : k*(k+1) = 2*squareTri n := by exact_mod_cast h
  unfold T
  omega

private def coords (z w : GaussianInt) : Prop :=
    (z.re.natAbs = w.re.natAbs ∧ z.im.natAbs = w.im.natAbs) ∨
    (z.re.natAbs = w.im.natAbs ∧ z.im.natAbs = w.re.natAbs)

private def rot : GaussianInt := ⟨0,1⟩
private theorem unit_rot : IsUnit rot := by
  apply (nn_eq_one _).1
  decide

private theorem neg_assoc (z : GaussianInt) : Associated (-z) z := by
  exact (show Associated z (-z) from ⟨-1,by simp⟩).symm

private theorem rot_assoc (z : GaussianInt) : Associated (rot*z) z := by
  obtain ⟨e,he⟩ := unit_rot
  exact (show Associated z (rot*z) from ⟨e,by rw [he,mul_comm]⟩).symm

private theorem coords_assoc {z w : GaussianInt} (h : coords z w) :
    Associated z w ∨ Associated z (star w) := by
  have same {x y : GaussianInt} (hr : x.re.natAbs = y.re.natAbs) (hi : x.im.natAbs = y.im.natAbs) :
      Associated x y ∨ Associated x (star y) := by
    rcases Int.natAbs_eq_natAbs_iff.mp hr with hr|hr <;>
      rcases Int.natAbs_eq_natAbs_iff.mp hi with hi|hi
    · left
      have hh := Zsqrtd.ext hr hi
      rw [hh]
    · right
      have hh : x = star y := by ext <;> simp [hr,hi]
      rw [hh]
    · right
      have hh : x = -star y := by ext <;> simp [hr,hi]
      rw [hh]
      exact neg_assoc _
    · left
      have hh : x = -y := by ext <;> simp [hr,hi]
      rw [hh]
      exact neg_assoc _
  rcases h with ⟨hr,hi⟩|⟨hr,hi⟩
  · exact same hr hi
  · have ht := same (y:=rot*w) (by simpa [rot,Zsqrtd.re_mul] using hr)
      (by simpa [rot,Zsqrtd.im_mul] using hi)
    rcases ht with h|h
    · exact Or.inl (h.trans (rot_assoc w))
    · right
      apply h.trans
      rw [star_mul]
      obtain ⟨e,he⟩ := unit_rot.star
      exact (show Associated (star w) (star w*star rot) from ⟨e,by rw [he]⟩).symm

private theorem assoc_coords {z w : GaussianInt} (h : Associated z w) : coords z w := by
  obtain ⟨e,rfl⟩ := h
  have hn : nn (e : GaussianInt) = 1 := (nn_eq_one _).2 e.isUnit
  have hm : (e : GaussianInt).re.natAbs*(e : GaussianInt).re.natAbs +
      (e : GaussianInt).im.natAbs*(e : GaussianInt).im.natAbs = 1 := by
    simpa only [nn,GaussianInt.natAbs_norm_eq] using hn
  have hor : (e : GaussianInt).re = 1 ∧ (e : GaussianInt).im = 0 ∨
      (e : GaussianInt).re = -1 ∧ (e : GaussianInt).im = 0 ∨
      (e : GaussianInt).re = 0 ∧ (e : GaussianInt).im = 1 ∨
      (e : GaussianInt).re = 0 ∧ (e : GaussianInt).im = -1 := by
    have hr : (e : GaussianInt).re.natAbs ≤ 1 := by nlinarith
    have hi : (e : GaussianInt).im.natAbs ≤ 1 := by nlinarith
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hr with hr|hr <;>
      rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hi with hi|hi <;>
      rw [hr,hi] at hm <;> norm_num at hm
    · have hz : (e : GaussianInt).re = 0 := Int.natAbs_eq_zero.mp hr
      rcases Int.natAbs_eq_natAbs_iff.mp (hi.trans Int.natAbs_one.symm) with t|t <;> simp [hz,t]
    · have hz : (e : GaussianInt).im = 0 := Int.natAbs_eq_zero.mp hi
      rcases Int.natAbs_eq_natAbs_iff.mp (hr.trans Int.natAbs_one.symm) with t|t <;> simp [hz,t]
  rcases hor with h|h|h|h <;>
    simp [coords,Zsqrtd.re_mul,Zsqrtd.im_mul,h.1,h.2]

private theorem separated_coords {z w : GaussianInt}
    (h₁ : ¬ Associated z w) (h₂ : ¬ Associated z (star w)) : ¬ coords z w := by
  intro h
  exact (coords_assoc h).elim h₁ h₂

private theorem same_under_star {z w : GaussianInt} : coords z (star w) ↔ coords z w := by
  simp [coords]

private theorem gaussian_factors (a b : ℤ) :
    let u : GaussianInt := ⟨a-b,b⟩
    let v : GaussianInt := ⟨a+b,b⟩
    (u*v).re = a^2-2*b^2 ∧ (u*v).im = 2*a*b ∧
    (star u*v).re = a^2 ∧ (star u*v).im = -2*b^2 := by
  dsimp [Zsqrtd.re_mul,Zsqrtd.im_mul]
  constructor
  · ring
  constructor
  · ring
  constructor <;> ring

private theorem nn_mk (a b : ℤ) : (nn (⟨a,b⟩ : GaussianInt) : ℤ) = a^2+b^2 := by
  rw [nn,GaussianInt.abs_natCast_norm]
  simp [Zsqrtd.norm_def,pow_two]

private theorem factors_coprime {a b : ℤ}
    (h : a^2-2*b^2 = 1 ∨ a^2-2*b^2 = -1) :
    (nn (⟨a-b,b⟩ : GaussianInt)).Coprime (nn (⟨a+b,b⟩ : GaussianInt)) := by
  by_contra hnc
  obtain ⟨p,hp,hl,hr⟩ := Nat.Prime.not_coprime_iff_dvd.mp hnc
  have : Fact p.Prime := ⟨hp⟩
  let x : ZMod p := a
  let y : ZMod p := b
  have cast_norm (c d : ℤ) : ((nn (⟨c,d⟩ : GaussianInt) : ℕ) : ZMod p) =
      (c : ZMod p)^2 + (d : ZMod p)^2 := by
    simpa only [Int.cast_natCast,Int.cast_add,Int.cast_pow] using congrArg (fun u:ℤ => (u : ZMod p)) (nn_mk c d)
  have e₁ : (x-y)^2+y^2=0 := by
    have h₁ := (ZMod.natCast_eq_zero_iff _ _).2 hl
    rw [cast_norm] at h₁
    simpa [x,y] using h₁
  have e₂ : (x+y)^2+y^2=0 := by
    have h₂ := (ZMod.natCast_eq_zero_iff _ _).2 hr
    rw [cast_norm] at h₂
    simpa [x,y] using h₂
  have hq : x^2 - 2*y^2 = 1 ∨ x^2 - 2*y^2 = -1 := by
    rcases h with h|h
    · left
      simpa [x,y] using congrArg (fun u:ℤ => (u : ZMod p)) h
    · right
      simpa [x,y] using congrArg (fun u:ℤ => (u : ZMod p)) h
  have hzero : (2 : ZMod p) * (x*y) = 0 ∨ (2 : ZMod p) = 0 := by
    have h₀ : (2 : ZMod p) * (2 * (x*y)) = 0 := by linear_combination e₂ - e₁
    rcases mul_eq_zero.mp h₀ with h₀|h₀
    · exact Or.inr h₀
    · exact Or.inl h₀
  have htwo : (2 : ZMod p) ≠ 0 := by
    intro ht
    have hs : x^2 = 0 := by linear_combination e₁ + ht * (x*y-y^2)
    rw [ht,zero_mul,sub_zero,hs] at hq
    exact hq.elim (by simp) (by simp)
  have hxy : x=0 ∨ y=0 := by
    exact mul_eq_zero.mp ((mul_eq_zero.mp (hzero.resolve_right htwo)).resolve_left htwo)
  rcases hxy with hx|hy
  · rw [hx,zero_add] at e₂
    have hy : y=0 := by
      have hh : (2 : ZMod p)*y^2=0 := by linear_combination e₂
      exact (pow_eq_zero_iff (by decide : 2 ≠ 0)).mp ((mul_eq_zero.mp hh).resolve_left htwo)
    simp [hx,hy] at hq
  · rw [hy,add_zero,zero_pow (by decide : 2 ≠ 0),add_zero] at e₂
    have hx : x=0 := (pow_eq_zero_iff (by decide : 2 ≠ 0)).mp e₂
    simp [hx,hy] at hq

private theorem square_ne_next {x m : ℕ} (hm : 0 < m) : x^2 ≠ m^2+1 := by
  intro h
  have hx : m < x := by
    by_contra! hh
    have := Nat.pow_le_pow_left hh 2
    omega
  have hx' := Nat.pow_le_pow_left (by omega : m+1 ≤ x) 2
  nlinarith

private theorem abs_square {x : ℤ} : (x.natAbs : ℤ)^2 = x^2 := by
  rw [Int.natCast_natAbs,sq_abs]

private theorem coordinate_witness {s : ℕ} (w : GaussianInt)
    (hw : nn w = (2*s)^2+1)
    (hm : 1 < min w.re.natAbs w.im.natAbs)
    (hg : 1 < max w.re.natAbs w.im.natAbs - min w.re.natAbs w.im.natAbs) :
    ∃ i j : ℕ, 1 ≤ i ∧ 1 ≤ j ∧ i+1 ≠ j ∧ j+1 ≠ i ∧ T i+T j=s^2 := by
  let x := max w.re.natAbs w.im.natAbs
  let y := min w.re.natAbs w.im.natAbs
  have hn : x^2+y^2=(2*s)^2+1 := by
    rw [← hw,nn,GaussianInt.natAbs_norm_eq]
    unfold x y
    rcases le_total w.re.natAbs w.im.natAbs with h|h
    · rw [max_eq_right h,min_eq_left h]
      ring
    · rw [max_eq_left h,min_eq_right h]
      ring
  have hx : y ≤ x := min_le_max
  change 1 < y at hm
  change 1 < x-y at hg
  have ho : (x+y)%2 = 1 ∧ (x-y)%2 = 1 := by
    have hmod := congrArg (fun n : ℕ => (n : ZMod 2)) hn
    push_cast at hmod
    have htwo : (2 : ZMod 2)=0 := by decide
    rw [htwo,zero_mul,zero_pow (by decide : 2 ≠ 0),zero_add] at hmod
    have hsquares : ∀ t : ZMod 2, t^2 = t := by decide
    rw [hsquares,hsquares] at hmod
    have he := (ZMod.natCast_eq_natCast_iff' (x+y) 1 2).mp (by simpa only [Nat.cast_add,Nat.cast_one] using hmod)
    exact ⟨he, by omega⟩
  let i := (x+y)/2
  let j := (x-y)/2
  have hi : 2*i+1=x+y := by dsimp [i]; omega
  have hj : 2*j+1=x-y := by dsimp [j]; omega
  have hti : 2*T i = i*(i+1) := by
    have h : (i*(i+1))%2=0 := by
      obtain hp | hp : i%2=0 ∨ i%2=1 := by omega
      · rw [Nat.mul_mod,hp,zero_mul,Nat.zero_mod]
      · have hq : (i+1)%2=0 := by omega
        rw [Nat.mul_mod,hq,mul_zero,Nat.zero_mod]
    unfold T
    omega
  have htj : 2*T j = j*(j+1) := by
    have h : (j*(j+1))%2=0 := by
      obtain hp | hp : j%2=0 ∨ j%2=1 := by omega
      · rw [Nat.mul_mod,hp,zero_mul,Nat.zero_mod]
      · have hq : (j+1)%2=0 := by omega
        rw [Nat.mul_mod,hq,mul_zero,Nat.zero_mod]
    unfold T
    omega
  have h₁ : x = i+j+1 := by omega
  have h₂ : i = j+y := by omega
  refine ⟨i,j,by omega,by omega,by omega,by omega,?_⟩
  zify at hn h₁ h₂ hti htj ⊢
  have hResult : (4:ℤ)*((T i:ℤ)+T j-(s:ℤ)^2)=0 := by
    linear_combination hn - ((x:ℤ)+i+j+1)*h₁ + ((y:ℤ)+i-j)*h₂ + 2*hti + 2*htj
  omega

private def short (z : GaussianInt) : ℕ := min z.re.natAbs z.im.natAbs
private def long (z : GaussianInt) : ℕ := max z.re.natAbs z.im.natAbs

private theorem norm_sorted (z : GaussianInt) : nn z = (short z)^2+(long z)^2 := by
  rw [nn,GaussianInt.natAbs_norm_eq]
  unfold short long
  rcases le_total z.re.natAbs z.im.natAbs with h|h
  · rw [min_eq_left h,max_eq_right h]
    ring
  · rw [min_eq_right h,max_eq_left h]
    ring

private theorem sorted_iff {z w : GaussianInt} :
    coords z w ↔ short z=short w ∧ long z=long w := by
  constructor
  · rintro (⟨hr,hi⟩|⟨hr,hi⟩)
    · simp [short,long,hr,hi]
    · simp [short,long,hr,hi,min_comm,max_comm]
  · rintro ⟨hm,hl⟩
    unfold short at hm
    unfold long at hl
    rcases le_total z.re.natAbs z.im.natAbs with hz|hz <;>
      rcases le_total w.re.natAbs w.im.natAbs with hw|hw
    · rw [min_eq_left hz,min_eq_left hw] at hm
      rw [max_eq_right hz,max_eq_right hw] at hl
      exact Or.inl ⟨hm,hl⟩
    · rw [min_eq_left hz,min_eq_right hw] at hm
      rw [max_eq_right hz,max_eq_left hw] at hl
      exact Or.inr ⟨hm,hl⟩
    · rw [min_eq_right hz,min_eq_left hw] at hm
      rw [max_eq_left hz,max_eq_right hw] at hl
      exact Or.inr ⟨hl,hm⟩
    · rw [min_eq_right hz,min_eq_right hw] at hm
      rw [max_eq_left hz,max_eq_left hw] at hl
      exact Or.inl ⟨hl,hm⟩

private theorem coords_of_min {z w : GaussianInt} (hn : nn z=nn w) (hm : short z=short w) :
    coords z w := by
  rw [norm_sorted z,norm_sorted w,hm] at hn
  have he : (long z)^2 = (long w)^2 := by omega
  exact sorted_iff.mpr ⟨hm,Nat.pow_left_injective (by decide : 2 ≠ 0) he⟩

private theorem coords_of_gap_one {z w : GaussianInt} (hn : nn z=nn w)
    (hz : long z - short z=1) (hw : long w-short w=1) : coords z w := by
  have hz' : long z = short z+1 := by unfold short long at *; omega
  have hw' : long w = short w+1 := by unfold short long at *; omega
  have ht : StrictMono fun t : ℕ => t^2+(t+1)^2 := by
    intro a b hab
    change a^2+(a+1)^2 < b^2+(b+1)^2
    have h₁ := Nat.pow_lt_pow_left hab (by decide : 2 ≠ 0)
    have h₂ := Nat.pow_lt_pow_left (Nat.add_lt_add_right hab 1) (by decide : 2 ≠ 0)
    omega
  rw [norm_sorted z,norm_sorted w,hz',hw'] at hn
  have hi : short z = short w := ht.injective hn
  exact sorted_iff.mpr ⟨hi,by rw [hz',hw',hi]⟩

private theorem gap_of_signed {x y : ℤ} (hx : 0 ≤ x) (hy : 0 ≤ y)
    (h : x-y=1 ∨ x-y = -1) :
    max x.natAbs y.natAbs - min x.natAbs y.natAbs = 1 := by
  have hc₁ := Int.natAbs_of_nonneg hx
  have hc₂ := Int.natAbs_of_nonneg hy
  rcases h with h|h
  · have he : y.natAbs + 1 = x.natAbs := by omega
    rw [max_eq_left (by omega),min_eq_right (by omega)]
    omega
  · have he : x.natAbs + 1 = y.natAbs := by omega
    rw [max_eq_right (by omega),min_eq_left (by omega)]
    omega

private theorem nontrivial_of_separation {s : ℕ} {u v w : GaussianInt}
    (hs : 0 < s) (hn : nn w = (2*s)^2+1) (hn' : nn (u*v)=(2*s)^2+1)
    (hm : short (u*v)=1) (hg : long (star u*v)-short (star u*v)=1)
    (hsep : separates w u v) : ∃ i j : ℕ, 1 ≤ i ∧ 1 ≤ j ∧ i+1 ≠ j ∧ j+1 ≠ i ∧
      T i+T j=s^2 := by
  have h₁ : ¬ coords w (u*v) := separated_coords hsep.1 hsep.2.1
  have h₂ : ¬ coords w (star u*v) := separated_coords hsep.2.2.1 hsep.2.2.2
  have hshort : 1 < short w := by
    by_contra! hc
    obtain h|h := Nat.le_one_iff_eq_zero_or_eq_one.mp hc
    · have hn'' := norm_sorted w
      rw [hn,h,zero_pow (by decide : 2≠0),zero_add] at hn''
      exact square_ne_next (by omega : 0<2*s) hn''.symm
    · exact h₁ (coords_of_min (hn.trans hn'.symm) (h.trans hm.symm))
  have hd : 1 < long w-short w := by
    by_contra! hc
    obtain h|h := Nat.le_one_iff_eq_zero_or_eq_one.mp hc
    · have he : long w=short w := by unfold short long at *; omega
      rw [norm_sorted w,he] at hn
      have h₂ := congrArg (fun n : ℕ => (n : ZMod 2)) hn
      push_cast at h₂
      have ht : (2 : ZMod 2)=0 := by decide
      rw [← two_mul,ht,zero_mul,zero_mul,zero_pow (by decide : 2 ≠ 0),zero_add] at h₂
      exact zero_ne_one h₂
    · exact h₂ (coords_of_gap_one (by simpa only [nn_mul,nn_star] using hn.trans hn'.symm) h hg)
  exact coordinate_witness w hn hshort hd

private def leftFactor (n : ℕ) : GaussianInt := ⟨A n-B n,B n⟩
private def rightFactor (n : ℕ) : GaussianInt := ⟨A n+B n,B n⟩
private def root (n : ℕ) : ℕ := (A n*B n).natAbs

private theorem root_pos {n : ℕ} (hn : 0 < n) : 0 < root n := by
  unfold root
  exact Int.natAbs_pos.mpr (mul_pos (AB_pos n).1 (B_pos hn)).ne'

private theorem factor_data {n : ℕ} (hn : 0<n) :
    let u := leftFactor n
    let v := rightFactor n
    ((u*v).re=1 ∨ (u*v).re = -1) ∧ Even (u*v).im ∧
      nn (u*v)=(2*root n)^2+1 ∧ short (u*v)=1 ∧
      long (star u*v)-short (star u*v)=1 := by
  dsimp only
  obtain ⟨h₁,h₂,h₃,h₄⟩ := gaussian_factors (A n) (B n)
  change (leftFactor n*rightFactor n).re = _ at h₁
  change (leftFactor n*rightFactor n).im = _ at h₂
  change (star (leftFactor n)*rightFactor n).re = _ at h₃
  change (star (leftFactor n)*rightFactor n).im = _ at h₄
  have hre : (leftFactor n*rightFactor n).re=1 ∨
      (leftFactor n*rightFactor n).re = -1 := by simpa only [h₁] using AB_signed n
  have hre' : (leftFactor n*rightFactor n).re.natAbs = 1 := by
    rcases hre with h|h <;> simp [h]
  have him' : (leftFactor n*rightFactor n).im.natAbs = 2*root n := by
    rw [h₂,show 2*A n*B n=2*(A n*B n) by ring,Int.natAbs_mul]
    rfl
  have hnorm : nn (leftFactor n*rightFactor n)=(2*root n)^2+1 := by
    rw [nn,GaussianInt.natAbs_norm_eq,hre',him']
    ring
  refine ⟨hre,⟨A n*B n,by rw [h₂]; ring⟩,hnorm,?_,?_⟩
  · unfold short
    rw [hre',him',min_eq_left]
    have hp := root_pos hn
    omega
  · unfold long short
    rw [h₃,h₄,show -2*B n^2 = -(2*B n^2) by ring,Int.natAbs_neg]
    exact gap_of_signed (sq_nonneg _) (by positivity) (AB_signed n)

private theorem factor_large {n : ℕ} (hn : 2≤n) :
    1 < nn (leftFactor n) ∧ 1 < nn (rightFactor n) := by
  have hb : 2 ≤ B n := by
    obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le hn
    induction m with
    | zero => decide
    | succ m ih =>
      have h := AB_next (2+m)
      have hp := AB_pos (2+m)
      rw [show 2+m.succ=2+m+1 by omega]
      omega
  have h₁ := nn_mk (A n-B n) (B n)
  have h₂ := nn_mk (A n+B n) (B n)
  change (nn (leftFactor n):ℤ) = _ at h₁
  change (nn (rightFactor n):ℤ) = _ at h₂
  constructor
  · exact_mod_cast (show (1:ℤ) < nn (leftFactor n) by nlinarith [sq_nonneg (A n-B n)])
  · exact_mod_cast (show (1:ℤ) < nn (rightFactor n) by nlinarith [sq_nonneg (A n+B n)])

private theorem twice_triangle (i : ℕ) : 2*T i = i*(i+1) := by
  have h : (i*(i+1))%2=0 := by
    obtain hp | hp : i%2=0 ∨ i%2=1 := by omega
    · rw [Nat.mul_mod,hp,zero_mul,Nat.zero_mod]
    · have hq : (i+1)%2=0 := by omega
      rw [Nat.mul_mod,hq,mul_zero,Nat.zero_mod]
  unfold T
  omega

private theorem separation_of_triangle {s i j : ℕ} {u v : GaussianInt}
    (hs : 0 < s) (hi : 1 ≤ i) (hj : 1 ≤ j) (hij : i + 1 ≠ j) (hji : j + 1 ≠ i)
    (htri : T i + T j = s^2) (hmin : short (u*v)=1)
    (hgap : long (star u*v)-short (star u*v)=1) :
    ∃ w : GaussianInt, nn w=(2*s)^2+1 ∧ separates w u v := by
  let w : GaussianInt := ⟨(i:ℤ)+j+1,(i:ℤ)-j⟩
  have hw : nn w=(2*s)^2+1 := by
    have he : (nn w:ℤ) = ((i:ℤ)+j+1)^2+((i:ℤ)-j)^2 := nn_mk _ _
    have hit := twice_triangle i
    have hjt := twice_triangle j
    zify at hit hjt htri ⊢
    linear_combination he + 4*htri - 2*hit - 2*hjt
  have hne : i≠j := by
    intro he
    subst j
    have he : ((i:ℤ)+i+1).natAbs = i+i+1 := by
      rw [← (by push_cast; rfl : ((i+i+1:ℕ):ℤ) = (i:ℤ)+i+1), Int.natAbs_natCast]
    have hn' : (i+i+1)^2 = (2*s)^2+1 := by
      simpa [nn,w,GaussianInt.natAbs_norm_eq,pow_two,he] using hw
    exact square_ne_next (by omega : 0<2*s) hn'
  have hshort : 1<short w := by
    unfold short
    have h₁ : 1 < w.re.natAbs := by
      change 1 < ((i:ℤ)+j+1).natAbs
      omega
    have h₂ : 1 < w.im.natAbs := by
      change 1 < ((i:ℤ)-j).natAbs
      omega
    omega
  have hgap' : 1<long w-short w := by
    unfold long short
    change 1 < max ((i:ℤ)+j+1).natAbs ((i:ℤ)-j).natAbs -
      min ((i:ℤ)+j+1).natAbs ((i:ℤ)-j).natAbs
    omega
  have h₁ : ¬ coords w (u*v) := fun h => by
    have ht := (sorted_iff.mp h).1
    omega
  have h₂ : ¬ coords w (star u*v) := fun h => by
    obtain ⟨hm,hl⟩ := sorted_iff.mp h
    omega
  exact ⟨w,hw,fun h => h₁ (assoc_coords h),
    fun h => h₁ (same_under_star.mp (assoc_coords h)),
    fun h => h₂ (assoc_coords h),fun h => h₂ (same_under_star.mp (assoc_coords h))⟩

private theorem classified {n : ℕ} (hn : 2≤n) :
    P (squareTri n) ↔ ¬ ((nn (leftFactor n)).Prime ∧ (nn (rightFactor n)).Prime) := by
  let u := leftFactor n
  let v := rightFactor n
  let s := root n
  obtain ⟨hre,him,hnorm,hmin,hgap⟩ := factor_data (by omega : 0<n)
  change (u*v).re=1 ∨ (u*v).re = -1 at hre
  change Even (u*v).im at him
  change nn (u*v)=(2*s)^2+1 at hnorm
  have hs : 0<s := root_pos (by omega)
  have hc : (nn u).Coprime (nn v) := factors_coprime (AB_signed n)
  obtain ⟨hu,hv⟩ := factor_large hn
  change 1 < nn u at hu
  change 1 < nn v at hv
  constructor
  · rintro ⟨_, i,j,hi,hj,hij,hji,ht⟩ ⟨huP,hvP⟩
    obtain ⟨w,hw,hsep⟩ := separation_of_triangle hs hi hj hij hji ht hmin hgap
    have hnorms : nn w=nn u*nn v := by rw [hw,← hnorm,nn_mul]
    exact classify_semiprime huP hvP hnorms hsep
  · intro hnot
    have hw : ∃ w : GaussianInt, nn w=(2*s)^2+1 ∧ separates w u v := by
      by_cases hP : (nn u).Prime
      · have hnP : ¬ (nn v).Prime := fun h => hnot ⟨hP,h⟩
        have hd : nn v ∣ (2*s)^2+1 := by rw [← hnorm,nn_mul]; exact dvd_mul_left _ _
        obtain ⟨a,b,he,h₁,h₂⟩ := norm_split hd hv hnP
        have hr : (u*(a*b)).re=1 ∨ (u*(a*b)).re = -1 := by simpa only [← he] using hre
        have hi : Even (u*(a*b)).im := by simpa only [← he] using him
        obtain ⟨w,hw,hsep⟩ := separate_when_split
          (fun h => by have hh := (nn_eq_one u).2 h; omega) h₁ h₂ hr hi (by rwa [← he])
        exact ⟨w,by simpa only [← he,hnorm] using hw,by simpa only [← he] using hsep⟩
      · have hd : nn u ∣ (2*s)^2+1 := by rw [← hnorm,nn_mul]; exact dvd_mul_right _ _
        obtain ⟨a,b,he,h₁,h₂⟩ := norm_split hd hu hP
        have hr : (v*(a*b)).re=1 ∨ (v*(a*b)).re = -1 := by simpa only [← he,mul_comm v u] using hre
        have hi : Even (v*(a*b)).im := by simpa only [← he,mul_comm v u] using him
        obtain ⟨w,hw,hsep⟩ := separate_when_split
          (fun h => by have hh := (nn_eq_one v).2 h; omega) h₁ h₂ hr hi (by simpa only [← he] using hc.symm)
        have hsep' : separates w v u := by simpa only [← he] using hsep
        exact ⟨w,by simpa only [← he,mul_comm v u,hnorm] using hw,separation_symm hsep'⟩
    obtain ⟨w,hn',hsep⟩ := hw
    exact ⟨squareTri_is_sqTri n,nontrivial_of_separation hs hn' hnorm hmin hgap hsep⟩

private theorem classified_small (n : ℕ) (hn : n<7) :
    P (squareTri n) ↔ n ≥ 3 ∧ n ≠ 6 := by
  have hnone (N : ℕ) (hN : N≤1) : ¬ P N := by
    rintro ⟨_,i,j,hi,hj,_,_,ht⟩
    have h₁ := twice_triangle i
    have h₂ := twice_triangle j
    have h₃ := Nat.mul_le_mul hi (by omega : 2 ≤ i+1)
    have h₄ := Nat.mul_le_mul hj (by omega : 2 ≤ j+1)
    omega
  interval_cases n
  · exact iff_of_false (hnone _ (by decide)) (by decide)
  · exact iff_of_false (hnone _ (by decide)) (by decide)
  · have h₁ : nn (leftFactor 2)=5 := by decide
    have h₂ : nn (rightFactor 2)=29 := by decide
    have he := classified (n:=2) (by decide)
    rw [h₁,h₂] at he
    exact iff_of_false (fun hp => (he.mp hp) ⟨by norm_num,by norm_num⟩) (by decide)
  · have h₁ : nn (rightFactor 3)=169 := by decide
    exact iff_of_true ((classified (n:=3) (by decide)).2 (by
      intro h; rw [h₁] at h; norm_num at h)) (by decide)
  · have h₁ : nn (leftFactor 4)=169 := by decide
    exact iff_of_true ((classified (n:=4) (by decide)).2 (by
      intro h; rw [h₁] at h; norm_num at h)) (by decide)
  · have h₁ : nn (leftFactor 5)=985 := by decide
    exact iff_of_true ((classified (n:=5) (by decide)).2 (by
      intro h; rw [h₁] at h; norm_num at h)) (by decide)
  · have h₆ := classified (n:=6) (by decide)
    exact h₆.trans (iff_of_false (by
      intro h
      have h₁ : nn (leftFactor 6)=5741 := by decide
      have h₂ : nn (rightFactor 6)=33461 := by decide
      exact h ⟨show (nn (leftFactor 6)).Prime by rw [h₁]; norm_num,
        show (nn (rightFactor 6)).Prime by rw [h₂]; norm_num⟩) (by decide))

/-- The standard Pell numbers are the coefficients of √2 in powers of 1+√2. -/
private def pellNumber (n : ℕ) : ℕ := (B n).natAbs

private theorem right_pell (n : ℕ) : nn (rightFactor n) = pellNumber (2*n+1) := by
  have hb : B (2*n+1) = (A n+B n)^2+B n^2 := by
    unfold A B
    rw [pow_succ,show 2*n=n*2 by omega,pow_mul,pow_two]
    simp only [Zsqrtd.im_mul,Zsqrtd.re_mul,baseUnit]
    ring
  unfold pellNumber
  rw [hb]
  have h := nn_mk (A n+B n) (B n)
  change (nn (rightFactor n) : ℤ) = _ at h
  simpa using congrArg Int.natAbs h

private theorem left_pell {n : ℕ} (hn : 0 < n) : nn (leftFactor n) = pellNumber (2*n-1) := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  obtain ⟨ha,hb⟩ := AB_next k
  have he : nn (leftFactor (k+1)) = nn (rightFactor k) := by
    apply Int.ofNat.inj
    change (nn (leftFactor (k+1)) : ℤ) = (nn (rightFactor k) : ℤ)
    have h₁ := nn_mk (A (k+1)-B (k+1)) (B (k+1))
    have h₂ := nn_mk (A k+B k) (B k)
    change (nn (leftFactor (k+1)):ℤ) = _ at h₁
    change (nn (rightFactor k):ℤ) = _ at h₂
    rw [h₁,h₂,ha,hb]
    ring
  rw [he,right_pell]
  congr 1

private theorem squareTri_cast (n : ℕ) : (squareTri n : ℤ) = (A n*B n)^2 := by
  unfold squareTri
  push_cast
  exact sq_abs _

private theorem squareTri_recur (n : ℕ) :
    (squareTri (n+2) : ℤ)-34*(squareTri (n+1) : ℤ)+(squareTri n : ℤ)=2 := by
  simp only [squareTri_cast, show n+2=n+1+1 by omega]
  obtain ⟨ha,hb⟩ := AB_next n
  obtain ⟨ha',hb'⟩ := AB_next (n+1)
  rw [ha',hb',ha,hb]
  rcases AB_signed n with h|h
  · linear_combination 2*(A n^2-2*B n^2+1)*h
  · linear_combination 2*(A n^2-2*B n^2-1)*h

private def selectIndex (n : ℕ) : ℕ := if n < 3 then n+3 else n+4

private theorem select_strict : StrictMono selectIndex := by
  intro n m h
  unfold selectIndex
  split <;> split <;> omega

private theorem select_range (k : ℕ) : k ∈ Set.range selectIndex ↔ k ≥ 3 ∧ k ≠ 6 := by
  constructor
  · rintro ⟨n,rfl⟩
    unfold selectIndex
    split <;> omega
  · rintro ⟨h,h'⟩
    by_cases h₆ : k<6
    · exact ⟨k-3,by simp [selectIndex,show k-3<3 by omega]; omega⟩
    · exact ⟨k-4,by simp [selectIndex,show ¬k-4<3 by omega]; omega⟩

private theorem strict_squareTri : StrictMono squareTri := by
  apply strictMono_nat_of_lt_succ
  intro n
  by_cases hn : n=0
  · subst n
    decide
  · have h := ab_grows (by omega : 0 < n)
    have h₁ := mul_nonneg (AB_pos n).1.le (AB_pos n).2
    have h₂ := mul_nonneg (AB_pos (n+1)).1.le (AB_pos (n+1)).2
    have h' : (A n*B n).natAbs < (A (n+1)*B (n+1)).natAbs := by
      zify
      simpa only [abs_of_nonneg h₁,abs_of_nonneg h₂] using h
    exact Nat.pow_lt_pow_left h' (by decide)

private theorem indexed (hp : ∀ k, P k ↔ k ∈ Set.range (squareTri ∘ selectIndex)) (n : ℕ) :
    a (n+1) = squareTri (selectIndex n) := by
  have hmono := strict_squareTri.comp select_strict
  have scope : ∀ k, P k → k ∈ Set.range (squareTri ∘ selectIndex) := fun _ => (hp _).mp
  have hall : (fun k => P ((squareTri ∘ selectIndex) k)) = fun _ => True := by
    funext k
    exact propext (iff_true_intro ((hp _).mpr ⟨k,rfl⟩))
  have hi : (Set.ofPred P).Infinite :=
    (Set.infinite_range_of_injective hmono.injective).mono (fun _ hk => (hp _).mpr hk)
  change Nat.nth P n = _
  symm
  have he := Nat.nth_comp_of_strictMono (n:=n) hmono scope (fun h => (hi h).elim)
  change (squareTri ∘ selectIndex) (Nat.nth (fun k => P ((squareTri ∘ selectIndex) k)) n) = _ at he
  rwa [hall,Nat.nth_true] at he

private theorem recurrence (hp : ∀ k, P k ↔ k ∈ Set.range (squareTri ∘ selectIndex)) (n : ℕ)
    (hn : 6 < n) : (a n : ℤ) = 35*a (n-1)-35*a (n-2)+a (n-3) := by
  have h (j : ℕ) (hj : 4 ≤ j) : a j = squareTri (j+3) := by
    rw [show j=(j-1)+1 by omega, indexed hp]
    simp [selectIndex,show ¬j-1<3 by omega]
  rw [h n (by omega),h (n-1) (by omega),h (n-2) (by omega),h (n-3) (by omega)]
  have h₀ := squareTri_recur n
  have h₁ := squareTri_recur (n+1)
  rw [show n-1+3=n+2 by omega,show n-2+3=n+1 by omega,show n-3+3=n by omega]
  linear_combination h₁ - h₀

open PowerSeries in
private theorem generating (hp : ∀ k, P k ↔ k ∈ Set.range (squareTri ∘ selectIndex)) :
    (PowerSeries.mk fun n => if n = 0 then (0 : ℚ) else (a n : ℚ)) * ((1 - X) * (1 - 34 * X + X ^ 2)) =
      X * (1225 - 1259 * X + 36 * X ^ 2 + 1583407981 * X ^ 3 - 1630019160 * X ^ 4 +
        46611179 * X ^ 5) := by
  let f : PowerSeries ℚ := PowerSeries.mk fun n => if n=0 then 0 else (a n : ℚ)
  change f * _ = _
  have hd : (1-X)*(1-34*X+X^2) = (1-C (35:ℚ)*X^1+C (35:ℚ)*X^2-X^3) := by
    simp only [map_ofNat, pow_one]
    ring
  have hnum : X*(1225-1259*X+36*X^2+1583407981*X^3-1630019160*X^4+46611179*X^5) =
      C (1225:ℚ)*X^1-C (1259:ℚ)*X^2+C (36:ℚ)*X^3+C (1583407981:ℚ)*X^4-
        C (1630019160:ℚ)*X^5+C (46611179:ℚ)*X^6 := by
    simp only [map_ofNat,pow_one]
    ring
  rw [hd,hnum]
  apply PowerSeries.ext
  intro n
  simp only [mul_sub,mul_add,mul_one,← mul_assoc,map_add,map_sub,coeff_mul_X_pow',
    coeff_mul_C]
  by_cases hn : n≤6
  · have h1 : a 1 = 1225 := (indexed hp 0).trans (by decide)
    have h2 : a 2 = 41616 := (indexed hp 1).trans (by decide)
    have h3 : a 3 = 1413721 := (indexed hp 2).trans (by decide)
    have h4 : a 4 = 1631432881 := (indexed hp 3).trans (by decide)
    have h5 : a 5 = 55420693056 := (indexed hp 4).trans (by decide)
    have h6 : a 6 = 1882672131025 := (indexed hp 5).trans (by decide)
    interval_cases n <;> norm_num [f,coeff_mk,h1,h2,h3,h4,h5,h6]
  · have hn' : 6<n := by omega
    have h := recurrence hp n hn'
    have hRat : (a n:ℚ) = 35 * (a (n-1):ℚ)-35*(a (n-2):ℚ)+(a (n-3):ℚ) := by exact_mod_cast h
    norm_num [f,coeff_mk,coeff_C,show 1≤n by omega,show 2≤n by omega,show 3≤n by omega,show 4≤n by omega,show 5≤n by omega,show 6≤n by omega,
      show n≠0 by omega,show n≠1 by omega,show n≠2 by omega,show n≠3 by omega,
      show n≠4 by omega,show n≠5 by omega,show n≠6 by omega,
      show n-1≠0 by omega,show n-2≠0 by omega,show n-3≠0 by omega,show n-4≠0 by omega,show n-5≠0 by omega,show n-6≠0 by omega]
    linarith only [hRat]

/-- Consecutive odd-index Pell numbers are not both prime at even indices n ≥ 7. -/
def H1 : Prop := ∀ n : ℕ, 7 ≤ n → Even n →
  ¬ ((pellNumber (2*n-1)).Prime ∧ (pellNumber (2*n+1)).Prime)

/-- Consecutive odd-index Pell numbers are not both prime at odd indices n ≥ 7. -/
def H2 : Prop := ∀ n : ℕ, 7 ≤ n → Odd n →
  ¬ ((pellNumber (2*n-1)).Prime ∧ (pellNumber (2*n+1)).Prime)

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a267297.main := by
  intro h1 h2
  have exact_support (n : ℕ) : P (squareTri n) ↔ n≥3 ∧ n≠6 := by
    by_cases hn : n<7
    · exact classified_small n hn
    · have h7 : 7≤n := by omega
      have hc : ¬ ((pellNumber (2*n-1)).Prime ∧ (pellNumber (2*n+1)).Prime) := by
        exact (Nat.even_or_odd n).elim (h1 n h7) (h2 n h7)
      have ht := (classified (n:=n) (by omega)).mpr (by rwa [left_pell (by omega),right_pell])
      exact iff_of_true ht ⟨by omega,by omega⟩
  have prior (k : ℕ) : P k ↔ k ∈ Set.range (squareTri ∘ selectIndex) := by
    constructor
    · intro hp
      obtain ⟨n,rfl⟩ := to_squareTri hp.1
      obtain ⟨m,hm⟩ := (select_range n).2 ((exact_support n).1 hp)
      exact ⟨m,by simp [Function.comp_apply,hm]⟩
    · rintro ⟨m,rfl⟩
      exact (exact_support _).2 ((select_range _).1 ⟨m,rfl⟩)
  refine ⟨?_,recurrence prior,generating prior⟩
  intro k
  by_cases hk : sqTri k
  · obtain ⟨n,rfl⟩ := to_squareTri hk
    rw [exact_support n]
    simp only [hk,true_and]
    have h0 : squareTri 0 = 0 := by decide
    have h1 : squareTri 1 = 1 := by decide
    have h2 : squareTri 2 = 36 := by decide
    have h6 : squareTri 6 = 48024900 := by decide
    rw [← h0, ← h1, ← h2, ← h6]
    simp only [Finset.mem_insert,Finset.mem_singleton,strict_squareTri.injective.eq_iff]
    omega
  · exact iff_of_false (fun h => hk h.1) (fun h => hk h.1)

end OMA.R_oeis_a267297_R1
