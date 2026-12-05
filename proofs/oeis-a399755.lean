import OMAStatements.S_oeis_a399755

/-!
# A399755: more than one solution class iff A399491(k) < 4k^3 + 3k

Source of the Lean proof: the-omega-institute/trureturing, file
D5/S3/ArithUnits/PellClassSuccessor.lean at commit 2f6852af52bff80c0ef75470fe248a9cc2b8e2b6.
Copyright the trureturing contributors. Used and adapted under the Apache License, Version 2.0
(http://www.apache.org/licenses/LICENSE-2.0). The first Left to Solve adaptation was by
@marcusbuffett. This version uses the project definitions directly and shares one norm
identity between the forward and inverse unit actions.
-/

open OMA.S_oeis_a399755

theorem OMA.solution : type_of% @OMA.S_oeis_a399755.main := by
  intro k hk
  classical
  let K : ℤ := k
  let D : ℤ := K^2 + 1
  let A : ℤ := 2*K^2 + 1
  let B : ℤ := 4*K^3 + 3*K
  have hK : 0 < K := by dsimp [K]; exact_mod_cast hk
  have hD : 0 < D := by dsimp [D]; positivity
  have hA : 0 < A := by dsimp [A]; positivity
  have hunit : A^2 - D*(2*K)^2 = 1 := by dsimp [A, D]; ring
  have hsol {x y : ℤ} : IsSolution k x y ↔ x^2 - D*y^2 = D := by
    change x^2 - D*(y^2+1) = 0 ↔ _
    constructor <;> intro h <;> linear_combination h
  have hbase : IsSolution k D K := hsol.mpr (by dsimp [D]; ring)
  have hclasses : InA399755 k ↔ ∃ x y : ℤ, IsSolution k x y ∧ ¬ D ∣ x := by
    have hdiv_class : ∀ x y r s : ℤ, IsSolution k x y → IsSolution k r s →
        D ∣ x → D ∣ r → SameClass k x y r s := by
      intro x y r s hxy hrs hx hr
      obtain ⟨z, rfl⟩ := hx
      obtain ⟨t, rfl⟩ := hr
      replace hxy := hsol.mp hxy
      replace hrs := hsol.mp hrs
      have hz : D*z^2 - y^2 = 1 := by
        apply (mul_left_cancel₀ (ne_of_gt hD))
        nlinarith only [hxy]
      have ht : D*t^2 - s^2 = 1 := by
        apply (mul_left_cancel₀ (ne_of_gt hD))
        nlinarith only [hrs]
      refine ⟨D*z*t-y*s, y*t-z*s, ?_, ?_, ?_⟩
      · change (D*z*t-y*s)^2-D*(y*t-z*s)^2=1
        calc
          _ = (D*z^2-y^2)*(D*t^2-s^2) := by ring
          _ = 1 := by rw [hz, ht]; norm_num
      · change D*z = (D*t)*(D*z*t-y*s)+D*s*(y*t-z*s)
        nlinarith only [congrArg (fun q : ℤ => D*z*q) ht]
      · nlinarith only [congrArg (fun q : ℤ => y*q) ht]
    constructor
    · rintro ⟨x,y,r,s,hxy,hrs,hne⟩
      by_cases hx : D ∣ x
      · exact ⟨r,s,hrs,fun hr => hne (hdiv_class x y r s hxy hrs hx hr)⟩
      · exact ⟨x,y,hxy,hx⟩
    · rintro ⟨x,y,hxy,hx⟩
      refine ⟨x,y,D,K,hxy,hbase,?_⟩
      rintro ⟨u,v,hu,hxv,hyv⟩
      apply hx
      refine ⟨u+K*v, ?_⟩
      change x = D*u+D*K*v at hxv
      nlinarith only [hxv]
  have transform {x y u v : ℤ} (hxy : IsSolution k x y) (huv : u^2-D*v^2=1) :
      IsSolution k (u*x+D*v*y) (u*y+v*x) := hsol.mpr <| calc
    _ = (u^2-D*v^2)*(x^2-D*y^2) := by ring
    _ = D := by rw [huv, hsol.mp hxy, one_mul]
  have hnorm (x y : ℤ) (hxy : IsSolution k x y) :
      IsSolution k (A*x-2*K*D*y) (A*y-2*K*x) := by
    have h := transform (u := A) (v := -(2*K)) hxy (by simpa only [neg_sq] using hunit)
    convert h using 1 <;> ring
  have hnorm_abs : ∀ x y : ℤ, IsSolution k x y → IsSolution k |x| |y| := by
    intro x y hxy
    simpa only [IsSolution, sq_abs] using hxy
  have hnd_step : ∀ x y : ℤ, ¬ D ∣ x → ¬ D ∣ |A*x-2*K*D*y| := by
    intro x y hx hd
    rw [dvd_abs] at hd
    obtain ⟨z,hz⟩ := hd
    apply hx
    refine ⟨2*x-2*K*y-z, ?_⟩
    dsimp [A,D] at hz ⊢
    linear_combination -hz
  have hsmall_div : ∀ x y : ℤ, IsSolution k x y → D ∣ x → K ≤ |y| := by
    intro x y hxy hd
    obtain ⟨z,rfl⟩ := hd
    replace hxy := hsol.mp hxy
    have hz : D*z^2-y^2=1 := by
      apply mul_left_cancel₀ (ne_of_gt hD)
      nlinarith only [hxy]
    have hz0 : z ≠ 0 := by intro heq; rw [heq] at hz; nlinarith [sq_nonneg y]
    have hz1 : 1 ≤ z^2 := by have := sq_pos_of_ne_zero hz0; omega
    have hb : D ≤ D*z^2 := by nlinarith only [mul_nonneg hD.le (sub_nonneg.mpr hz1)]
    have hy2 : K^2 ≤ |y|^2 := by rw [sq_abs]; dsimp [D] at hb; nlinarith only [hb,hz]
    exact (sq_le_sq₀ hK.le (abs_nonneg y)).mp hy2
  have hdesc : ∀ x y : ℤ, 0 ≤ x → 0 ≤ y → IsSolution k x y → K < y →
      |A*y-2*K*x| < y := by
    intro x y hx hy hxy hky
    replace hxy := hsol.mp hxy
    have hxky : K*y < x := by
      apply (sq_lt_sq₀ (mul_nonneg hK.le hy) hx).mp
      have heq : x^2-(K*y)^2=y^2+D := by
        dsimp [D] at hxy ⊢
        linear_combination hxy
      nlinarith only [heq,sq_nonneg y,hD]
    have hkx : K*x < D*y := by
      apply (sq_lt_sq₀ (mul_nonneg hK.le hx) (mul_nonneg hD.le hy)).mp
      have hyy : 0 < y^2-K^2 := by nlinarith only [hky,hK]
      have heq : (D*y)^2-(K*x)^2=D*(y^2-K^2) := by
        dsimp [D] at hxy ⊢
        linear_combination -K^2*hxy
      have := mul_pos hD hyy
      nlinarith only [heq,this]
    rw [abs_lt]
    constructor
    · dsimp [A,D] at hkx ⊢
      nlinarith only [hkx]
    · have := mul_pos hK (sub_pos.mpr hxky)
      dsimp [A]
      nlinarith only [this]
  have hinterval : ∀ x y : ℤ, 0 ≤ x → 0 ≤ y → IsSolution k x y →
      K < y → y < B → |A*y-2*K*x| < K := by
    intro x y hx hy hxy hky hyB
    replace hxy := hsol.mp hxy
    have hlo : (2*K*x)^2 < (A*y+K)^2 := by
      have hp : 0 < (y-K)*(y+B) := mul_pos (sub_pos.mpr hky) (by omega)
      have heq : (A*y+K)^2-(2*K*x)^2=(y-K)*(y+B) := by
        dsimp [A,B,D] at hxy ⊢
        linear_combination -4*K^2*hxy
      nlinarith only [hp,heq]
    have hhi : (A*y-K)^2 < (2*K*x)^2 := by
      have hp : 0 < (B-y)*(y+K) := mul_pos (sub_pos.mpr hyB) (by omega)
      have heq : (2*K*x)^2-(A*y-K)^2=(B-y)*(y+K) := by
        dsimp [A,B,D] at hxy ⊢
        linear_combination 4*K^2*hxy
      nlinarith only [hp,heq]
    have hlo' : 2*K*x < A*y+K :=
      (sq_lt_sq₀ (by positivity) (by positivity)).mp hlo
    have hhi' : A*y-K < 2*K*x := by
      have hh := (sq_lt_sq).mp hhi
      rw [abs_of_nonneg (show 0 ≤ 2*K*x by positivity)] at hh
      exact lt_of_le_of_lt (le_abs_self _) hh
    rw [abs_lt]
    constructor <;> linarith only [hlo',hhi']
  have hex : ∃ n : ℕ, k < n ∧ IsSquare ((k^2+1)*(n^2+1)) := by
    refine ⟨4*k^3+3*k, ?_, (k^2+1)*(4*k^2+1), ?_⟩
    · nlinarith
    · ring
  let m := Nat.find hex
  have hm := Nat.find_spec hex
  have hleast : IsLeast {n : ℕ | k < n ∧ IsSquare ((k^2+1)*(n^2+1))} m :=
    ⟨hm, fun _ hn => Nat.find_min' hex hn⟩
  have ha : a399491 k = m := hleast.csInf_eq
  rw [ha]
  constructor
  · intro hmb
    obtain ⟨w,hw⟩ := hm.2
    have hsol : IsSolution k (w : ℤ) (m : ℤ) := by
      have hwz : ((k:ℤ)^2+1)*((m:ℤ)^2+1)=(w:ℤ)*(w:ℤ) := by
        exact_mod_cast hw
      apply hsol.mpr
      dsimp [D, K]
      nlinarith only [hwz]
    have hky : K < (m:ℤ) := by dsimp [K]; exact_mod_cast hm.1
    have hmB : (m:ℤ) < B := by dsimp [B,K]; exact_mod_cast hmb
    refine hclasses.mpr ⟨w,m,hsol,?_⟩
    intro hd
    have hd' : D ∣ A*(w:ℤ)-2*K*D*(m:ℤ) := by
      obtain ⟨z,hz⟩ := hd
      refine ⟨A*z-2*K*(m:ℤ), ?_⟩
      rw [hz]
      ring
    have hlow := hsmall_div _ _ (hnorm _ _ hsol) hd'
    have hupp := hinterval _ _ (by positivity) (by positivity) hsol hky hmB
    omega
  · intro hc
    obtain ⟨x,y,hxy,hnd⟩ := hclasses.mp hc
    have hne : ∃ n : ℕ, ∃ t : ℤ, 0 ≤ t ∧ IsSolution k t n ∧ ¬ D ∣ t := by
      refine ⟨y.natAbs, |x|, abs_nonneg _, ?_, ?_⟩
      · simpa only [Int.natCast_natAbs] using hnorm_abs x y hxy
      · simpa only [dvd_abs] using hnd
    let s : ℕ := Nat.find hne
    obtain ⟨r,hr,hrs,hrnd⟩ := Nat.find_spec hne
    have hsK : (s:ℤ) ≤ K := by
      by_contra hh
      have hlt := hdesc r s hr (by positivity) hrs (by omega)
      have hnext := hnorm_abs _ _ (hnorm r s hrs)
      have hmin : s ≤ (A*(s:ℤ)-2*K*r).natAbs := by
        apply Nat.find_min' hne
        refine ⟨|A*r-2*K*D*(s:ℤ)|, abs_nonneg _, ?_, hnd_step r s hrnd⟩
        simpa only [Int.natCast_natAbs] using hnext
      have hminz : (s:ℤ) ≤ |A*(s:ℤ)-2*K*r| := by
        rw [← Int.natCast_natAbs]
        exact_mod_cast hmin
      omega
    have hrs' := hsol.mp hrs
    have hrK : K < r := by
      apply (sq_lt_sq₀ hK.le hr).mp
      have hp := mul_nonneg hD.le (sq_nonneg (s:ℤ))
      have hDK : D = K^2+1 := rfl
      nlinarith only [hrs',hp,hDK]
    have hrD : r < D := by
      have hss : (s:ℤ)^2 ≤ K^2 :=
        (sq_le_sq₀ (by positivity) hK.le).mpr hsK
      have hp := mul_nonneg hD.le (sub_nonneg.mpr hss)
      have hle : r ≤ D := by
        apply (sq_le_sq₀ hr hD.le).mp
        dsimp [D] at hrs' hp ⊢
        nlinarith only [hrs',hp]
      have hne : r ≠ D := by
        intro heq
        apply hrnd
        rw [heq]
      omega
    let t : ℤ := A*(s:ℤ)+2*K*r
    let q : ℤ := A*r+D*(2*K)*(s:ℤ)
    have htK : K < t := by
      have hr1 : 1 ≤ r := by omega
      have hp := mul_nonneg hK.le (sub_nonneg.mpr hr1)
      have hAs := mul_nonneg hA.le (show 0 ≤ (s:ℤ) by positivity)
      dsimp [t]
      nlinarith only [hp,hAs,hK]
    have htB : t < B := by
      have hxmul := mul_lt_mul_of_pos_left hrD (show 0 < 2*K by omega)
      have hymul := mul_le_mul_of_nonneg_left hsK hA.le
      have heq : 2*K*D+A*K=B := by dsimp [A,B,D]; ring
      dsimp [t]
      nlinarith only [hxmul,hymul,heq]
    have hqt : q^2-D*t^2=D := hsol.mp (transform hrs hunit)
    have htn : (t.toNat : ℤ) = t := Int.toNat_of_nonneg (by omega)
    have hkn : k < t.toNat := by
      have hh : (k:ℤ) < (t.toNat:ℤ) := by
        change K < _
        rw [htn]
        exact htK
      exact_mod_cast hh
    have hnB : t.toNat < 4*k^3+3*k := by
      have hh : (t.toNat:ℤ) < 4*(k:ℤ)^3+3*(k:ℤ) := by
        rw [htn]
        exact htB
      exact_mod_cast hh
    have hsq : IsSquare ((k^2+1)*(t.toNat^2+1)) := by
      refine ⟨q.natAbs, ?_⟩
      have hh : (((k^2+1)*(t.toNat^2+1):ℕ):ℤ) = ((q.natAbs*q.natAbs:ℕ):ℤ) := by
        push_cast
        rw [htn]
        change D*(t^2+1) = |q| * |q|
        nlinarith only [hqt,sq_abs q]
      exact_mod_cast hh
    exact lt_of_le_of_lt (Nat.find_min' hex ⟨hkn,hsq⟩) hnB
