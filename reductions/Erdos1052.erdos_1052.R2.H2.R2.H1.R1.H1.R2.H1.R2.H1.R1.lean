import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R2_H1_R1_H1_R2_H1_R2

namespace OMA.R_Erdos1052_erdos_1052_R2_H2_R2_H1_R1_H1_R2_H1_R2_H1_R1

open scoped BigOperators

/-- Two marked roots with a fixed residual cofactor and the reciprocity restriction. -/
def H1 : Prop :=
  ∀ c : ℕ, Odd c → (∀ q ∈ c.primeFactors, 2 ≤ c.factorization q) →
    ∀ T : ℕ, ∃ K : ℕ, ∀ (a : ℕ) (S : Finset ℕ),
      let b := 2^a*c
      let u := ∏ q ∈ b.primeFactors, (1+q^b.factorization q)
      5 ≤ a → 4 ≤ S.card → S ⊆ Finset.Icc 3 u →
      (∀ q ∈ S, q.Prime ∧ ¬q ∣ b) →
      u*(∏ q ∈ S, (1+q)) = 2*b*(∏ q ∈ S,q) →
      ∀ d e x y : ℕ, d ∣ 4*c → e ∣ 4*c → Nat.gcd (2^a+1) c * (d*e) ∣ 16*c →
        (¬d.Coprime c ∨ ¬e.Coprime c) →
        x ∈ S → y ∈ S → x ≠ y → ¬x ∣ 2^a+1 → ¬y ∣ 2^a+1 →
        let p := d*x-1
        let r := e*y-1
        p ∈ S → r ∈ S → p ≠ r → 3 < p → 3 < r → p*r ∣ 2^a+1 → p*r*T = 2^a+1 →
        (∀ k t : ℕ, Odd t → a = 2^k*t → t.divisors.card ≤ T.primeFactorsList.length+2) →
        ((T : ZMod x) = 1 → (T : ZMod y) = 1 →
          (jacobiSym e x * jacobiSym d y) * (-1 : ℤ)^(x/2*(y/2)) =
            jacobiSym (-(2 : ℤ)^a) x * jacobiSym (-(2 : ℤ)^a) y) → min x y ≤ K

/-- Two marked children and a third distinct prime root cannot all be large. -/
def H2 : Prop :=
  ∀ c : ℕ, Odd c → (∀ q ∈ c.primeFactors, 2 ≤ c.factorization q) →
    ∃ K : ℕ, ∀ (a : ℕ) (S : Finset ℕ),
      let b := 2^a*c
      let u := ∏ q ∈ b.primeFactors, (1+q^b.factorization q)
      5 ≤ a → 4 ≤ S.card → S ⊆ Finset.Icc 3 u →
      (∀ q ∈ S, q.Prime ∧ ¬q ∣ b) →
      u*(∏ q ∈ S, (1+q)) = 2*b*(∏ q ∈ S,q) →
      ∀ d e x y : ℕ, d ∣ 4*c → e ∣ 4*c → Nat.gcd (2^a+1) c * (d*e) ∣ 16*c →
        (¬d.Coprime c ∨ ¬e.Coprime c) →
        x ∈ S → y ∈ S → x ≠ y → ¬x ∣ 2^a+1 → ¬y ∣ 2^a+1 →
        let p := d*x-1
        let r := e*y-1
        p ∈ S → r ∈ S → p ≠ r → 3 < p → 3 < r → p*r ∣ 2^a+1 → ∀ z ∈ S, z ≠ p → z ≠ r → z ∣ 2^a+1 →
          min (min x y) z ≤ K

-- The cyclotomic product and prime-factor length arguments below adapt work by
-- @Pixelstorm44 in the squarefree seed divisor count and the prime-index cofactor reduction.
private theorem factor_length_prod {T : Finset ℕ} {f : ℕ → ℕ}
    (pos : ∀ t ∈ T, f t ≠ 0) :
    (∏ t ∈ T, f t).primeFactorsList.length = ∑ t ∈ T, (f t).primeFactorsList.length := by
  induction T using Finset.induction_on with
  | empty => simp
  | @insert x T hx ih =>
    rw [Finset.prod_insert hx, Finset.sum_insert hx]
    have p := fun y hy => pos y (Finset.mem_insert_of_mem (b:=x) hy)
    have h := (Nat.perm_primeFactorsList_mul (pos x (Finset.mem_insert_self ..))
      (Finset.prod_ne_zero_iff.mpr p)).length_eq
    simpa only [List.length_append,ih p] using h

/-- Count cyclotomic factors with multiplicity, allowing repeated primes in the seed. -/
theorem fixed_cofactor_divisor_count {k t p r T : ℕ} (odd : Odd t) (pp : p.Prime)
    (rp : r.Prime) (seed : p*r*T = 2^(2^k*t)+1) :
    t.divisors.card ≤ T.primeFactorsList.length+2 := by
  classical
  let x : ℕ := 2^(2^k)
  let D := (2*t).divisors \ t.divisors
  let F (d : ℕ) := ((Polynomial.cyclotomic d ℤ).eval (x : ℤ)).natAbs
  have ht0 : t ≠ 0 := by have := Nat.odd_iff.mp odd; omega
  have hx : 1 < x := Nat.one_lt_pow (by positivity) (by decide)
  have hD : t.divisors.card ≤ D.card := by
    apply Finset.card_le_card_of_injOn (fun d : ℕ => 2*d)
    · intro d hd
      refine Finset.mem_sdiff.mpr ⟨Nat.mem_divisors.mpr
        ⟨Nat.mul_dvd_mul_left 2 (Nat.dvd_of_mem_divisors hd),by positivity⟩,?_⟩
      intro h
      have := (dvd_mul_right 2 d).trans (Nat.dvd_of_mem_divisors h)
      have := Nat.odd_iff.mp odd
      omega
    · intro a _ b _ h
      dsimp at h
      omega
  have hprod : ∏ d ∈ D, F d = 2^(2^k*t)+1 := by
    have poly := Polynomial.X_pow_sub_one_mul_prod_cyclotomic_eq_X_pow_sub_one_of_dvd ℤ
      (dvd_mul_left t 2) (by positivity : 2*t ≠ 0)
    have ev := congrArg (Polynomial.eval (x:ℤ)) poly
    simp only [Polynomial.eval_mul,Polynomial.eval_sub,Polynomial.eval_pow,Polynomial.eval_X,
      Polynomial.eval_one,Polynomial.eval_prod] at ev
    change ((x:ℤ)^t-1)*(∏ d ∈ D,(Polynomial.cyclotomic d ℤ).eval (x:ℤ)) =
      (x:ℤ)^(2*t)-1 at ev
    rw [Nat.mul_comm 2 t, pow_mul] at ev
    have xpos : (1:ℤ) < (x:ℤ)^t :=
      one_lt_pow₀ (by exact_mod_cast hx) ht0
    have val : ∏ d ∈ D,(Polynomial.cyclotomic d ℤ).eval (x:ℤ) = (x:ℤ)^t+1 := by
      apply mul_left_cancel₀ (sub_ne_zero.mpr (ne_of_gt xpos) : (x:ℤ)^t-1 ≠ 0)
      rw [ev]
      ring
    have mapped := congrArg Int.natAbsHom val
    rw [map_prod] at mapped
    change ∏ d ∈ D,F d = Int.natAbs ((x:ℤ)^t+1) at mapped
    rw [← Nat.cast_pow, ← Nat.cast_one (R:=ℤ), ← Nat.cast_add] at mapped
    change ∏ d ∈ D,F d = x^t+1 at mapped
    simpa [x,← pow_mul] using mapped
  have large (d : ℕ) (hd : d ∈ D) : 1 < F d := by
    obtain ⟨hin,hout⟩ := Finset.mem_sdiff.mp hd
    have lo := Nat.pos_of_mem_divisors hin
    have ne : d ≠ 1 := by rintro rfl; exact hout (Nat.one_mem_divisors.mpr ht0)
    have eval := Polynomial.sub_one_lt_natAbs_cyclotomic_eval (n:=d) (q:=x) (by omega) (by omega)
    dsimp [F]
    omega
  have bound : D.card ≤ (∏ d ∈ D, F d).primeFactorsList.length := by
    rw [factor_length_prod (fun d hd => (Nat.zero_lt_of_lt (large d hd)).ne')]
    calc
      D.card = ∑ _d ∈ D, 1 := by simp
      _ ≤ _ := Finset.sum_le_sum fun d hd => by
        by_contra! zero
        have emp : (F d).primeFactorsList = [] := List.length_eq_zero_iff.mp (by omega)
        have prod := Nat.prod_primeFactorsList (Nat.zero_lt_of_lt (large d hd)).ne'
        rw [emp, List.prod_nil] at prod
        have := large d hd
        omega
  rw [hprod, ← seed] at bound
  have pos : T ≠ 0 := by rintro rfl; simp at seed
  have h₁ := (Nat.perm_primeFactorsList_mul (Nat.mul_ne_zero pp.ne_zero rp.ne_zero) pos).length_eq
  have h₂ := (Nat.perm_primeFactorsList_mul pp.ne_zero rp.ne_zero).length_eq
  simp only [List.length_append, Nat.primeFactorsList_prime pp, Nat.primeFactorsList_prime rp,
    List.length_singleton] at h₁ h₂
  omega

private theorem coefficient_symbol {x y p r d e T a : ℕ} [Fact x.Prime]
    (hx : p+1 = d*x) (hy : r+1 = e*y)
    (seed : p*r*T = 2^a+1) (cof : (T : ZMod x) = 1) :
    legendreSym x e * legendreSym x y = legendreSym x (-(2 : ℤ)^a) := by
  have he : (p : ZMod x)*r*T = 2^a+1 := by
    simpa using congrArg (fun n : ℕ => (n : ZMod x)) seed
  have hp : (p : ZMod x)+1 = 0 := by
    simpa using congrArg (fun n : ℕ => (n : ZMod x)) hx
  have hr : (r : ZMod x)+1 = e*(y : ZMod x) := by
    simpa using congrArg (fun n : ℕ => (n : ZMod x)) hy
  rw [cof,mul_one] at he
  have rel : (e : ZMod x)*y = -(2 : ZMod x)^a := by
    linear_combination (r : ZMod x)*hp - he - hr
  rw [← legendreSym.mul]
  simpa [legendreSym] using congrArg (quadraticChar (ZMod x)) rel

/-- Reciprocity couples the two coefficient characters when the residual cofactor is
one modulo both children. In particular this applies to any two-root seed with T=1. -/
theorem coefficient_reciprocity {x y p r d e T a : ℕ} [Fact x.Prime] [Fact y.Prime]
    (x2 : x ≠ 2) (y2 : y ≠ 2) (xy : x ≠ y) (hx : p+1=d*x) (hy : r+1=e*y)
    (seed : p*r*T=2^a+1) (cx : (T : ZMod x)=1) (cy : (T : ZMod y)=1) :
    (legendreSym x e * legendreSym y d) * (-1 : ℤ)^(x/2*(y/2)) =
      legendreSym x (-(2 : ℤ)^a) * legendreSym y (-(2 : ℤ)^a) := by
  have h := coefficient_symbol hx hy seed cx
  have hs : r*p*T = 2^a+1 := by rwa [Nat.mul_comm r p]
  have k := coefficient_symbol hy hx hs cy
  rw [← h, ← k, ← legendreSym.quadratic_reciprocity x2 y2 xy]
  ring

-- The primorial truncation argument is from the merged reduction PR 53569.
private theorem truncate_support {D c L : ℕ} {S : Finset ℕ}
    (prime : ∀ t ∈ S, t.Prime) (div : D ∣ c * ∏ t ∈ S, t)
    (small : ∀ t ∈ S, t ∣ D → t ≤ L) : D ∣ c * primorial L := by
  let T := S.filter (fun t => t ≤ L)
  have sub : T ⊆ S := Finset.filter_subset ..
  have cop : D.Coprime (∏ t ∈ S \ T, t) := by
    apply Nat.coprime_prod_right_iff.mpr
    intro t ht
    obtain ⟨hs, hT⟩ := Finset.mem_sdiff.mp ht
    exact ((prime t hs).coprime_iff_not_dvd.mpr (fun hd =>
      hT (Finset.mem_filter.mpr ⟨hs,small t hs hd⟩))).symm
  have split := Finset.prod_sdiff sub (f := fun t : ℕ => t)
  have keep : D ∣ c * ∏ t ∈ T, t := cop.dvd_of_dvd_mul_right (by
    rwa [mul_assoc, mul_comm (∏ t ∈ T, t), split])
  apply keep.trans (Nat.mul_dvd_mul_left c ?_)
  apply Finset.prod_dvd_prod_of_subset T ((Finset.range (L+1)).filter Nat.Prime)
  intro t ht
  obtain ⟨hs, le⟩ := Finset.mem_filter.mp ht
  exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega),prime t hs⟩

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R2_H2_R2_H1_R1_H1_R2_H1_R2.H1 := by
  classical
  intro fixed third c hc powerful
  choose F hF using fixed c hc powerful
  obtain ⟨L,hL⟩ := third c hc powerful
  let limit := c * primorial L
  refine ⟨max L ((Finset.range (limit+1)).sup F), ?_⟩
  intro a S b u ha card box prime bal d e x y hd he budget marked xs ys xy nx ny p r ps rs pr p3 r3 pair
  by_cases little : min x y ≤ L
  · exact little.trans (le_max_left ..)
  obtain ⟨T, hT⟩ := pair
  have seed : p*r*T = 2^a+1 := hT.symm
  let R := (S.erase p).erase r
  have rm : r ∈ S.erase p := Finset.mem_erase.mpr ⟨pr.symm,rs⟩
  have parts : p*r*(∏ z ∈ R, z) = ∏ z ∈ S,z := by
    dsimp [R]
    rw [mul_assoc, Finset.mul_prod_erase _ (fun n : ℕ => n) rm,
      Finset.mul_prod_erase _ (fun n : ℕ => n) ps]
  have raw := OMA.R_Erdos1052_erdos_1052_R2_H2_R2.seed_divisibility
    (by omega : 0<a) hc S (by simpa [b,u,mul_assoc] using bal)
  have dvd : 2^a+1 ∣ c * ∏ z ∈ S,z := (dvd_mul_right _ _).trans raw
  have Tdiv : T ∣ c * ∏ z ∈ R,z := by
    apply Nat.dvd_of_mul_dvd_mul_left (Nat.mul_pos (by omega : 0<p) (by omega : 0<r))
    rw [seed,←mul_assoc, mul_comm (p*r) c, mul_assoc,parts]
    exact dvd
  have sub : R ⊆ S := fun _ hz => Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hz)
  have cap := truncate_support (fun z hz => (prime z (sub hz)).1) Tdiv (L:=L) (by
    intro z hz zT
    obtain ⟨zr,zp⟩ := Finset.mem_erase.mp hz
    have zseed : z ∣ 2^a+1 := seed ▸ dvd_mul_of_dvd_right zT _
    have hh := hL a S ha card box prime bal d e x y hd he budget marked xs ys xy nx ny
      ps rs pr p3 r3 ⟨T,hT⟩ z (sub hz) (Finset.mem_erase.mp zp).1 zr zseed
    omega)
  have smallT : T ≤ limit := Nat.le_of_dvd (Nat.mul_pos hc.pos (primorial_pos L)) cap
  have point := hF T a S ha card box prime bal d e x y hd he budget marked xs ys xy nx ny
    ps rs pr p3 r3 ⟨T,hT⟩ seed (by
      intro k t odd eq
      exact fixed_cofactor_divisor_count odd (prime p ps).1 (prime r rs).1 (eq ▸ seed)) (by
      intro cx cy
      let : Fact x.Prime := ⟨(prime x xs).1⟩
      let : Fact y.Prime := ⟨(prime y ys).1⟩
      have px : p+1=d*x := by change 3 < d*x-1 at p3; dsimp [p]; omega
      have ry : r+1=e*y := by change 3 < e*y-1 at r3; dsimp [r]; omega
      simpa only [← jacobiSym.legendreSym.to_jacobiSym] using
        (coefficient_reciprocity (by have := (Finset.mem_Icc.mp (box xs)).1; omega)
          (by have := (Finset.mem_Icc.mp (box ys)).1; omega) xy px ry seed cx cy))
  exact point.trans ((Finset.le_sup (f:=F) (Finset.mem_range.mpr (by omega : T<limit+1))).trans
    (le_max_right ..))

end OMA.R_Erdos1052_erdos_1052_R2_H2_R2_H1_R1_H1_R2_H1_R2_H1_R1
