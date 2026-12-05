import OMAStatements.S_oeis_a338124

/-!
# Counting crossings in the three-source ray drawing

Credit: @i-qedaudit. The merged geometric statement is due to @OrcaWhisper.
The original recurrence and coefficient table are from Lars Blomberg, OEIS
A338124, https://oeis.org/A338124.

The boundary theorem identifies both stopped directions and their endpoint
distance. The supporting-line theorem reduces concurrence to a six-term
cyclotomic divisibility test. The lattice count of pairs of escaping rays
holds for every n. The two remaining hypotheses relate connected components to ray incidences
and count the exceptional triple intersections for composite n. For prime n,
a rational relation between the p-th roots has constant coefficients. This
forces an outward radial direction at every forward triple intersection.
-/

namespace OMA.R_oeis_a338124_R1
open OMA.S_oeis_a338124 Real Polynomial ComplexConjugate Finset

/-- The only second-source hits have distance √3. The two possible indices
occur precisely when 12 divides the number of directions. -/
theorem chord_hits_and_boundary :
    (∀ {n : ℕ} (i : Fin 3) (j : Fin n) (t : ℝ), hitsOtherStart (i,j) t ↔
      t=√3 ∧ (12*j.val=5*n ∨ 12*j.val=7*n)) ∧
    (∀ n : ℕ, boundaryEdgeCount n = 3*(if 12 ∣ n then n-2 else n)) := by
  classical
  let sector (i : Fin 3) : ℝ := 2 * π * ((i.val : ℝ) / 3)
  let turn {n : ℕ} (j : Fin n) : ℝ := 2 * π * ((j.val : ℝ) / n)
  let offset (b : Bool) : ℝ := if b then π - π / 6 else π + π / 6
  let other (i : Fin 3) (b : Bool) : Fin 3 := i + (if b then 1 else 2)

  have other_ne (i : Fin 3) (b : Bool) : other i b ≠ i := by
    fin_cases i <;> cases b <;> decide

  have other_exhaustive (i k : Fin 3) (h : k ≠ i) : ∃ b, k = other i b := by
    fin_cases i <;> fin_cases k <;> first | contradiction | decide

  have chord (i : Fin 3) (b : Bool) :
      startPoint i + √3 • unitVector (sector i + offset b) = startPoint (other i b) := by
    have h2 : 2 * π * (2 / 3) = π + π / 3 := by ring
    have h1 : 2 * π * (1 / 3) = π - π / 3 := by ring
    have hs := Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3)
    fin_cases i <;> cases b <;> apply Prod.ext <;>
      norm_num [startPoint, unitVector, sector, offset, other, h1, h2,
        Real.cos_add, Real.sin_add, Real.cos_sub, Real.sin_sub,
        Real.sin_pi_div_six, Real.cos_pi_div_six, Real.cos_pi_div_three, Real.sin_pi_div_three,
        Prod.smul_fst, Prod.smul_snd, smul_eq_mul, Fin.val_add] <;>
        nlinarith [congrArg (fun z : ℝ => z * √3) hs]

  have scaled_unit_eq {a b c t s : ℝ} (ht : 0 < t) (hs : 0 < s)
      (hba : -(2*π) < b-c) (hbc : b-c < 2*π)
      (h : t • unitVector (a+b) = s • unitVector (a+c)) : t = s ∧ b = c := by
    have hx : t * cos (a+b) = s * cos (a+c) := congrArg Prod.fst h
    have hy : t * sin (a+b) = s * sin (a+c) := congrArg Prod.snd h
    have e : t^2 = s^2 := calc
      t^2 = (t * cos (a+b)) ^ 2 + (t * sin (a+b)) ^ 2 := by
        rw [mul_pow, mul_pow, ← mul_add, Real.cos_sq_add_sin_sq, mul_one]
      _ = (s * cos (a+c)) ^ 2 + (s * sin (a+c)) ^ 2 := by rw [hx,hy]
      _ = s^2 := by rw [mul_pow, mul_pow, ← mul_add, Real.cos_sq_add_sin_sq, mul_one]
    have eqts : t = s := by nlinarith
    subst s
    have cx := mul_left_cancel₀ ht.ne' hx
    have cy := mul_left_cancel₀ ht.ne' hy
    have d : cos (b-c) = 1 := by
      rw [show b-c = (a+b)-(a+c) by ring, Real.cos_sub, cx, cy]
      nlinarith [Real.cos_sq_add_sin_sq (a+c)]
    exact ⟨rfl, sub_eq_zero.mp ((Real.cos_eq_one_iff_of_lt_of_lt hba hbc).mp d)⟩

  have direction_eq {n : ℕ} (i : Fin 3) (j : Fin n) :
      direction (i,j) = unitVector (sector i + turn j) := by
    unfold direction sector turn
    congr 1
    ring

  have turn_bounds {n : ℕ} (j : Fin n) : 0 ≤ turn j ∧ turn j < 2*π := by
    have hp : (0:ℝ) < n := by exact_mod_cast (Nat.zero_lt_of_lt j.isLt)
    have hj : (j.val : ℝ) < n := by exact_mod_cast j.isLt
    unfold turn
    constructor
    · positivity
    · calc
        _ < 2 * π * 1 := mul_lt_mul_of_pos_left ((div_lt_one hp).2 hj) (by positivity)
        _ = _ := mul_one _

  have hit_direction {n : ℕ} (i : Fin 3) (j : Fin n) (t : ℝ) :
      hitsOtherStart (i,j) t ↔ t = √3 ∧ ∃ b, turn j = offset b := by
    constructor
    · rintro ⟨ht,k,hk,e⟩
      obtain ⟨b,rfl⟩ := other_exhaustive i k hk
      change startPoint i + t • direction (i,j) = _ at e
      rw [direction_eq, ← chord i b] at e
      have hb : 0 < offset b ∧ offset b < 2*π := by
        cases b <;> simp [offset] <;> constructor <;> linarith [Real.pi_pos]
      obtain ⟨et,ev⟩ := scaled_unit_eq ht (by positivity : 0 < √(3:ℝ))
        (by linarith [(turn_bounds j).1,hb.2]) (by linarith [(turn_bounds j).2,hb.1])
        (add_left_cancel e)
      exact ⟨et,b,ev⟩
    · rintro ⟨rfl,b,eq⟩
      refine ⟨by positivity, other i b, other_ne i b, ?_⟩
      change startPoint i + √3 • direction (i,j) = _
      rw [direction_eq, eq, chord]

  have offset_index {n : ℕ} (j : Fin n) (b : Bool) :
      turn j = offset b ↔ 12*j.val = (if b then 5 else 7)*n := by
    let k : ℕ := if b then 5 else 7
    have hf : offset b = (2*π)*((k:ℝ)/12) := by
      cases b <;> simp [offset,k] <;> ring
    have hn : (0:ℝ) < n := by exact_mod_cast (Nat.zero_lt_of_lt j.isLt)
    dsimp only [turn]
    rw [hf,mul_right_inj' (by positivity : (2*π:ℝ) ≠ 0),
      div_eq_div_iff hn.ne' (by norm_num : (12:ℝ) ≠ 0),mul_comm (j.val:ℝ)]
    change (12:ℝ)*j.val = (k:ℝ)*n ↔ 12*j.val = k*n
    exact_mod_cast Iff.rfl

  have hit_iff {n : ℕ} (i : Fin 3) (j : Fin n) (t : ℝ) :
      hitsOtherStart (i,j) t ↔ t = √3 ∧ (12*j.val = 5*n ∨ 12*j.val = 7*n) := by
    rw [hit_direction]
    apply and_congr_right
    intro _
    constructor
    · rintro ⟨b,eq⟩
      cases b
      · exact Or.inr ((offset_index j false).mp eq)
      · exact Or.inl ((offset_index j true).mp eq)
    · rintro (h|h)
      · exact ⟨true,(offset_index j true).mpr h⟩
      · exact ⟨false,(offset_index j false).mpr h⟩

  let clearIndices (n : ℕ) : Finset (Fin n) :=
    Finset.univ.filter fun j => 12*j.val ≠ 5*n ∧ 12*j.val ≠ 7*n

  have clear_iff {n : ℕ} (i : Fin 3) (j : Fin n) :
      (∀ t : ℝ, ¬hitsOtherStart (i,j) t) ↔ j ∈ clearIndices n := by
    simp [clearIndices,hit_iff]

  let boundaryEquiv (n : ℕ) :
      {r : Ray n // ∀ t : ℝ, ¬hitsOtherStart r t} ≃ Fin 3 × (clearIndices n) := {
    toFun r := (r.val.1, ⟨r.val.2,(clear_iff _ _).mp r.property⟩)
    invFun p := ⟨(p.1,p.2.val),(clear_iff _ _).mpr p.2.property⟩
    left_inv _ := rfl
    right_inv _ := rfl }

  have clear_card (n : ℕ) :
      (clearIndices n).card = if 12 ∣ n then n-2 else n := by
    split_ifs with h
    · obtain ⟨m,hm⟩ := h
      subst n
      by_cases hm : m = 0
      · subst m
        simp [clearIndices]
      let a : Fin (12*m) := ⟨5*m,by omega⟩
      let b : Fin (12*m) := ⟨7*m,by omega⟩
      have hab : a ≠ b := by
        intro e
        have hv := congrArg Fin.val e
        dsimp [a,b] at hv
        omega
      have he : clearIndices (12*m) = Finset.univ \ {a,b} := by
        ext j
        simp only [clearIndices,Finset.mem_filter,Finset.mem_sdiff,Finset.mem_univ,true_and,
          Finset.mem_insert,Finset.mem_singleton,Fin.ext_iff]
        dsimp [a,b]
        omega
      rw [he,Finset.card_sdiff_of_subset (Finset.subset_univ _)]
      simp [hab]
    · have he : clearIndices n = Finset.univ := by
        ext j
        simp [clearIndices]
        omega
      simp [he]

  have boundary_count (n : ℕ) : boundaryEdgeCount n =
      3 * (if 12 ∣ n then n-2 else n) := by
    rw [boundaryEdgeCount,Nat.card_congr (boundaryEquiv n),Nat.card_prod,
      Nat.card_eq_fintype_card,Nat.card_eq_fintype_card,Fintype.card_fin,Fintype.card_coe,clear_card]
  exact ⟨hit_iff,boundary_count⟩

/-- Given the intersection of the first two transverse supporting lines,
the third passes through it exactly when the indicated rational polynomial
is divisible by the cyclotomic polynomial. Forward orientation is checked
separately in the hypotheses below. -/
theorem supporting_line_test : ∀ {n : ℕ} (a b c : Fin n) (P : ℂ),
    let encode (p : Point) : ℂ := ⟨p.1,p.2⟩
    let phase (x : ℝ) : ℂ := ⟨Real.cos x,Real.sin x⟩
    let u (j : Fin n) := phase (2*π*((j.val:ℝ)/n)) ^ 2
    (∃ t : ℝ, P=encode (pointAt (0,a) t)) →
    (∃ t : ℝ, P=encode (pointAt (1,b) t)) →
    u a ≠ phase (2*π/3)^2*u b →
    ((∃ t : ℝ, P=encode (pointAt (2,c) t)) ↔
      cyclotomic n ℚ ∣ (X^(2*a.val)+X^(2*b.val)+X^(2*c.val) -
        (X^(2*(a.val+b.val))+X^(2*(b.val+c.val))+X^(2*(c.val+a.val))))) := by
  classical
  let sector (i : Fin 3) : ℝ := 2 * π * ((i.val : ℝ) / 3)
  let turn {n : ℕ} (j : Fin n) : ℝ := 2 * π * ((j.val : ℝ) / n)
  have direction_eq {n : ℕ} (i : Fin 3) (j : Fin n) :
      direction (i,j) = unitVector (sector i + turn j) := by
    unfold direction sector turn
    congr 1
    ring



  let phase (x : ℝ) : ℂ := ⟨Real.cos x, Real.sin x⟩
  let encode (p : Point) : ℂ := ⟨p.1,p.2⟩
  let root {n : ℕ} (j : Fin n) : ℂ := phase (turn j) ^ 2
  let rho : ℂ := phase (2*π/3)

  have phase_one (x : ℝ) : phase x * conj (phase x) = 1 := by
    rw [Complex.mul_conj]
    exact_mod_cast (show Complex.normSq (phase x) = 1 by
      change cos x * cos x + sin x * sin x = 1
      nlinarith [cos_sq_add_sin_sq x])

  have phase_add (x y : ℝ) : phase (x+y) = phase x * phase y := by
    apply Complex.ext <;> simp [phase,Complex.mul_re,Complex.mul_im,Real.cos_add,Real.sin_add]
    ring
  have phase_zero : phase 0 = 1 := by
    apply Complex.ext <;> simp [phase]

  have rho_cube : rho^3 = 1 := by
    dsimp only [rho]
    rw [pow_succ,pow_two,←phase_add,←phase_add,show 2*π/3+2*π/3+2*π/3=2*π by ring]
    apply Complex.ext <;> simp [phase]

  have rho_distinct : rho^2 ≠ rho := by
    have hn : rho ≠ 0 := by
      intro e
      have h := rho_cube
      rw [e] at h
      norm_num at h
    intro h
    rw [pow_two] at h
    have eq : rho = 1 := mul_left_cancel₀ hn (h.trans (mul_one rho).symm)
    have im := congrArg Complex.im eq
    simp only [rho,phase,Complex.one_im] at im
    rw [show 2*π/3 = π - π/3 by ring,Real.sin_pi_sub,Real.sin_pi_div_three] at im
    linarith [Real.sqrt_pos.2 (by norm_num : 0 < (3:ℝ))]

  have encode_pointAt {n : ℕ} (i : Fin 3) (j : Fin n) (t : ℝ) :
      encode (pointAt (i,j) t) = phase (sector i) + (t:ℂ) * (phase (sector i) * phase (turn j)) := by
    rw [←phase_add]
    change encode (startPoint i + t • direction (i,j)) = _
    rw [direction_eq]
    apply Complex.ext <;> simp [encode,phase,startPoint,sector,unitVector,
      Complex.mul_re,Complex.mul_im,smul_eq_mul]

  have line_parameter {A D P : ℂ} (hD : D * conj D = 1) :
      (∃ t : ℝ, P = A + (t:ℂ)*D) ↔ P-A = D^2*conj (P-A) := by
    constructor
    · rintro ⟨t,rfl⟩
      rw [add_sub_cancel_left,map_mul,Complex.conj_ofReal]
      linear_combination -(t:ℂ)*D*hD
    · intro e
      let z := (P-A)*conj D
      have hz : conj z = z := by
        change conj ((P-A)*conj D) = _
        rw [map_mul,starRingEnd_self_apply]
        change conj (P-A)*D = (P-A)*conj D
        conv_rhs => rw [e]
        linear_combination -(conj (P-A))*D*hD
      obtain ⟨t,ht⟩ := Complex.conj_eq_iff_real.mp hz
      refine ⟨t,?_⟩
      rw [←ht]
      dsimp [z]
      linear_combination -(P-A)*hD

  have single_line {A V P : ℂ} (hA : A*conj A=1) (hV : V*conj V=1) :
      (∃ t : ℝ, P = A + (t:ℂ)*(A*V)) ↔ P-A^2*V^2*conj P = A*(1-V^2) := by
    have hD : (A*V)*conj (A*V) = 1 := by
      rw [map_mul,show A*V*(conj A*conj V)=(A*conj A)*(V*conj V) by ring,hA,hV,mul_one]
    rw [line_parameter hD,map_sub]
    constructor <;> intro e
    · linear_combination e - A*V^2*hA
    · linear_combination e + A*V^2*hA

  have point_on_line {n : ℕ} (i : Fin 3) (j : Fin n) (P : ℂ) :
      (∃ t : ℝ, P = encode (pointAt (i,j) t)) ↔
        P-(phase (sector i))^2*root j*conj P = phase (sector i)*(1-root j) := by
    simp only [encode_pointAt]
    exact single_line (phase_one _) (phase_one _)

  have rotation_zero : phase (sector 0) = 1 := by simp [sector,phase_zero]
  have rotation_one : phase (sector 1) = rho := by
    unfold rho sector
    norm_num
    congr 1
    ring
  have rotation_two : phase (sector 2) = rho^2 := by
    dsimp only [rho]
    rw [pow_two,←phase_add]
    unfold sector
    norm_num
    congr 1
    ring

  have determinant (r u v w P Q : ℂ) (hr : r^3=1)
      (h0 : P-u*Q=1-u) (h1 : P-r^2*v*Q=r*(1-v)) :
      (u-r^2*v)*(P-r*w*Q-r^2*(1-w)) = -(r^2-r)*(u+v+w-u*v-v*w-w*u) := by
    have id :
        (r^2*v-r*w)*(P-u*Q-(1-u)) +
        (r*w-u)*(P-r^2*v*Q-r*(1-v)) +
        (u-r^2*v)*(P-r*w*Q-r^2*(1-w)) =
        -(r^2-r)*(u+v+w-u*v-v*w-w*u) + r*(r^3-1)*v*(1-w) := by ring
    simpa [h0,h1,hr] using id

  have third_line_test {n : ℕ} (a b c : Fin n) (P : ℂ)
      (h0 : ∃ t : ℝ, P = encode (pointAt (0,a) t))
      (h1 : ∃ t : ℝ, P = encode (pointAt (1,b) t))
      (transverse : root a ≠ rho^2 * root b) :
      (∃ t : ℝ, P = encode (pointAt (2,c) t)) ↔
        root a + root b + root c = root a * root b + root b * root c + root c * root a := by
    rw [point_on_line,rotation_zero] at h0
    simp only [one_pow,one_mul] at h0
    rw [point_on_line,rotation_one] at h1
    rw [point_on_line,rotation_two,show (rho^2)^2=rho from
      calc (rho^2)^2 = rho^3*rho := by ring
           _ = rho := by rw [rho_cube,one_mul]]
    have det := determinant rho (root a) (root b) (root c) P (conj P) rho_cube h0 h1
    have eqz := Iff.of_eq (congrArg (fun x : ℂ => x=0) det)
    simp only [mul_eq_zero,sub_eq_zero,transverse,false_or,neg_eq_zero,rho_distinct] at eqz
    exact eqz.trans (by constructor <;> intro h <;> linear_combination h)

  let angleRoot (n : ℕ) : ℂ := Complex.exp (2*(π:ℂ)*Complex.I / n)

  have phase_exp (t : ℝ) : phase t = Complex.exp ((t:ℂ)*Complex.I) := by
    rw [Complex.exp_mul_I,←Complex.ofReal_cos,←Complex.ofReal_sin]
    apply Complex.ext <;> simp only [phase,Complex.add_re,Complex.add_im,Complex.mul_re,
      Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,Complex.I_re,Complex.I_im,
      mul_zero,mul_one,sub_zero,add_zero,zero_add]

  have root_pow {n : ℕ} (j : Fin n) : root j = angleRoot n ^ (2*j.val) := by
    calc
      root j = (angleRoot n ^ j.val)^2 := by
        unfold root angleRoot
        rw [phase_exp,←Complex.exp_nat_mul _ j.val]
        congr 2
        unfold turn
        push_cast
        ring
      _ = _ := by rw [←pow_mul,Nat.mul_comm j.val 2]

  let concurrencyPolynomial (a b c : ℕ) : ℚ[X] :=
    X^(2*a)+X^(2*b)+X^(2*c)-(X^(2*(a+b))+X^(2*(b+c))+X^(2*(c+a)))

  have cyclotomic_test {n : ℕ} (a b c : Fin n) :
      (root a + root b + root c = root a * root b + root b * root c + root c * root a) ↔
        cyclotomic n ℚ ∣ concurrencyPolynomial a.val b.val c.val := by
    have hn : 0 < n := Nat.zero_lt_of_lt a.isLt
    have hp : IsPrimitiveRoot (angleRoot n) n := Complex.isPrimitiveRoot_exp n hn.ne'
    rw [cyclotomic_eq_minpoly_rat hp hn,minpoly.dvd_iff]
    simp only [concurrencyPolynomial,map_sub,map_add,map_pow,aeval_X,sub_eq_zero,mul_add,pow_add,root_pow,map_mul]

  have third_line_cyclotomic {n : ℕ} (a b c : Fin n) (P : ℂ)
      (h0 : ∃ t : ℝ, P = encode (pointAt (0,a) t))
      (h1 : ∃ t : ℝ, P = encode (pointAt (1,b) t))
      (ht : root a ≠ rho^2*root b) :
      (∃ t : ℝ, P = encode (pointAt (2,c) t)) ↔
        cyclotomic n ℚ ∣ concurrencyPolynomial a.val b.val c.val :=
    (third_line_test _ _ _ _ h0 h1 ht).trans (cyclotomic_test _ _ _)
  intro n a b c P
  exact third_line_cyclotomic a b c P

/-- Components of the drawing with its vertices removed. For each triple intersection, summing pair contributions has counted three extra ray pieces. The three finite sides appear when 12 divides n. -/
def H1 : Prop := ∀ n : ℕ, 3 ≤ n →
  let meet (a b : ℕ) : Prop :=
      let x := (12*a+7*n) % (12*n)
      let y := (12*b+11*n) % (12*n)
      (12*a≠5*n ∧ 12*a≠7*n) ∧ (12*b≠5*n ∧ 12*b≠7*n) ∧
        ((0<x ∧ x<y ∧ y<6*n) ∨ (6*n<y ∧ y<x))
  let pairCount := Nat.card {p : Fin n × Fin n // meet p.1.val p.2.val}
  let tripleCount := Nat.card {p : Fin n × Fin n × Fin n //
      let a := p.1.val
      let b := p.2.1.val
      let c := p.2.2.val
      meet a b ∧ meet b c ∧ meet c a ∧ cyclotomic n ℚ ∣
        (X^(2*a)+X^(2*b)+X^(2*c)-(X^(2*(a+b))+X^(2*(b+c))+X^(2*(c+a))))}
  let d : ℤ := if (n%120)%12=0 then 1 else 0
  (Nat.card (ConnectedComponents ↥(rayDrawing n \ vertices n)):ℤ) =
      (boundaryEdgeCount n:ℤ)+3*d+6*(pairCount:ℤ)+d*((n:ℤ)-6)-3*(tripleCount:ℤ)

/- The two strict angle-order triangles count forward meetings for one ordered pair of adjacent sources. Parallel rays and rays stopping at another source are excluded. -/
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 16000 in
theorem count_pairs : ∀ n : ℕ, 3 ≤ n →
  let meet (a b : ℕ) : Prop :=
      let x := (12*a+7*n) % (12*n)
      let y := (12*b+11*n) % (12*n)
      (12*a≠5*n ∧ 12*a≠7*n) ∧ (12*b≠5*n ∧ 12*b≠7*n) ∧
        ((0<x ∧ x<y ∧ y<6*n) ∨ (6*n<y ∧ y<x))
  let pairCount := Nat.card {p : Fin n × Fin n // meet p.1.val p.2.val}
  let L : ℤ := if (n%120)%12=0 then -26 else if (n%120)%3=0 then -6 else 0
  let C : ℤ := match (n%120)%12 with
    | 0 => 60 | 1 | 11 => -3 | 3 | 9 => 3 | 5 | 7 => 9 | _ => 0
  12*(pairCount:ℤ) = 3*(n:ℤ)^2+L*n+C := by
  classical
  let properMeeting (n i j : ℕ) : Prop :=
    let x := (12*i+7*n) % (12*n)
    let y := (12*j+11*n) % (12*n)
    (12*i≠5*n ∧ 12*i≠7*n) ∧ (12*j≠5*n ∧ 12*j≠7*n) ∧
      ((0 < x ∧ x < y ∧ y < 6*n) ∨ (6*n < y ∧ y < x))

  let pairs (n : ℕ) : ℕ :=
    Nat.card {p : Fin n × Fin n // properMeeting n p.1.val p.2.val}
  let pairLinear (r : ℕ) : ℤ := if r%12=0 then -26 else if r%3=0 then -6 else 0
  let pairConstant (r : ℕ) : ℤ :=
    match r%12 with
    | 0 => 60 | 1 | 11 => -3 | 3 | 9 => 3 | 5 | 7 => 9 | _ => 0
  let valid (n x y : ℕ) : Prop :=
    x ≠ 2*n ∧ y ≠ 4*n ∧ ((0 < x ∧ x < y ∧ y < 6*n) ∨ (6*n < y ∧ y < x))

  have wrap {n t : ℕ} (h : t < 2*n) : t%n = if t<n then t else t-n := by
    split_ifs with e
    · exact Nat.mod_eq_of_lt e
    · rw [Nat.mod_eq_sub_mod (by omega : n≤t),Nat.mod_eq_of_lt (by omega)]

  have meet_iff {n : ℕ} (i j : Fin n) : properMeeting n i.val j.val ↔
      valid n ((12*i.val+7*n)%(12*n)) ((12*j.val+11*n)%(12*n)) := by
    have a := i.isLt
    have b := j.isLt
    simp only [properMeeting,valid,wrap (by omega : 12*i.val+7*n < 2*(12*n)),
      wrap (by omega : 12*j.val+11*n < 2*(12*n))]
    split_ifs <;> omega

  let rotate (n : ℕ) [NeZero n] (k : ℕ) : Fin n ≃ Fin n := Equiv.addRight (⟨k%n,Nat.mod_lt _ (NeZero.pos n)⟩ : Fin n)
  have rotate_val {n : ℕ} [NeZero n] (i : Fin n) (k : ℕ) :
      (rotate n k i).val = (i.val+k)%n := by
    simp [rotate, Fin.val_add, Nat.add_mod_mod]

  have residue_rank {n : ℕ} [NeZero n] (j : Fin n) (z : ℕ) :
      (12*j.val+z)%(12*n) = 12*(rotate n (z/12) j).val + z%12 := by
    rw [rotate_val]
    let k := j.val + z/12
    have hd := Nat.mod_add_div k n
    have hz := Nat.div_add_mod z 12
    have hn : 0 < n := NeZero.pos n
    have hr := Nat.mod_lt k hn
    have lo := Nat.mod_lt z (by decide : 0<12)
    have e : 12*j.val+z = (12*(k%n)+z%12)+(12*n)*(k/n) := by
      calc
        12*j.val+z = 12*k+z%12 := by dsimp [k]; omega
        _ = 12*(k%n+n*(k/n))+z%12 := by rw [hd]
        _ = _ := by ring
    rw [e,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt (by omega)]

  let ranked (n a b i j : ℕ) : Prop := valid n (12*i+a) (12*j+b)

  have cardinal_rank {n : ℕ} (hn : 0<n) :
      pairs n = Nat.card {p : Fin n × Fin n // ranked n ((7*n)%12) ((11*n)%12) p.1.val p.2.val} := by
    classical
    let _ : NeZero n := ⟨hn.ne'⟩
    let e := (rotate n (7*n/12)).prodCongr (rotate n (11*n/12))
    have hh (p : Fin n × Fin n) :
        properMeeting n p.1.val p.2.val ↔ ranked n ((7*n)%12) ((11*n)%12) (e p).1.val (e p).2.val := by
      rw [meet_iff,residue_rank p.1 (7*n),residue_rank p.2 (11*n)]
      rfl
    let he : {p : Fin n × Fin n // properMeeting n p.1.val p.2.val} ≃
        {p : Fin n × Fin n // ranked n ((7*n)%12) ((11*n)%12) p.1.val p.2.val} :=
      Equiv.subtypeEquiv e hh
    exact Nat.card_congr he

  let above (n a b i j : ℕ) : Prop :=
    0 < 12*i+a ∧ 12*i+a < 12*j+b ∧ 12*j+b < 6*n

  let upper (n a b : ℕ) : ℤ := by
    classical
    exact ∑ j : Fin n, ∑ i : Fin n, if above n a b i.val j.val then (1:ℤ) else 0

  have prefix_sum (n k : ℕ) (hk : k≤n) (f : ℕ → ℤ) :
      (∑ i : Fin n, if i.val<k then f i.val else 0) = ∑ i ∈ range k, f i := by
    rw [Fin.sum_univ_eq_sum_range (fun i => if i<k then f i else 0)]
    rw [←Finset.sum_filter]
    have e : (range n).filter (·<k) = range k := by ext j; simp; omega
    rw [e]

  have twice_id_sum (k : ℕ) :
      2 * (∑ i ∈ range k, (i:ℤ)) = (k:ℤ)*((k:ℤ)-1) := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [sum_range_succ, Nat.cast_succ]
      linear_combination ih

  have prefix_triangles (n k d : ℕ) (hk : k≤n) (hd : d≤1) :
      2 * (∑ j : Fin n, ∑ i : Fin n,
         if j.val<k ∧ i.val<j.val+d then (1:ℤ) else 0) =
         (k:ℤ)*((k:ℤ)-1)+2*k*d := by
    have e (j : Fin n) : (∑ i : Fin n, if j.val<k ∧ i.val<j.val+d then (1:ℤ) else 0) =
        if j.val<k then (j.val:ℤ)+d else 0 := by
      by_cases hj : j.val<k
      · simp only [hj,true_and,if_true]
        rw [prefix_sum n (j.val+d) (by omega) (fun _ => 1)]
        simp
      · simp [hj]
    simp_rw [e]
    rw [prefix_sum n k hk (fun i => (i:ℤ)+d),Finset.sum_add_distrib]
    simp only [Finset.sum_const,Finset.card_range,nsmul_eq_mul]
    linear_combination twice_id_sum k

  let halfLength (n b : ℕ) : ℕ := (6*n+11-b)/12
  have upper_twice (n a b : ℕ) (h1 : 0<a) (h2 : a<12) (h3 : 0<b) (h4 : b<12) :
      2*upper n a b = (halfLength n b:ℤ)*((halfLength n b:ℤ)-1)+
        (if a<b then 2*(halfLength n b:ℤ) else 0) := by
    classical
    let k := halfLength n b
    let d : ℕ := if a<b then 1 else 0
    have hk : k≤n := by dsimp [k,halfLength]; omega
    have hd : d≤1 := by dsimp [d]; split <;> omega
    have e (i j : ℕ) : above n a b i j ↔ j<k ∧ i<j+d := by
      dsimp [above,k,d,halfLength]
      split_ifs <;> omega
    simp only [upper,e]
    rw [prefix_triangles n k d hk hd]
    dsimp [d,k]
    split_ifs <;> simp

  let total {n : ℕ} (f : Fin n → Fin n → ℤ) : ℤ := ∑ j, ∑ i, f i j

  have reflect_sum {n : ℕ} (f : Fin n → Fin n → ℤ) :
      total (fun i j => f i.rev j.rev) = total f := by
    have hr (g : Fin n → ℤ) : (∑ i : Fin n, g i.rev) = ∑ i : Fin n, g i :=
      Fintype.sum_equiv Fin.revPerm _ _ (fun _ => rfl)
    unfold total
    calc
      _ = ∑ j : Fin n, ∑ i : Fin n, f i j.rev :=
        Finset.sum_congr rfl (fun j _ => hr (fun i => f i j.rev))
      _ = _ := hr (fun j => ∑ i : Fin n, f i j)

  have total_rank (n : ℕ) (hn : 0<n) : (pairs n : ℤ) =
      total (fun i j : Fin n => if ranked n ((7*n)%12) ((11*n)%12) i.val j.val then (1:ℤ) else 0) := by
    classical
    rw [cardinal_rank hn, Nat.card_eq_fintype_card,Fintype.card_subtype,Finset.card_filter]
    push_cast
    rw [Fintype.sum_prod_type,Finset.sum_comm]

  let upperEstimate (n a b : ℕ) : ℤ :=
      (halfLength n b:ℤ)*((halfLength n b:ℤ)-1)+
        (if a<b then 2*(halfLength n b:ℤ) else 0)

  have pair_halves (n : ℕ) (hn : 0<n) (hn12 : ¬12∣n) :
      2*(pairs n:ℤ) = upperEstimate n ((7*n)%12) ((11*n)%12) +
        upperEstimate n (12-((7*n)%12)) (12-((11*n)%12)) := by
    classical
    let a := (7*n)%12
    let b := (11*n)%12
    have ab : 0<a ∧ a<12 ∧ 0<b ∧ b<12 := by dsimp [a,b]; omega
    have ea (i : Fin n) : 12*i.val+a≠2*n := by dsimp [a]; omega
    have eb (j : Fin n) : 12*j.val+b≠4*n := by dsimp [b]; omega
    let f (i j : Fin n) : ℤ := if above n a b i.val j.val then 1 else 0
    let g (i j : Fin n) : ℤ := if above n (12-a) (12-b) i.val j.val then 1 else 0
    have e (i j : Fin n) : (if ranked n a b i.val j.val then (1:ℤ) else 0) =
        f i j + g i.rev j.rev := by
      have hi := i.isLt
      have hj := j.isLt
      have hA := ea i
      have hB := eb j
      dsimp [f,g,ranked,valid,above,Fin.rev]
      split_ifs <;> omega
    have eq : (pairs n : ℤ) = total f + total g := by
      calc
        (pairs n : ℤ) = total (fun (i j : Fin n) => if ranked n a b i.val j.val then 1 else 0) :=
          total_rank n hn
        _ = total (fun i j => f i j + g i.rev j.rev) :=
          congrArg total (funext fun i => funext fun j => e i j)
        _ = total f + total (fun i j => g i.rev j.rev) := by simp [total,sum_add_distrib]
        _ = _ := congrArg (fun v : ℤ => total f+v) (reflect_sum g)
    change (pairs n:ℤ) = upper n a b + upper n (12-a) (12-b) at eq
    rw [eq,mul_add,upper_twice n a b ab.1 ab.2.1 ab.2.2.1 ab.2.2.2,
      upper_twice n (12-a) (12-b) (by omega) (by omega) (by omega) (by omega)]

  have estimate_shift (r q a b : ℕ) (hb : b<12) :
      upperEstimate (12*q+r) a b =
        let m : ℤ := halfLength r b
        (6*q+m)*(6*q+m-1) + (if a<b then 2*(6*q+m) else 0) := by
    have h : halfLength (12*q+r) b = 6*q+halfLength r b := by unfold halfLength; omega
    simp only [upperEstimate,h,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat]

  have nonmultiple (n : ℕ) (hn : 3≤n) (hn12 : ¬12∣n) :
      12*(pairs n:ℤ) = 3*(n:ℤ)^2 + pairLinear (n%120)*n + pairConstant (n%120) := by
    have h := pair_halves n (by omega) hn12
    let q := n/12
    let r := n%12
    have he : n = 12*q+r := (Nat.div_add_mod n 12).symm
    have hr : 0<r ∧ r<12 := by dsimp [r]; omega
    have p7 : (7*n)%12 = (7*r)%12 := by dsimp [r]; omega
    have p11 : (11*n)%12 = (11*r)%12 := by dsimp [r]; omega
    rw [p7,p11] at h
    conv at h => rhs; rw [he]
    rw [estimate_shift r q _ _ (by omega),estimate_shift r q _ _ (by dsimp [r]; omega)] at h
    have l : (n%120)%12 = r := Nat.mod_mod_of_dvd _ (by decide)
    have l3 : (n%120)%3 = r%3 := by dsimp [r]; omega
    simp only [pairLinear,pairConstant,l,l3] 
    have hc : (n:ℤ) = 12*(q:ℤ)+(r:ℤ) := by exact_mod_cast he
    rw [hc]
    obtain ⟨hlo,hhi⟩ := hr
    interval_cases r <;> norm_num [halfLength] at h ⊢ <;> linear_combination 6*h

  let spike (k i : ℕ) : ℤ := if i=k then 1 else 0
  let between (l h i : ℕ) : ℤ := if l < i ∧ i < h then 1 else 0

  have spike_sum (n k : ℕ) (hk : k < n) : (∑ i : Fin n, spike k i.val) = 1 := by
    let w : Fin n := ⟨k,hk⟩
    have e (i : Fin n) : spike k i.val = if i=w then 1 else 0 := by
      simp [spike,Fin.ext_iff,w]
    simp_rw [e]
    simp

  have between_sum (n l h : ℕ) (hh : h≤n) :
      (∑ i : Fin n, between l h i.val) = ((h-l-1:ℕ):ℤ) := by
    rw [Fin.sum_univ_eq_sum_range]
    unfold between
    rw [←Finset.sum_filter]
    have e : (range n).filter (fun i => l < i ∧ i < h) = Ioo l h := by
      ext i
      simp
      omega
    rw [e]
    simp

  have rectangle {n : ℕ} (f g : Fin n → ℤ) :
      total (fun i j => f i*g j) = (∑ i, f i)*(∑ j, g j) := by
    simp only [total,←Finset.sum_mul,←Finset.mul_sum]

  have multiple (m : ℕ) (hm : 0 < m) :
      12*(pairs (12*m):ℤ) = 3*(12*(m:ℤ))^2-26*(12*m)+60 := by
    classical
    let n := 12*m
    let F (l : ℕ) (i j : Fin n) : ℤ := if j.val < l ∧ i.val < j.val then 1 else 0
    let S (k : ℕ) (i : Fin n) := spike k i.val
    let I (l h : ℕ) (i : Fin n) := between l h i.val
    have fsum (l) (hl : l≤n) : 2*total (F l) = (l:ℤ)*((l:ℤ)-1) := by
      simpa [total,F] using prefix_triangles n l 0 hl (by decide)
    have ss (k) (hk : k < n) : (∑ i, S k i) = 1 := spike_sum n k hk
    have ii (l h : ℕ) (hh : h≤n) : (∑ i, I l h i) = ((h-l-1:ℕ):ℤ) := between_sum n l h hh
    have fa : (7*n)%12=0 := by dsimp [n]; omega
    have fb : (11*n)%12=0 := by dsimp [n]; omega
    have base := total_rank n (by dsimp [n]; omega)
    rw [fa,fb] at base
    have split (i j : Fin n) : (if ranked n 0 0 i.val j.val then (1:ℤ) else 0) =
        F (6*m) i j + F (6*m-1) i.rev j.rev -
        S 0 i * I 0 (6*m) j - S (2*m) i * I (2*m) (6*m) j -
        I 0 (4*m) i * S (4*m) j + S (2*m) i * S (4*m) j := by
      have hri : i.val < 12*m := i.isLt
      have hrj : j.val < 12*m := j.isLt
      have valid_iff : ranked n 0 0 i.val j.val ↔
          i.val ≠ 2*m ∧ j.val ≠ 4*m ∧
            ((0 < i.val ∧ i.val < j.val ∧ j.val < 6*m) ∨ (6*m < j.val ∧ j.val < i.val)) := by
        dsimp [n,ranked,valid]
        omega
      have reverse_iff : (j.rev.val < 6*m-1 ∧ i.rev.val < j.rev.val) ↔
          (6*m < j.val ∧ j.val < i.val) := by
        dsimp [Fin.rev,n]
        omega
      have prod (p q : Prop) [Decidable p] [Decidable q] :
          (if p then (1:ℤ) else 0)*(if q then (1:ℤ) else 0) = if p ∧ q then 1 else 0 := by
        by_cases hp : p <;> by_cases hq : q <;> simp [hp,hq]
      simp only [F,S,I,spike,between,valid_iff,reverse_iff,prod]
      by_cases up : j.val < 6*m ∧ i.val < j.val
      · have down : ¬(6*m < j.val ∧ j.val < i.val) := by omega
        have v : (i.val ≠ 2*m ∧ j.val ≠ 4*m ∧
            ((0 < i.val ∧ i.val < j.val ∧ j.val < 6*m) ∨ (6*m < j.val ∧ j.val < i.val))) ↔
            i.val ≠ 0 ∧ i.val ≠ 2*m ∧ j.val ≠ 4*m := by omega
        have a : (i.val=0 ∧ 0 < j.val ∧ j.val < 6*m) ↔ i.val=0 := by omega
        have b : (i.val=2*m ∧ 2*m < j.val ∧ j.val < 6*m) ↔ i.val=2*m := by omega
        have c : ((0 < i.val ∧ i.val < 4*m) ∧ j.val=4*m) ↔ i.val≠0 ∧ j.val=4*m := by omega
        simp only [c,up,down,if_false]
        by_cases z : i.val = 0
        · have nz : i.val ≠ 2*m := by omega
          simp [z,show 0 ≠ 2*m by omega,show 0 < j.val by omega]
        · by_cases z2 : i.val=2*m <;> by_cases z4 : j.val=4*m <;> simp [z,z2,z4] <;> split_ifs <;> omega
      · have v : (i.val ≠ 2*m ∧ j.val ≠ 4*m ∧
            ((0 < i.val ∧ i.val < j.val ∧ j.val < 6*m) ∨ (6*m < j.val ∧ j.val < i.val))) ↔
            6*m < j.val ∧ j.val < i.val := by omega
        have a : ¬(i.val=0 ∧ 0 < j.val ∧ j.val < 6*m) := by omega
        have b : ¬(i.val=2*m ∧ 2*m < j.val ∧ j.val < 6*m) := by omega
        have c : ¬((0 < i.val ∧ i.val < 4*m) ∧ j.val=4*m) := by omega
        have d : ¬(i.val=2*m ∧ j.val=4*m) := by omega
        simp [a,b,c,d]
        split_ifs <;> omega
    rw [show (fun (i j : Fin n) => if ranked n 0 0 i.val j.val then (1:ℤ) else 0) =
        (fun i j => F (6*m) i j + F (6*m-1) i.rev j.rev -
          S 0 i * I 0 (6*m) j - S (2*m) i * I (2*m) (6*m) j -
          I 0 (4*m) i * S (4*m) j + S (2*m) i * S (4*m) j) by funext i j; exact split i j] at base
    have b1 : total (fun i j => F (6*m) i j + F (6*m-1) i.rev j.rev -
          S 0 i * I 0 (6*m) j - S (2*m) i * I (2*m) (6*m) j -
          I 0 (4*m) i * S (4*m) j + S (2*m) i * S (4*m) j) =
      total (F (6*m)) + total (fun i j => F (6*m-1) i.rev j.rev) -
        total (fun i j => S 0 i * I 0 (6*m) j) -
        total (fun i j => S (2*m) i * I (2*m) (6*m) j) -
        total (fun i j => I 0 (4*m) i * S (4*m) j) +
        total (fun i j => S (2*m) i * S (4*m) j) := by
      simp [total,sum_add_distrib,sum_sub_distrib]
    rw [b1,reflect_sum (F (6*m-1))] at base
    simp only [rectangle] at base
    have hn : n=12*m := rfl
    rw [ss 0 (by omega),ss (2*m) (by omega),ss (4*m) (by omega),
      ii 0 (6*m) (by omega),ii (2*m) (6*m) (by omega),ii 0 (4*m) (by omega)] at base
    have e1 : ((6*m-0-1:ℕ):ℤ) = 6*(m:ℤ)-1 := by omega
    have e2 : ((6*m-2*m-1:ℕ):ℤ) = 4*(m:ℤ)-1 := by omega
    have e3 : ((4*m-0-1:ℕ):ℤ) = 4*(m:ℤ)-1 := by omega
    rw [e1,e2,e3] at base
    have a1 := fsum (6*m) (by omega)
    have a2 := fsum (6*m-1) (by omega)
    have e4 : ((6*m-1:ℕ):ℤ) = 6*(m:ℤ)-1 := by omega
    rw [e4] at a2
    push_cast at a1
    change 12*(pairs n:ℤ) = _
    linear_combination 12*base + 6*a1 + 6*a2
  intro n hn
  change 12*(pairs n:ℤ) = 3*(n:ℤ)^2+pairLinear (n%120)*n+pairConstant (n%120)
  by_cases h : 12 ∣ n
  · obtain ⟨m,rfl⟩ := h
    have hm : 0 < m := by omega
    have h12 : (12*m)%120%12 = 0 := by omega
    simp only [pairLinear,pairConstant,h12,if_true,Nat.cast_mul,Nat.cast_ofNat]
    linear_combination multiple m hm
  · exact nonmultiple n hn h



/- Count one triple by its three ray indices in source order. The predicted count is linear on each residue class modulo 120. -/
set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
theorem count_prime_triples : ∀ n : ℕ, 3 ≤ n → n.Prime →
  let meet (a b : ℕ) : Prop :=
      let x := (12*a+7*n) % (12*n)
      let y := (12*b+11*n) % (12*n)
      (12*a≠5*n ∧ 12*a≠7*n) ∧ (12*b≠5*n ∧ 12*b≠7*n) ∧
        ((0<x ∧ x<y ∧ y<6*n) ∨ (6*n<y ∧ y<x))
  let tripleCount := Nat.card {p : Fin n × Fin n × Fin n //
      let a := p.1.val
      let b := p.2.1.val
      let c := p.2.2.val
      meet a b ∧ meet b c ∧ meet c a ∧ cyclotomic n ℚ ∣
        (X^(2*a)+X^(2*b)+X^(2*c)-(X^(2*(a+b))+X^(2*(b+c))+X^(2*(c+a))))}
  let L : ℤ := match (n%120)%12 with
    | 0 => 14 | 2 | 10 => 6 | 4 | 8 => 12 | 6 => 8 | _ => 1
  let C : ℤ := match (n%120)%12 with
    | 0 => if (n%120)%120=0 then 28 else if (n%120)%120=60 then 52 else if (n%120)%24=0 then -164 else -140
    | 1 => -1 | 2 | 10 => -8 | 3 => -3 | 4 | 8 => if (n%120)%24=4 ∨ (n%120)%24=20 then -32 else -56
    | 5 => 7 | 6 => -32 | 7 => -7 | 9 => -9 | _ => 1
  4*(tripleCount:ℤ) = L*n+C := by
  classical
  let properMeeting (n i j : ℕ) : Prop :=
    let x := (12*i+7*n) % (12*n)
    let y := (12*j+11*n) % (12*n)
    (12*i≠5*n ∧ 12*i≠7*n) ∧ (12*j≠5*n ∧ 12*j≠7*n) ∧
      ((0 < x ∧ x < y ∧ y < 6*n) ∨ (6*n < y ∧ y < x))

  let triples (n : ℕ) : ℕ :=
    Nat.card {p : Fin n × Fin n × Fin n //
      let a := p.1.val
      let b := p.2.1.val
      let c := p.2.2.val
      properMeeting n a b ∧ properMeeting n b c ∧ properMeeting n c a ∧ cyclotomic n ℚ ∣
        (X^(2*a)+X^(2*b)+X^(2*c)-(X^(2*(a+b))+X^(2*(b+c))+X^(2*(c+a))))}
  let tripleSlope (r : ℕ) : ℤ :=
    match r%12 with
    | 0 => 14 | 2 | 10 => 6 | 4 | 8 => 12 | 6 => 8 | _ => 1

  let tripleConstant (r : ℕ) : ℤ :=
    match r%12 with
    | 0 => if r%120=0 then 28 else if r%120=60 then 52 else if r%24=0 then -164 else -140
    | 1 => -1 | 2 | 10 => -8 | 3 => -3 | 4 | 8 => if r%24=4 ∨ r%24=20 then -32 else -56
    | 5 => 7 | 6 => -32 | 7 => -7 | 9 => -9 | _ => 1
  let angleRoot (n : ℕ) : ℂ := Complex.exp (2*(π:ℂ)*Complex.I/n)
  let root {n : ℕ} (j : Fin n) : ℂ := angleRoot n ^ (2*j.val)
  have root_pow {n : ℕ} (j : Fin n) : root j = angleRoot n ^ (2*j.val) := rfl
  let concurrencyPolynomial (a b c : ℕ) : ℚ[X] :=
    X^(2*a)+X^(2*b)+X^(2*c)-(X^(2*(a+b))+X^(2*(b+c))+X^(2*(c+a)))

  have cyclotomic_test {n : ℕ} (a b c : Fin n) :
      (root a + root b + root c = root a * root b + root b * root c + root c * root a) ↔
        cyclotomic n ℚ ∣ concurrencyPolynomial a.val b.val c.val := by
    have hn : 0 < n := Nat.zero_lt_of_lt a.isLt
    have hp : IsPrimitiveRoot (angleRoot n) n := Complex.isPrimitiveRoot_exp n hn.ne'
    rw [cyclotomic_eq_minpoly_rat hp hn,minpoly.dvd_iff]
    simp only [concurrencyPolynomial,map_sub,map_add,map_pow,aeval_X,sub_eq_zero,mul_add,pow_add,root_pow,map_mul]

  have wrap {n t : ℕ} (h : t < 2*n) : t%n = if t<n then t else t-n := by
    split_ifs with e
    · exact Nat.mod_eq_of_lt e
    · rw [Nat.mod_eq_sub_mod (by omega : n≤t),Nat.mod_eq_of_lt (by omega)]


  have equal_products_of_equal_sums {p : ℕ} (hp : p.Prime) (z : ℂ)
      (hz : IsPrimitiveRoot z p) (a b c d e f : Fin p)
      (he : z^a.val+z^b.val+z^c.val = z^d.val+z^e.val+z^f.val) :
      z^a.val*z^b.val*z^c.val = z^d.val*z^e.val*z^f.val := by
    classical
    let hit (x j : Fin p) : ℤ := if j=x then 1 else 0
    let delta (j : Fin p) := hit a j+hit b j+hit c j-(hit d j+hit e j+hit f j)
    have weigh (x : Fin p) (v : Fin p → ℂ) : ∑ i : Fin p, (hit x i:ℂ)*v i = v x := by
      simp [hit,ite_mul]
    have sumz : ∑ j : Fin p, (delta j:ℂ)*z^j.val = 0 := by
      simp only [delta,Int.cast_add,Int.cast_sub,sub_mul,add_mul,Finset.sum_sub_distrib,
        Finset.sum_add_distrib]
      simpa only [weigh _ (fun j => z^j.val),sub_eq_zero] using he
    have fixed := (IsPrimitiveRoot.sum_eq_zero_iff_forall_eq_int hp hz delta).mp sumz
    have dsum : ∑ j : Fin p, delta j = 0 := by
      simp [delta,hit,Finset.sum_add_distrib,Finset.sum_sub_distrib]
    have zero (i : Fin p) : delta i = 0 := by
      have E : ∑ j : Fin p, delta j = ∑ _j : Fin p, delta i :=
        Finset.sum_congr rfl (fun j _ => fixed j i)
      rw [dsum,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] at E
      exact (mul_eq_zero.mp E.symm).resolve_left (by exact_mod_cast hp.ne_zero)
    have wz (x : Fin p) : (∑ i : Fin p, hit x i * (i.val:ℤ)) = (x.val:ℤ) := by
      simp [hit,ite_mul]
    have e0 : (∑ i : Fin p, delta i * (i.val:ℤ)) = 0 := by simp [zero]
    simp only [delta,sub_mul,add_mul,Finset.sum_sub_distrib,Finset.sum_add_distrib,wz,sub_eq_zero] at e0
    have sums : a.val+b.val+c.val = d.val+e.val+f.val := by exact_mod_cast e0
    simp only [←pow_add,sums]

  have radial_of_prime {p : ℕ} (hp : p.Prime) (hodd : Odd p) (a b c : Fin p)
      (h : cyclotomic p ℚ ∣ concurrencyPolynomial a.val b.val c.val) :
      a.val=0 ∨ b.val=0 ∨ c.val=0 := by
    let z := angleRoot p ^ 2
    have hbase : IsPrimitiveRoot (angleRoot p) p := Complex.isPrimitiveRoot_exp p hp.ne_zero
    have hz : IsPrimitiveRoot z p := hbase.pow_of_coprime _ (Nat.coprime_two_left.mpr hodd)
    have root_eq (j : Fin p) : root j = z^j.val := by rw [root_pow]; simp [z,pow_mul]
    have e := (cyclotomic_test a b c).2 h
    simp only [root_eq] at e
    let ix (u v : Fin p) : Fin p := ⟨(u.val+v.val)%p,Nat.mod_lt _ hp.pos⟩
    have ep (u v : Fin p) : z^(ix u v).val = z^u.val * z^v.val := by
      dsimp [ix]
      rw [←pow_add]
      conv_rhs => rw [←Nat.mod_add_div (u.val+v.val) p,pow_add,pow_mul,hz.pow_eq_one,one_pow,mul_one]
    have he := equal_products_of_equal_sums hp z hz a b c (ix a b) (ix b c) (ix c a)
      (by simpa only [ep] using e)
    simp only [ep] at he
    have nz : z ≠ 0 := by intro zo; have := hz.pow_eq_one; simp [zo,hp.ne_zero] at this
    have prod : z^a.val*z^b.val*z^c.val = 1 := by
      have hn : z^a.val*z^b.val*z^c.val ≠ 0 := by positivity
      apply mul_left_cancel₀ hn
      rw [mul_one]
      linear_combination -he
    have fact : (z^a.val-1)*(z^b.val-1)*(z^c.val-1) = 0 := by
      linear_combination prod + e
    have inv (j : Fin p) (q : z^j.val=1) : j.val=0 := by
      have hd := (hz.pow_eq_one_iff_dvd j.val).mp q
      exact Nat.eq_zero_of_dvd_of_lt hd j.isLt
    simp only [mul_eq_zero,sub_eq_zero] at fact
    rcases fact with (ha|hb)|hc
    · exact Or.inl (inv a ha)
    · exact Or.inr (Or.inl (inv b hb))
    · exact Or.inr (Or.inr (inv c hc))

  let good {n : ℕ} (a b c : Fin n) : Prop :=
    properMeeting n a.val b.val ∧ properMeeting n b.val c.val ∧ properMeeting n c.val a.val ∧
      cyclotomic n ℚ ∣ concurrencyPolynomial a.val b.val c.val

  have rotate_good {n : ℕ} (a b c : Fin n) : good a b c ↔ good b c a := by
    have e : concurrencyPolynomial b.val c.val a.val = concurrencyPolynomial a.val b.val c.val := by
      unfold concurrencyPolynomial
      ring
    simp only [good,e]
    tauto

  have zero_relation {n : ℕ} (ho : Odd n) (a b c : Fin n) (ha : a.val=0) :
      (cyclotomic n ℚ ∣ concurrencyPolynomial a.val b.val c.val) ↔ n ∣ b.val+c.val := by
    let z := angleRoot n ^ 2
    have hbase := Complex.isPrimitiveRoot_exp n (Nat.ne_zero_of_lt a.isLt)
    have hz : IsPrimitiveRoot z n := hbase.pow_of_coprime _ (Nat.coprime_two_left.mpr ho)
    have re (j : Fin n) : root j = z^j.val := by rw [root_pow]; simp [z,pow_mul]
    rw [←cyclotomic_test,←hz.pow_eq_one_iff_dvd (b.val+c.val),pow_add]
    simp only [re,ha,pow_zero,one_mul,mul_one]
    constructor <;> intro h <;> linear_combination -h

  have zero_angles {n : ℕ} (ho : Odd n) (a b c : Fin n) (ha : a.val=0) :
      good a b c ↔ (7*n < 12*b.val ∧ 3*b.val < 2*n ∧ b.val+c.val=n) := by
    have hn : 0<n := Nat.zero_lt_of_lt a.isLt
    have hb := b.isLt
    have hc := c.isLt
    have e0 : ∀ j : ℕ, 12*j ≠ 5*n ∧ 12*j ≠ 7*n := by
      rcases ho with ⟨k,hk⟩
      intro j
      omega
    have wrap7 (j : Fin n) := wrap (by have := j.isLt; omega : 12*j.val+7*n < 2*(12*n))
    have wrap11 (j : Fin n) := wrap (by have := j.isLt; omega : 12*j.val+11*n < 2*(12*n))
    dsimp only [good]
    rw [zero_relation ho a b c ha,Nat.dvd_iff_mod_eq_zero,wrap (by omega : b.val+c.val<2*n)]
    have hza := e0 0
    have hzb := e0 b.val
    have hzc := e0 c.val
    simp only [properMeeting,wrap7,wrap11,ha,mul_zero,zero_add,
      Nat.mod_eq_of_lt (by omega : 7*n<12*n),Nat.mod_eq_of_lt (by omega : 11*n<12*n)]
    split_ifs <;> omega

  let band (n b : ℕ) : Prop := 7*n < 12*b ∧ 3*b < 2*n

  have band_card (n : ℕ) : Nat.card {b : Fin n // band n b.val} =
      (2*n-1)/3 - 7*n/12 := by
    classical
    rw [Nat.card_eq_fintype_card,Fintype.card_subtype,Finset.card_filter]
    rw [Fin.sum_univ_eq_sum_range (fun b => if band n b then 1 else 0)]
    rw [←Finset.sum_filter]
    have E : (Finset.range n).filter (band n) = Finset.Ioc (7*n/12) ((2*n-1)/3) := by
      ext j
      simp [band]
      omega
    rw [E]
    simp

  have prime_card {p : ℕ} (hp : p.Prime) (ho : Odd p) :
      triples p = 3*((2*p-1)/3 - 7*p/12) := by
    classical
    let z : Fin p := ⟨0,hp.pos⟩
    let B := {j : Fin p // band p j.val}
    let T := {v : Fin p × Fin p × Fin p // good v.1 v.2.1 v.2.2}
    have bb (j : B) : 0<j.val.val ∧ j.val.val<p := by
      have e := j.property
      change 7*p < 12*j.val.val ∧ 3*j.val.val < 2*p at e
      exact ⟨by omega,j.val.isLt⟩
    let opposite (j : B) : Fin p := ⟨p-j.val.val,by have := bb j; omega⟩
    have nz (j : B) : j.val ≠ z ∧ opposite j ≠ z := by
      have e := bb j
      constructor
      · intro hz
        have q := congrArg Fin.val hz
        change j.val.val=0 at q
        omega
      · intro hz
        have q := congrArg Fin.val hz
        change p-j.val.val=0 at q
        omega
    let place (k : Fin 3) (b c : Fin p) : Fin p × Fin p × Fin p :=
      if k=0 then (z,b,c) else if k=1 then (c,z,b) else (b,c,z)
    have g (j : B) : good z j.val (opposite j) := by
      apply (zero_angles ho z _ _ rfl).2
      have h := bb j
      obtain ⟨l,u⟩ := j.property
      exact ⟨l,u,by dsimp [opposite]; omega⟩
    let f (x : Fin 3 × B) : T := ⟨place x.1 x.2.val (opposite x.2),by
      rcases x with ⟨k,j⟩
      fin_cases k <;> norm_num [place]
      · exact g j
      · exact (rotate_good _ _ _).1 ((rotate_good _ _ _).1 (g j))
      · exact (rotate_good _ _ _).1 (g j)⟩
    have inject : Function.Injective f := by
      rintro ⟨k,j⟩ ⟨l,i⟩ he
      have eq := congrArg Subtype.val he
      change place k j.val (opposite j) = place l i.val (opposite i) at eq
      obtain ⟨jz,jr⟩ := nz j
      obtain ⟨iz,ir⟩ := nz i
      fin_cases k <;> fin_cases l <;>
        simp [place,jz,jr,Ne.symm iz,Ne.symm ir] at eq ⊢ <;>
        apply Subtype.ext <;> tauto
    have extract (b c : Fin p) (hg : good z b c) : ∃ j : B, b=j.val ∧ c=opposite j := by
      obtain ⟨l,u,e⟩ := (zero_angles ho z b c rfl).1 hg
      refine ⟨⟨b,l,u⟩,rfl,Fin.ext ?_⟩
      dsimp [opposite]
      omega
    have onto : Function.Surjective f := by
      rintro ⟨⟨a,b,c⟩,h⟩
      change good a b c at h
      rcases radial_of_prime hp ho a b c h.2.2.2 with h0|h1|h2
      · have ez : a=z := Fin.ext h0
        subst a
        obtain ⟨j,rfl,rfl⟩ := extract b c h
        exact ⟨(0,j),Subtype.ext (by simp [f,place])⟩
      · have ez : b=z := Fin.ext h1
        subst b
        obtain ⟨j,rfl,rfl⟩ := extract c a ((rotate_good _ _ _).1 h)
        exact ⟨(1,j),Subtype.ext (by simp [f,place])⟩
      · have ez : c=z := Fin.ext h2
        subst c
        obtain ⟨j,rfl,rfl⟩ := extract a b ((rotate_good _ _ _).1 ((rotate_good _ _ _).1 h))
        exact ⟨(2,j),Subtype.ext (by simp [f,place])⟩
    have e : Nat.card T = 3*((2*p-1)/3 - 7*p/12) := by
      rw [←Nat.card_congr (Equiv.ofBijective f ⟨inject,onto⟩),Nat.card_prod,
        show Nat.card (Fin 3)=3 by simp,show Nat.card B=_ from band_card p]
    exact e

  have prime_formula {p : ℕ} (hp : p.Prime) (hn : 3≤p) :
      4*(triples p:ℤ) = tripleSlope (p%120)*p + tripleConstant (p%120) := by
    have ho := hp.odd_of_ne_two (by omega)
    rw [prime_card hp ho]
    let r := p%12
    have l : p%120%12=r := Nat.mod_mod_of_dvd p (by decide)
    have hi : r<12 := Nat.mod_lt _ (by decide)
    have hr : p=12*(p/12)+r := (Nat.div_add_mod p 12).symm
    obtain ⟨k,hk⟩ := ho
    unfold tripleSlope tripleConstant
    rw [l]
    interval_cases r <;> norm_num <;> omega
  intro n hn hp
  exact prime_formula hp hn

/-- Only composite numbers of directions remain in the concurrency count. -/
def H2 : Prop := ∀ n : ℕ, 3 ≤ n → ¬ n.Prime →
  let meet (a b : ℕ) : Prop :=
      let x := (12*a+7*n) % (12*n)
      let y := (12*b+11*n) % (12*n)
      (12*a≠5*n ∧ 12*a≠7*n) ∧ (12*b≠5*n ∧ 12*b≠7*n) ∧
        ((0<x ∧ x<y ∧ y<6*n) ∨ (6*n<y ∧ y<x))
  let tripleCount := Nat.card {p : Fin n × Fin n × Fin n //
      let a := p.1.val
      let b := p.2.1.val
      let c := p.2.2.val
      meet a b ∧ meet b c ∧ meet c a ∧ cyclotomic n ℚ ∣
        (X^(2*a)+X^(2*b)+X^(2*c)-(X^(2*(a+b))+X^(2*(b+c))+X^(2*(c+a))))}
  let L : ℤ := match (n%120)%12 with
    | 0 => 14 | 2 | 10 => 6 | 4 | 8 => 12 | 6 => 8 | _ => 1
  let C : ℤ := match (n%120)%12 with
    | 0 => if (n%120)%120=0 then 28 else if (n%120)%120=60 then 52 else if (n%120)%24=0 then -164 else -140
    | 1 => -1 | 2 | 10 => -8 | 3 => -3 | 4 | 8 => if (n%120)%24=4 ∨ (n%120)%24=20 then -32 else -56
    | 5 => 7 | 6 => -32 | 7 => -7 | 9 => -9 | _ => 1
  4*(tripleCount:ℤ) = L*n+C


set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
theorem assemble_and_extend :
    (H1 → H2 → type_of% @OMA.S_oeis_a338124.main) ∧
    ((type_of% @OMA.S_oeis_a338124.main) ↔ ∀ n, 3 ≤ n → satisfiesQuadraticTable n) := by
  classical
  let rowDec : DecidableEq QuadraticRow := fun a b => by
    cases a with | mk m r q l c d =>
      cases b with | mk m' r' q' l' c' d' =>
        exact decidable_of_iff (m=m' ∧ r=r' ∧ q=q' ∧ l=l' ∧ c=c' ∧ d=d')
          ⟨by rintro ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩; rfl, by rintro h; cases h; simp⟩
  let active (k : ℕ) : List QuadraticRow :=
    quadraticRows.filter fun row => decide (k % row.modulus ∈ row.residues)
  let chosen (k : ℕ) : QuadraticRow :=
    (active k).head?.getD ⟨1, [], 0, 0, 0, 1⟩
  let slope (n : ℕ) : ℤ :=
    let row := chosen (n % 120)
    (4 / row.denominator) * row.linear
  let constantTerm (n : ℕ) : ℤ :=
    let row := chosen (n % 120)
    (4 / row.denominator) * row.constant
  let numerator (n : ℕ) : ℤ := 6*(n:ℤ)^2 + slope n * n + constantTerm n
  let window (f : ℕ → ℤ) (k : ℕ) : ℤ :=
    f (k+76) + f (k+72) - f (k+64) - f (k+60) - f (k+16) - f (k+12) + f (k+4) + f k

  have rows_checked (r : Fin 120) :
      active r.val = [chosen r.val] ∧
        (4 / (chosen r.val).denominator) * (chosen r.val).denominator = 4 ∧
        (4 / (chosen r.val).denominator) * (chosen r.val).quadratic = 6 := by
    revert r
    decide

  have active_mod (n : ℕ) : active (n % 120) = active n := by
    apply List.filter_congr
    intro row hr
    have h : ∀ x ∈ quadraticRows, x.modulus ∣ 120 := by decide
    rw [Nat.mod_mod_of_dvd n (h row hr)]

  have table_iff (n : ℕ) : satisfiesQuadraticTable n ↔ 4*(edgeCount n:ℤ) = numerator n := by
    let r : Fin 120 := ⟨n%120, Nat.mod_lt _ (by decide)⟩
    obtain ⟨unique,den,quad⟩ := rows_checked r
    change active (n%120) = [chosen (n%120)] at unique
    rw [active_mod] at unique
    let c := chosen (n%120)
    change 4 / c.denominator * c.denominator = 4 at den
    change 4 / c.denominator * c.quadratic = 6 at quad
    change active n = [c] at unique
    have rel : ∀ x : ℤ, 4*x = numerator n ↔ c.denominator*x =
        c.quadratic*(n:ℤ)^2 + c.linear*n+c.constant := by
      intro x
      change 4*x = 6*(n:ℤ)^2 + (4/c.denominator*c.linear)*n + (4/c.denominator*c.constant) ↔ _
      have h : 4 / c.denominator ≠ 0 := by intro hz; rw [hz] at den; norm_num at den
      have a : (4 / c.denominator) * (c.denominator*x) = 4*x := by
        rw [←mul_assoc,den]
      have b : (4 / c.denominator) * (c.quadratic * (n:ℤ)^2 + c.linear*n + c.constant) =
          6*(n:ℤ)^2 + (4/c.denominator*c.linear)*n + (4/c.denominator*c.constant) := by
        rw [mul_add,mul_add,←mul_assoc,quad,←mul_assoc]
      rw [←a,←b,mul_right_inj' h]
    constructor
    · rintro ⟨row,hr,hm,he⟩
      have hm' : row ∈ active n := by simpa [active,hr] using hm
      rw [unique,List.mem_singleton] at hm'
      subst row
      exact (rel _).2 he
    · intro h
      have hc : c ∈ active n := by rw [unique]; simp
      have hh : c ∈ quadraticRows ∧ n % c.modulus ∈ c.residues := by simpa [active] using hc
      exact ⟨c,hh.1,hh.2,(rel _).1 h⟩

  have window_checked (r : Fin 120) :
      window numerator r.val = 17280 ∧ window slope r.val = 0 := by
    revert r
    decide

  have shift (k t : ℕ) : numerator (k+120*t) =
      numerator k + 1440*t*k+86400*(t:ℤ)^2+120*t*slope k := by
    have hm : (k+120*t)%120 = k%120 := by simp [Nat.add_mul_mod_self_left]
    simp only [numerator,slope,constantTerm,hm,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat]
    ring

  have window_shift (k t : ℕ) : window numerator (k+120*t) =
      window numerator k + 120*t*window slope k := by
    have e (j : ℕ) : numerator (k+120*t+j) = numerator (k+j)+1440*t*(k+j)+86400*(t:ℤ)^2+
        120*t*slope (k+j) := by
      rw [show k+120*t+j=k+j+120*t by omega, shift]
      push_cast
      ring
    unfold window
    simp only [e,shift,Nat.cast_ofNat]
    ring

  have recurrence (k : ℕ) : window numerator k = 17280 := by
    let r : Fin 120 := ⟨k%120,Nat.mod_lt _ (by decide)⟩
    have h : k = r.val+120*(k/120) := by dsimp [r]; omega
    rw [h,window_shift,(window_checked r).1,(window_checked r).2,mul_zero,add_zero]

  let properMeeting (n i j : ℕ) : Prop :=
    let x := (12*i+7*n) % (12*n)
    let y := (12*j+11*n) % (12*n)
    (12*i≠5*n ∧ 12*i≠7*n) ∧ (12*j≠5*n ∧ 12*j≠7*n) ∧
      ((0 < x ∧ x < y ∧ y < 6*n) ∨ (6*n < y ∧ y < x))

  let pairs (n : ℕ) : ℕ :=
    Nat.card {p : Fin n × Fin n // properMeeting n p.1.val p.2.val}
  let triples (n : ℕ) : ℕ :=
    Nat.card {p : Fin n × Fin n × Fin n //
      let a := p.1.val
      let b := p.2.1.val
      let c := p.2.2.val
      properMeeting n a b ∧ properMeeting n b c ∧ properMeeting n c a ∧ cyclotomic n ℚ ∣
        (X^(2*a)+X^(2*b)+X^(2*c)-(X^(2*(a+b))+X^(2*(b+c))+X^(2*(c+a))))}

  let cut (r : ℕ) : ℤ := if r%12=0 then 1 else 0
  let pairLinear (r : ℕ) : ℤ := if r%12=0 then -26 else if r%3=0 then -6 else 0
  let pairConstant (r : ℕ) : ℤ :=
    match r%12 with
    | 0 => 60 | 1 | 11 => -3 | 3 | 9 => 3 | 5 | 7 => 9 | _ => 0

  let tripleSlope (r : ℕ) : ℤ :=
    match r%12 with
    | 0 => 14 | 2 | 10 => 6 | 4 | 8 => 12 | 6 => 8 | _ => 1

  let tripleConstant (r : ℕ) : ℤ :=
    match r%12 with
    | 0 => if r%120=0 then 28 else if r%120=60 then 52 else if r%24=0 then -164 else -140
    | 1 => -1 | 2 | 10 => -8 | 3 => -3 | 4 | 8 => if r%24=4 ∨ r%24=20 then -32 else -56
    | 5 => 7 | 6 => -32 | 7 => -7 | 9 => -9 | _ => 1

  have coefficient_check (r : Fin 120) :
      slope r.val = 24+4*cut r.val+2*pairLinear r.val-3*tripleSlope r.val ∧
      constantTerm r.val = -60*cut r.val+2*pairConstant r.val-3*tripleConstant r.val := by
    revert r
    decide

  have boundary_int (n : ℕ) (hn : 3 ≤ n) :
      (boundaryEdgeCount n:ℤ) = 3*n-6*cut (n%120) := by
    have hm : n%120%12 = n%12 := Nat.mod_mod_of_dvd _ (by decide)
    rw [chord_hits_and_boundary.2]
    by_cases h : 12 ∣ n
    · rw [if_pos h,Nat.cast_mul,Nat.cast_sub (by omega)]
      simp only [cut,hm,Nat.mod_eq_zero_of_dvd h,if_true,Nat.cast_ofNat]
      ring
    · have nz : n % 12 ≠ 0 := fun eq => h (Nat.dvd_iff_mod_eq_zero.mpr eq)
      simp [h,cut,hm,nz]

  have global_formula (h1 : H1) (h3 : H2)
      (n : ℕ) (hn : 3 ≤ n) : 4*(edgeCount n:ℤ) = numerator n := by
    obtain ⟨L,C⟩ := coefficient_check (⟨n%120,Nat.mod_lt _ (by decide)⟩ : Fin 120)
    change slope (n%120) = _ at L
    change constantTerm (n%120) = _ at C
    have SL : slope n = slope (n%120) := by simp [slope]
    have SC : constantTerm n = constantTerm (n%120) := by simp [constantTerm]
    have HC : (Nat.card (ConnectedComponents ↥(rayDrawing n \ vertices n)) : ℤ) =
        (boundaryEdgeCount n:ℤ)+3*cut (n%120)+6*(pairs n:ℤ)+cut (n%120)*((n:ℤ)-6)-3*(triples n:ℤ) := h1 n hn
    have HP : 12*(pairs n:ℤ) = 3*(n:ℤ)^2+pairLinear (n%120)*n+pairConstant (n%120) := count_pairs n hn
    have HT : 4*(triples n:ℤ) = tripleSlope (n%120)*n+tripleConstant (n%120) := by
      by_cases hp : n.Prime
      · exact count_prime_triples n hn hp
      · exact h3 n hn hp
    dsimp only [numerator]
    rw [edgeCount,if_pos hn,Nat.cast_add,SL,SC,L,C,HC,boundary_int n hn]
    linear_combination 2*HP - 3*HT

  have normalized_recurrence (n : ℕ) (hn : 78<n) :
      numerator n = 17280-numerator (n-4)+numerator (n-12)+numerator (n-16)+
        numerator (n-60)+numerator (n-64)-numerator (n-72)-numerator (n-76) := by
    have h := recurrence (n-76)
    unfold window at h
    rw [show n-76+76=n by omega,show n-76+72=n-4 by omega,show n-76+64=n-12 by omega,
      show n-76+60=n-16 by omega,show n-76+16=n-60 by omega,show n-76+12=n-64 by omega,
      show n-76+4=n-72 by omega] at h
    linarith

  have all_to_target (hall : ∀ n, 3≤n → 4*(edgeCount n:ℤ)=numerator n) :
      type_of% @OMA.S_oeis_a338124.main := by
    constructor
    · intro n hn
      have hr := normalized_recurrence n hn
      rw [←hall n (by omega),←hall (n-4) (by omega),←hall (n-12) (by omega),
        ←hall (n-16) (by omega),←hall (n-60) (by omega),←hall (n-64) (by omega),
        ←hall (n-72) (by omega),←hall (n-76) (by omega)] at hr
      linarith
    · exact fun n hn _ => (table_iff n).2 (hall n hn)

  have target_iff_all : (type_of% @OMA.S_oeis_a338124.main) ↔
      ∀ n, 3≤n → 4*(edgeCount n:ℤ)=numerator n := by
    refine ⟨?_,all_to_target⟩
    rintro ⟨hrec,htab⟩ n
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro hn
      by_cases h : n ≤ 78
      · exact (table_iff n).1 (htab n hn (by omega))
      have hr := normalized_recurrence n (by omega)
      rw [←ih (n-4) (by omega) (by omega),←ih (n-12) (by omega) (by omega),
        ←ih (n-16) (by omega) (by omega),←ih (n-60) (by omega) (by omega),
        ←ih (n-64) (by omega) (by omega),←ih (n-72) (by omega) (by omega),
        ←ih (n-76) (by omega) (by omega)] at hr
      rw [hrec n (by omega)]
      linarith
  refine ⟨fun h₁ h₂ => all_to_target (global_formula h₁ h₂),?_,?_⟩
  · exact fun h n hn => (table_iff n).2 (target_iff_all.1 h n hn)
  · exact fun h => all_to_target fun n hn => (table_iff n).1 (h n hn)

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a338124.main :=
  assemble_and_extend.1

end OMA.R_oeis_a338124_R1
