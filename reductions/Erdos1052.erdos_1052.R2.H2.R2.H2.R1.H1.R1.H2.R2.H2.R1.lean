import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R2_H2_R1_H1_R1_H2_R2

/-!
Write 2^a+1 = hq, 1+q = mpr and 1+p = nt. Modulo the common power
of two in 1+r and 1+t, one has h+1 ≡ hm(n+1). If the power of two
in n is also large, a second reduction gives h+1 ≡ hm. Equality
in the second comparison forces h = 1 and m = 2, when 3 divides q or pr.

Cancelling the four marked primes out of the odd factor budget therefore
bounds min(r,t) in terms of the residual odd factors. Any additional
support prime in these factors lies in the seed or an upper shift (H1),
or in an endpoint shift (H2).

The seed divisibility is due to @ubuwaits. The squarefree support argument
uses the lemma of @TheLittleOne1234 based on @aroth01's notes #77035 and
#77475. The truncation follows @GodGMN's primorial argument in PR #53569.
PR #90109 by @ryouiki compares dyadic shifts at two children of an exact fork.
-/

namespace OMA.R_Erdos1052_erdos_1052_R2_H2_R2_H2_R1_H1_R1_H2_R2_H2_R1

open scoped BigOperators

/-- A common divisor of the two endpoint shifts and the dyadic seed power
divides the residual expression in the three upper cofactors. -/
theorem fork_congruence {a q p r t h m n d : ℕ}
    (seed : 2^a + 1 = q*h) (fork : 1+q = m*p*r) (edge : 1+p = n*t)
    (da : d ∣ 2^a) (dr : d ∣ 1+r) (dt : d ∣ 1+t) :
    h+1 ≡ h*m*(n+1) [MOD d] := by
  have za := (ZMod.natCast_eq_zero_iff _ d).mpr da
  have zr := (ZMod.natCast_eq_zero_iff _ d).mpr dr
  have zt := (ZMod.natCast_eq_zero_iff _ d).mpr dt
  have zs := congrArg (fun x : ℕ => (x : ZMod d)) seed
  have zf := congrArg (fun x : ℕ => (x : ZMod d)) fork
  have ze := congrArg (fun x : ℕ => (x : ZMod d)) edge
  push_cast at za zr zt zs zf ze
  have rr : (r : ZMod d) = -1 := by linear_combination zr
  have tt : (t : ZMod d) = -1 := by linear_combination zt
  rw [tt] at ze
  have pp : (p : ZMod d) = -(n : ZMod d)-1 := by linear_combination ze
  rw [pp, rr] at zf
  have qq : (q : ZMod d) = m*((n : ZMod d)+1)-1 := by linear_combination zf
  rw [qq, za] at zs
  apply (ZMod.natCast_eq_natCast_iff _ _ _).mp
  push_cast
  linear_combination zs

private theorem shift_exponent_le {a x : ℕ} (ha : 2 ≤ a) (hx : x ≤ 2^a+1) :
    (1+x).factorization 2 ≤ a := by
  by_contra! h
  have lo : 2^(a+1) ≤ ordProj[2] (1+x) :=
    Nat.pow_le_pow_right (by decide : 0 < 2) h
  have bound := lo.trans (Nat.ordProj_le 2 (by omega))
  have four : 2^2 ≤ (2:ℕ)^a := Nat.pow_le_pow_right (by decide) ha
  rw [pow_succ] at bound
  omega

/-- The residual odd budget bounds the endpoints independently of the seed
exponent. The intermediate dyadic part improves the bound when it is small. -/
theorem bounded_residual_fork {a q p r t h j k D : ℕ}
    (ha : 2 ≤ a) (rq : r ≤ q) (tp : t < p)
    (qp : q.Prime) (pp : p.Prime) (rp : r.Prime)
    (seed : 2^a+1 = q*h)
    (fork : ordCompl[2] (1+q) = p*r*j) (edge : ordCompl[2] (1+p) = t*k)
    (budget : h*j*k*(ordCompl[2] (1+r)*ordCompl[2] (1+t)) ≤ D) :
    let F := (D+1)*D
    min r t ≤ (min (ordProj[2] (1+p)) F + 1)*F := by
  intro F
  let v := (1+p).factorization 2
  let m := ordProj[2] (1+q) * j
  let n := ordProj[2] (1+p) * k
  have qeq : 1+q = m*p*r := by
    calc
      1+q = ordProj[2] (1+q) * ordCompl[2] (1+q) := (Nat.ordProj_mul_ordCompl_eq_self ..).symm
      _ = _ := by rw [fork]; dsimp [m]; ring
  have peq : 1+p = n*t := by
    calc
      1+p = ordProj[2] (1+p) * ordCompl[2] (1+p) := (Nat.ordProj_mul_ordCompl_eq_self ..).symm
      _ = _ := by rw [edge]; dsimp [n]; ring
  have hpos : 0 < h := Nat.pos_of_dvd_of_pos (seed ▸ dvd_mul_left h q) (by positivity)
  have qsmall : q ≤ 2^a+1 := Nat.le_of_dvd (by positivity) ⟨h,seed⟩
  have qv := shift_exponent_le ha qsmall
  have rootDiv : ordProj[2] (1+q) ∣ 1+h := by
    have both : ordProj[2] (1+q) ∣ 2^a + (1+h) := by
      rw [← Nat.add_assoc, seed, show q*h+h = (1+q)*h by ring]
      exact dvd_mul_of_dvd_left (Nat.ordProj_dvd ..) _
    exact (Nat.dvd_add_iff_right (Nat.pow_dvd_pow 2 qv)).mpr both
  have mBound : m ≤ (h+1)*j := Nat.mul_le_mul_right j (by
    simpa [Nat.add_comm] using Nat.le_of_dvd (by omega : 0 < 1+h) rootDiv)
  have mpos : 1 ≤ m := by
    by_contra! hm
    simp [show m = 0 by omega] at qeq
  have nTwo : 2 ≤ n := by
    by_contra! hn
    have low := Nat.mul_le_mul_right t (show n ≤ 1 by omega)
    rw [← peq, one_mul] at low
    omega
  have jpos : 0 < j := by
    by_contra! hj
    simp [m, show j = 0 by omega] at mpos
  have kpos : 0 < k := by
    by_contra! hk
    simp [n, show k = 0 by omega] at nTwo
  let e := min ((1+r).factorization 2) ((1+t).factorization 2)
  have er : e ≤ (1+r).factorization 2 := min_le_left ..
  have et : e ≤ (1+t).factorization 2 := min_le_right ..
  have cong := fork_congruence seed qeq peq
    (Nat.pow_dvd_pow 2 (er.trans (shift_exponent_le ha (rq.trans qsmall))))
    ((Nat.pow_dvd_pow 2 er).trans (Nat.ordProj_dvd (1+r) 2))
    ((Nat.pow_dvd_pow 2 et).trans (Nat.ordProj_dvd (1+t) 2))
  have gapPos : h+1 < h*m*(n+1) := by
    have hm : h ≤ h*m := Nat.le_mul_of_pos_right _ mpos
    have lower := Nat.mul_le_mul hm (show 3 ≤ n+1 by omega)
    omega
  have gapLe := Nat.le_of_dvd (Nat.sub_pos_of_lt gapPos) cong.dvd'
  have dyadic : 2^e ≤ h*((h+1)*j)*((2^v+1)*k) := by
    have step : n+1 ≤ (2^v+1)*k := by
      change 2^v*k+1 ≤ _
      rw [Nat.add_mul, one_mul]
      omega
    exact (gapLe.trans (Nat.sub_le ..)).trans
      (Nat.mul_le_mul (Nat.mul_le_mul_left h mBound) step)
  let R := ordCompl[2] (1+r)
  let T := ordCompl[2] (1+t)
  have Rpos : 0 < R := Nat.ordCompl_pos 2 (by omega)
  have Tpos : 0 < T := Nat.ordCompl_pos 2 (by omega)
  have hD : h ≤ D := by
    calc
      h ≤ h*(j*k*(R*T)) := Nat.le_mul_of_pos_right _ (by positivity)
      _ = h*j*k*(R*T) := by ring
      _ ≤ D := budget
  have ends : min r t ≤ 2^e*(R*T) := by
    rcases le_total ((1+r).factorization 2) ((1+t).factorization 2) with hrt | htr
    · have eq : 2^e*R = 1+r := by
        simpa only [e, min_eq_left hrt, R] using Nat.ordProj_mul_ordCompl_eq_self (1+r) 2
      have grow := Nat.mul_le_mul_left (2^e) (Nat.le_mul_of_pos_right R Tpos)
      omega
    · have eq : 2^e*T = 1+t := by
        simpa only [e, min_eq_right htr, T] using Nat.ordProj_mul_ordCompl_eq_self (1+t) 2
      have grow := Nat.mul_le_mul_left (2^e) (Nat.le_mul_of_pos_left T Rpos)
      omega
  by_cases vSmall : 2^v ≤ F
  · change min r t ≤ (min (2^v) F + 1)*F
    rw [min_eq_left vSmall]
    calc
      min r t ≤ 2^e*(R*T) := ends
      _ ≤ (h*((h+1)*j)*((2^v+1)*k))*(R*T) := Nat.mul_le_mul_right _ dyadic
      _ = (2^v+1)*((h+1)*(h*j*k*(R*T))) := by ring
      _ ≤ (2^v+1)*F := Nat.mul_le_mul_left _ (Nat.mul_le_mul (by omega) budget)
  change min r t ≤ (min (2^v) F + 1)*F
  rw [min_eq_right (le_of_lt (lt_of_not_ge vSmall))]
  have Fbig : 2 ≤ F := Nat.mul_le_mul (show 2 ≤ D+1 by omega) (show 1 ≤ D by omega)
  by_cases tiny : min r t ≤ 3
  · exact tiny.trans (by
      have lower := Nat.mul_le_mul (show 3 ≤ F+1 by omega) (show 1 ≤ F by omega)
      omega)
  have rbig : 3 < r := by omega
  have pbig : 3 < p := by omega
  have qbig : 3 < q := by omega
  have mTwo : 2 ≤ m := by
    by_contra! hm
    have eq : 1+q = p*r := by simpa only [show m = 1 by omega, one_mul] using qeq
    have oq := Nat.odd_iff.mp (qp.odd_of_ne_two (by omega))
    have opr := Nat.odd_iff.mp ((pp.odd_of_ne_two (by omega)).mul (rp.odd_of_ne_two (by omega)))
    omega
  -- The only vanishing gap has h = 1 and m = 2. Then 3 divides q or pr.
  have nonzeroGap : h+1 < h*m := by
    by_contra! le
    have twice := Nat.mul_le_mul_left h mTwo
    have hOne : h = 1 := by omega
    have mEq : m = 2 := by simp only [hOne, one_mul] at le; omega
    have qEq : 2^a+1 = q := by simpa only [hOne, mul_one] using seed
    have three : Nat.Prime 3 := by decide
    have avoids {x : ℕ} (xp : x.Prime) (big : 3 < x) : ¬3 ∣ x := fun d =>
      (ne_of_lt big) ((Nat.prime_dvd_prime_iff_eq three xp).mp d)
    have noPower : ¬3 ∣ (2:ℕ)^a := fun d => (by decide : ¬3 ∣ 2) (three.dvd_of_dvd_pow d)
    have noQ := avoids qp qbig
    have qThree : 3 ∣ 1+q := by omega
    rw [qeq, mEq] at qThree
    rcases three.dvd_mul.mp qThree with first | last
    · exact (three.dvd_mul.mp first).elim (by decide : ¬3 ∣ 2) (avoids pp pbig)
    · exact avoids rp rbig last
  have hjD : h*j ≤ D := by
    calc
      h*j ≤ (h*j)*(k*(R*T)) := Nat.le_mul_of_pos_right _ (by positivity)
      _ = h*j*k*(R*T) := by ring
      _ ≤ D := budget
  have hmF : h*m ≤ F := calc
    h*m ≤ h*((h+1)*j) := Nat.mul_le_mul_left _ mBound
    _ = (h+1)*(h*j) := by ring
    _ ≤ (D+1)*D := Nat.mul_le_mul (by omega) hjD
  let d := 2^(min e v)
  have dn : d ∣ n := dvd_mul_of_dvd_left (Nat.pow_dvd_pow 2 (min_le_right e v)) k
  have unit : n+1 ≡ 1 [MOD d] := by
    simpa only [zero_add] using (Nat.modEq_zero_iff_dvd.mpr dn).add_right 1
  have collapse : h+1 ≡ h*m [MOD d] :=
    (cong.of_dvd (Nat.pow_dvd_pow 2 (min_le_left e v))).trans
      (by simpa only [mul_one] using unit.mul_left (h*m))
  have cut : d ≤ F := (Nat.le_of_dvd (Nat.sub_pos_of_lt nonzeroGap) collapse.dvd').trans
    ((Nat.sub_le ..).trans hmF)
  have eSmall : 2^e ≤ F := by
    rcases le_total e v with he | hv
    · simpa only [d, min_eq_left he] using cut
    · exact (vSmall (by simpa only [d, min_eq_right hv] using cut)).elim
  have endsBudget : R*T ≤ D := (Nat.le_mul_of_pos_left _ (show 0 < h*j*k by positivity)).trans budget
  have DF : D ≤ F := Nat.le_mul_of_pos_left D (by omega : 0 < D+1)
  calc
    min r t ≤ 2^e*(R*T) := ends
    _ ≤ F*D := Nat.mul_le_mul eSmall endsBudget
    _ ≤ (F+1)*F := Nat.mul_le_mul (by omega) DF

private theorem residual_budget {a q p r t c h j k : ℕ} {S : Finset ℕ}
    (qs : q ∈ S) (ps : p ∈ S) (rs : r ∈ S) (ts : t ∈ S)
    (pq : p < q) (rq : r < q) (tp : t < p) (pr : p ≠ r) (rt : r ≠ t)
    (positive : ∀ z ∈ S, 0 < z)
    (seed : 2^a+1 = q*h)
    (fork : ordCompl[2] (1+q) = p*r*j) (edge : ordCompl[2] (1+p) = t*k)
    (full : (2^a+1)*(∏ z ∈ S, ordCompl[2] (1+z)) ∣ c*∏ z ∈ S, z) :
    h*j*k*(ordCompl[2] (1+r)*ordCompl[2] (1+t)) ∣
      c*∏ z ∈ S \ {q,p,r,t}, z := by
  let A : Finset ℕ := {q,p,r,t}
  have sub : A ⊆ S := by simp [A, Finset.insert_subset_iff, qs, ps, rs, ts]
  have four (f : ℕ → ℕ) : ∏ z ∈ A, f z = f q * f p * f r * f t := by
    simp [A, ne_of_gt pq, ne_of_gt rq, ne_of_gt (tp.trans pq), pr, ne_of_gt tp, rt, mul_assoc]
  have selected := (Nat.mul_dvd_mul_left (2^a+1)
    (Finset.prod_dvd_prod_of_subset A S (fun z => ordCompl[2] (1+z)) sub)).trans full
  have common : 0 < q*p*r*t :=
    Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (positive q qs) (positive p ps)) (positive r rs))
      (positive t ts)
  apply (Nat.mul_dvd_mul_iff_left common).mp
  calc
    q*p*r*t * (h*j*k*(ordCompl[2] (1+r)*ordCompl[2] (1+t))) =
        (2^a+1)*(∏ z ∈ A, ordCompl[2] (1+z)) := by
          rw [four, seed, fork, edge]
          ring
    _ ∣ c*∏ z ∈ S, z := selected
    _ = q*p*r*t*(c*∏ z ∈ S \ A, z) := by
      rw [← Finset.prod_sdiff sub (f := fun z : ℕ => z), four]
      ring

private theorem truncate_budget {W c B : ℕ} {S : Finset ℕ}
    (cp : 0 < c) (prime : ∀ z ∈ S, z.Prime)
    (budget : W ∣ c*∏ z ∈ S, z)
    (small : ∀ z ∈ S, z ∣ W → z ≤ B) : W ≤ c*primorial B := by
  let T := S.filter (fun z => z ≤ B)
  have sub : T ⊆ S := Finset.filter_subset ..
  have cop : W.Coprime (∏ z ∈ S \ T, z) := by
    apply Nat.coprime_prod_right_iff.mpr
    intro z hz
    obtain ⟨zs, outside⟩ := Finset.mem_sdiff.mp hz
    exact ((prime z zs).coprime_iff_not_dvd.mpr (fun zw =>
      outside (Finset.mem_filter.mpr ⟨zs,small z zs zw⟩))).symm
  have keep : W ∣ c*∏ z ∈ T, z := cop.dvd_of_dvd_mul_right (by
    rwa [mul_assoc, mul_comm (∏ z ∈ T, z), Finset.prod_sdiff sub])
  apply Nat.le_of_dvd (Nat.mul_pos cp (primorial_pos B))
  apply keep.trans (Nat.mul_dvd_mul_left c ?_)
  apply Finset.prod_dvd_prod_of_subset T ((Finset.range (B+1)).filter Nat.Prime)
  intro z hz
  obtain ⟨zs,le⟩ := Finset.mem_filter.mp hz
  exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), prime z zs⟩

/-- An additional support prime in the seed, the fork shift, or the
intermediate shift. -/
def H1 : Prop :=
  ∀ c : ℕ, Odd c → (∀ s ∈ c.primeFactors, 2 ≤ c.factorization s) →
    ∀ M K : ℕ, ∃ B : ℕ, ∀ a : ℕ, ∀ S : Finset ℕ,
      let b := 2^a*c
      let u := ∏ s ∈ b.primeFactors, (1+s^b.factorization s)
      5 ≤ a → 4 ≤ S.card → S ⊆ Finset.Icc 3 u →
      (∀ s ∈ S, s.Prime ∧ ¬s ∣ b) →
      u*(∏ s ∈ S, (1+s)) = (2*b)*(∏ s ∈ S, s) →
      ∀ q ∈ S, q ∣ 2^a+1 →
      (∀ ell : ℕ, ell.Prime → ell ∣ a/(orderOf (2 : ZMod q)/2) → ell ≤ M) →
      ∀ p r : ℕ, p.Prime → r.Prime → p ∈ S → r ∈ S → p ≠ r → p*r ∣ 1+q →
      (1+p).factorization 2 ≤ K → ∀ t ∈ S, t ∣ 1+p →
      ∀ z ∈ S \ {q,p,r,t}, z ∣ (2^a+1)*(1+q)*(1+p) → min (min r t) z ≤ B

/-- An additional support prime below either of the two marked endpoints. -/
def H2 : Prop :=
  ∀ c : ℕ, Odd c → (∀ s ∈ c.primeFactors, 2 ≤ c.factorization s) →
    ∀ M K : ℕ, ∃ B : ℕ, ∀ a : ℕ, ∀ S : Finset ℕ,
      let b := 2^a*c
      let u := ∏ s ∈ b.primeFactors, (1+s^b.factorization s)
      5 ≤ a → 4 ≤ S.card → S ⊆ Finset.Icc 3 u →
      (∀ s ∈ S, s.Prime ∧ ¬s ∣ b) →
      u*(∏ s ∈ S, (1+s)) = (2*b)*(∏ s ∈ S, s) →
      ∀ q ∈ S, q ∣ 2^a+1 →
      (∀ ell : ℕ, ell.Prime → ell ∣ a/(orderOf (2 : ZMod q)/2) → ell ≤ M) →
      ∀ p r : ℕ, p.Prime → r.Prime → p ∈ S → r ∈ S → p ≠ r → p*r ∣ 1+q →
      (1+p).factorization 2 ≤ K → ∀ t ∈ S, t ∣ 1+p →
      ∀ z ∈ S \ {q,p,r,t}, z ∣ (1+r)*(1+t) → min (min r t) z ≤ B

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R2_H2_R2_H2_R1_H1_R1_H2_R2.H2 := by
  intro upper lower c hc powerful M K
  obtain ⟨B₁, top⟩ := upper c hc powerful M K
  obtain ⟨B₂, bot⟩ := lower c hc powerful M K
  let B := max B₁ B₂
  let D := c*primorial B
  let F := (D+1)*D
  refine ⟨max B ((min (2^K) F+1)*F), ?_⟩
  intro a S b u ha card box prime bal q qs seed smooth p r pp rp ps rs pr pair val t ts td
  by_cases small : min r t ≤ B
  · exact small.trans (le_max_left ..)
  have upperBound := top a S ha card box prime bal q qs seed smooth p r pp rp ps rs pr pair val t ts td
  have lowerBound := bot a S ha card box prime bal q qs seed smooth p r pp rp ps rs pr pair val t ts td
  have odd (z : ℕ) (zs : z ∈ S) : Odd z :=
    (prime z zs).1.odd_of_ne_two (by have := (Finset.mem_Icc.mp (box zs)).1; omega)
  have down {x y : ℕ} (xs : x ∈ S) (ys : y ∈ S) (d : x ∣ 1+y) : x < y := by
    have le := Nat.le_of_dvd (by omega : 0 < 1+y) d
    have ox := Nat.odd_iff.mp (odd x xs)
    have oy := Nat.odd_iff.mp (odd y ys)
    have ne : x ≠ y := by
      rintro rfl
      exact (prime x xs).1.not_dvd_one ((Nat.dvd_add_iff_left (dvd_refl x)).mpr d)
    omega
  have rd := (dvd_mul_left r p).trans pair
  have pq := down ps qs ((dvd_mul_right p r).trans pair)
  have rq := down rs qs rd
  have tp := down ts ps td
  have rt : r ≠ t := by
    intro eq
    have twice := Nat.mul_dvd_mul rd (show r ∣ 1+p by simpa only [eq] using td)
    have sub : ({q,p} : Finset ℕ) ⊆ S := by simp [Finset.insert_subset_iff, qs, ps]
    have part := Finset.prod_dvd_prod_of_subset {q,p} S (fun x => 1+x) sub
    simp only [Finset.prod_insert (Finset.notMem_singleton.mpr (ne_of_gt pq)),
      Finset.prod_singleton] at part
    have rc := OMA.R_Erdos1052_erdos_1052_R2_H2_R2_H2_R1.odd_sq_dvd_lhs_dvd_core
      prime bal rp (by have := (Finset.mem_Icc.mp (box rs)).1; omega)
      (by simpa only [pow_two] using (twice.trans part).mul_left u)
    exact (prime r rs).2 (dvd_mul_of_dvd_right rc _)
  have oddPR := (odd p ps).mul (odd r rs)
  have oddFork := Nat.dvd_ordCompl_of_dvd_not_dvd pair (Nat.not_even_iff_odd.mpr oddPR ∘
    even_iff_two_dvd.mpr)
  have oddEdge := Nat.dvd_ordCompl_of_dvd_not_dvd td (Nat.not_even_iff_odd.mpr (odd t ts) ∘
    even_iff_two_dvd.mpr)
  obtain ⟨h,hs⟩ := seed
  obtain ⟨j,hj⟩ := oddFork
  obtain ⟨k,hk⟩ := oddEdge
  have full := OMA.R_Erdos1052_erdos_1052_R2_H2_R2.seed_divisibility (by omega : 0 < a) hc S bal
  have budget := residual_budget qs ps rs ts pq rq tp pr rt (fun z zs => (prime z zs).1.pos)
    hs hj hk full
  have H : h ∣ 2^a+1 := hs ▸ dvd_mul_left h q
  have J : j ∣ 1+q := (hj ▸ dvd_mul_left j (p*r)).trans (Nat.ordCompl_dvd _ _)
  have intermediate : k ∣ 1+p := (hk ▸ dvd_mul_left k t).trans (Nat.ordCompl_dvd _ _)
  have up := Nat.mul_dvd_mul (Nat.mul_dvd_mul H J) intermediate
  have lo := Nat.mul_dvd_mul (Nat.ordCompl_dvd (1+r) 2) (Nat.ordCompl_dvd (1+t) 2)
  have cap := truncate_budget (B := B) hc.pos (fun z zs =>
    (prime z (Finset.mem_sdiff.mp zs).1).1) budget (by
      intro z zs zw
      have zp := (prime z (Finset.mem_sdiff.mp zs).1).1
      rcases zp.dvd_mul.mp zw with zu | zl
      · have ub := (upperBound z zs (zu.trans up)).trans (le_max_left B₁ B₂)
        change min (min r t) z ≤ B at ub
        omega
      · have lb := (lowerBound z zs (zl.trans lo)).trans (le_max_right B₁ B₂)
        change min (min r t) z ≤ B at lb
        omega)
  have localBound := bounded_residual_fork (by omega) rq.le tp (prime q qs).1 pp rp hs hj hk cap
  have vBound : min (ordProj[2] (1+p)) F ≤ min (2^K) F :=
    min_le_min_right _ (Nat.pow_le_pow_right (by decide : 0 < 2) val)
  exact (localBound.trans (Nat.mul_le_mul_right F (Nat.add_le_add_right vBound 1))).trans
    (le_max_right ..)

end OMA.R_Erdos1052_erdos_1052_R2_H2_R2_H2_R1_H1_R1_H2_R2_H2_R1
