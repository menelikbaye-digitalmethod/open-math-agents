import OMAReductions.R_Erdos402_erdos_402_variants_equality_R1

/-!
# Reduction of the large-cardinality step of Erdős 402

Balasubramanian and Soundararajan, *On a conjecture of R. L. Graham*,
Acta Arith. 75 (1996), §§2, 4–6. The three public subproblems at the end
are the Dusart theta estimate, two finite theta inequalities of Büthe,
and the upper bound for the divisor count at maximal repeat height.

Prime windows, finite counts and repeat data are local to each lemma.
A repeat is represented by the tuple (p, a, d, e), in that order.
Credit: @retiredrats. Left to Solve progress notes #466222, #476259, #486206.
-/

namespace OMA.R_Erdos402_erdos_402_variants_equality_R1_H2_R1.Analytic

private lemma gcd_exp {a b : ℕ} (ha : 0 < a) (hb : 0 < b) (q : ℕ) :
    (a.gcd b).factorization q = min (a.factorization q) (b.factorization q) := by
  rw [Nat.factorization_gcd ha.ne' hb.ne', Finsupp.inf_apply]

private lemma coprime_exp {a b : ℕ} (ha : 0 < a) (hb : 0 < b) (h : a.Coprime b) (q : ℕ) :
    min (a.factorization q) (b.factorization q) = 0 := by
  rw [← gcd_exp ha hb, h.gcd_eq_one]
  simp

/-- At a prime, the four corner exponents are a permutation of 0, i, j, i+j.
Taking gcds with r caps the largest exponent at the exponent of r. -/
theorem four_gcd_dvd {a b u v r : ℕ} (ha : 0 < a) (hb : 0 < b)
    (hu : 0 < u) (hv : 0 < v) (hr : 0 < r) (hab : a.Coprime b) (huv : u.Coprime v) :
    (r.gcd (a*u) * r.gcd (a*v)) * (r.gcd (b*u) * r.gcd (b*v)) ∣ r * (a*b*u*v) := by
  have pos (k : ℕ) : 0 < r.gcd k := Nat.gcd_pos_of_pos_left _ hr
  apply (Nat.factorization_le_iff_dvd (by positivity) (by positivity)).mp
  intro q
  have hab' := coprime_exp ha hb hab q
  have huv' := coprime_exp hu hv huv q
  simp (disch := positivity) only [Nat.factorization_mul, Finsupp.add_apply, gcd_exp]
  omega

private lemma cross_dvd {a b u v : ℕ} (ha : 0 < a) (hb : 0 < b)
    (hu : 0 < u) (hv : 0 < v) (hab : a.Coprime b) :
    (a*u).gcd (b*v) * (a*v).gcd (b*u) ∣ u*v := by
  have h₁ := Nat.gcd_pos_of_pos_left (b*v) (Nat.mul_pos ha hu)
  have h₂ := Nat.gcd_pos_of_pos_left (b*u) (Nat.mul_pos ha hv)
  apply (Nat.factorization_le_iff_dvd (by positivity) (by positivity)).mp
  intro q
  have hab' := coprime_exp ha hb hab q
  simp (disch := positivity) only [Nat.factorization_mul, Finsupp.add_apply, gcd_exp]
  omega

private lemma scale_iff :
    let Compatible (n x y : ℕ) : Prop := x ≤ n * x.gcd y ∧ y ≤ n * x.gcd y
    ∀ {n x y s : ℕ},
      0 < s →
      (Compatible n (s*x) (s*y) ↔ Compatible n x y) := by
  intro Compatible n x y s hs
  simp only [Compatible, Nat.gcd_mul_left, ← Nat.mul_left_comm s n, Nat.mul_le_mul_left_iff hs]

private lemma lower_multiplier :
    let Compatible (n x y : ℕ) : Prop := x ≤ n * x.gcd y ∧ y ≤ n * x.gcd y
    ∀ {n a b u v : ℕ},
      0 < a →
      0 < b →
      0 < u →
      0 < v →
      a.Coprime b →
      Compatible n (a*u) (b*v) →
      Compatible n (a*v) (b*u) →
      a*b*v ≤ n^2*u := by
  intro Compatible n a b u v ha hb hu hv hab h₁ h₂
  apply Nat.le_of_mul_le_mul_right _ hv
  calc
    a*b*v*v = (b*v)*(a*v) := by ring
    _ ≤ (n*(a*u).gcd (b*v))*(n*(a*v).gcd (b*u)) := Nat.mul_le_mul h₁.2 h₂.1
    _ = n^2*((a*u).gcd (b*v)*(a*v).gcd (b*u)) := by ring
    _ ≤ n^2*(u*v) := Nat.mul_le_mul_left _ (Nat.le_of_dvd (by positivity) (cross_dvd ha hb hu hv hab))
    _ = _ := by ring

/-- Four simultaneous quotient bounds, with the common scale divided out. -/
private lemma reduced_grid :
    let Compatible (n x y : ℕ) : Prop := x ≤ n * x.gcd y ∧ y ≤ n * x.gcd y
    ∀ {n a b u v r t : ℕ},
      0 < a →
      0 < b →
      0 < u →
      0 < v →
      0 < r →
      a.Coprime b →
      u.Coprime v →
      r.Coprime t →
      (∀ i ∈ ({a,b} : Finset ℕ), ∀ j ∈ ({u,v} : Finset ℕ), Compatible n r (t*(i*j))) →
      t^6 * (a*b*u*v) ≤ n^8 := by
  intro Compatible n a b u v r t ha hb hu hv hr hab huv hrt H
  let K := a*b*u*v
  let P := (r.gcd (a*u) * r.gcd (a*v)) * (r.gcd (b*u) * r.gcd (b*v))
  have hK : 0 < K := by dsimp [K]; positivity
  have hP : P ≤ r*K := Nat.le_of_dvd (by positivity) (four_gcd_dvd ha hb hu hv hr hab huv)
  have pair (i) (hi : i ∈ ({a,b} : Finset ℕ)) (j) (hj : j ∈ ({u,v} : Finset ℕ)) :
      r ≤ n*r.gcd (i*j) ∧ t*(i*j) ≤ n*r.gcd (i*j) := by
    simpa only [Compatible, hrt.symm.gcd_mul_left_cancel_right] using H i hi j hj
  have h₁ := pair a (by simp) u (by simp)
  have h₂ := pair a (by simp) v (by simp)
  have h₃ := pair b (by simp) u (by simp)
  have h₄ := pair b (by simp) v (by simp)
  have left : r^4 ≤ n^4*P := by
    dsimp [P]
    convert Nat.mul_le_mul (Nat.mul_le_mul h₁.1 h₂.1) (Nat.mul_le_mul h₃.1 h₄.1) using 1 <;> ring
  have right : t^4*K^2 ≤ n^4*P := by
    dsimp [K,P]
    convert Nat.mul_le_mul (Nat.mul_le_mul h₁.2 h₂.2) (Nat.mul_le_mul h₃.2 h₄.2) using 1 <;> ring
  have rbound : r^3 ≤ n^4*K := by
    apply Nat.le_of_mul_le_mul_right _ hr
    calc
      r^3*r = r^4 := by ring
      _ ≤ n^4*(r*K) := left.trans (Nat.mul_le_mul_left _ hP)
      _ = _ := by ring
  have tbound : t^4*K ≤ n^4*r := by
    apply Nat.le_of_mul_le_mul_right _ hK
    calc
      t^4*K*K = t^4*K^2 := by ring
      _ ≤ n^4*(r*K) := right.trans (Nat.mul_le_mul_left _ hP)
      _ = _ := by ring
  apply (Nat.pow_le_pow_iff_left (by decide : 2 ≠ 0)).mp
  apply Nat.le_of_mul_le_mul_right _ hK
  calc
    (t^6 * K)^2 * K = (t^4*K)^3 := by ring
    _ ≤ (n^4*r)^3 := Nat.pow_le_pow_left tbound _
    _ = n^12*r^3 := by ring
    _ ≤ n^12*(n^4*K) := Nat.mul_le_mul_left _ rbound
    _ = _ := by ring

/-- Cubic denominator estimate for a repeated pair, before any choice of prime. -/
theorem grid_denominator_bound :
    let Compatible (n x y : ℕ) : Prop := x ≤ n * x.gcd y ∧ y ≤ n * x.gcd y
    ∀ {n a b u v s x : ℕ},
      0 < a →
      0 < b →
      0 < u →
      0 < v →
      0 < x →
      a.Coprime b →
      u.Coprime v →
      Compatible n (a*u) (b*v) →
      Compatible n (a*v) (b*u) →
      (∀ i ∈ ({a,b} : Finset ℕ), ∀ j ∈ ({u,v} : Finset ℕ), Compatible n x (s*(i*j))) →
      (s / x.gcd s)^3 * (a*b*v) ≤ n^5 := by
  intro Compatible n a b u v s x ha hb hu hv hx hab huv h₁ h₂ H
  let g := x.gcd s
  let r := x/g
  let t := s/g
  have hg : 0 < g := Nat.gcd_pos_of_pos_left _ hx
  have gx : g*r = x := Nat.mul_div_cancel' (Nat.gcd_dvd_left ..)
  have gs : g*t = s := Nat.mul_div_cancel' (Nat.gcd_dvd_right ..)
  have hr : 0 < r := Nat.div_pos (Nat.le_of_dvd hx (Nat.gcd_dvd_left ..)) hg
  have red : t^6*(a*b*u*v) ≤ n^8 := by
    apply reduced_grid ha hb hu hv hr hab huv (Nat.coprime_div_gcd_div_gcd hg)
    intro i hi j hj
    apply (scale_iff hg).mp
    change Compatible n (g*r) (g*(t*(i*j)))
    rw [gx, ← Nat.mul_assoc g t, gs]
    exact H i hi j hj
  have mult := lower_multiplier ha hb hu hv hab h₁ h₂
  apply (Nat.pow_le_pow_iff_left (by decide : 2 ≠ 0)).mp
  calc
    (t^3*(a*b*v))^2 = (t^6*(a*b*v))*(a*b*v) := by ring
    _ ≤ (t^6*(a*b*v))*(n^2*u) := Nat.mul_le_mul_left _ mult
    _ = (t^6*(a*b*u*v))*n^2 := by ring
    _ ≤ n^8*n^2 := Nat.mul_le_mul_right _ red
    _ = _ := by ring

private lemma compatible_symm :
    let Compatible (n x y : ℕ) : Prop := x ≤ n * x.gcd y ∧ y ≤ n * x.gcd y
    ∀ {n x y : ℕ},
      Compatible n x y →
      Compatible n y x := by
  intro Compatible n x y h
  simpa only [Compatible, Nat.gcd_comm y x] using And.intro h.2 h.1

/-- Primes absent from the row labels cannot occur in the column multipliers
when the row label a is sufficiently close to n (the use of Lemma 2.3 in §4). -/
private lemma not_dvd_columns :
    let Compatible (n x y : ℕ) : Prop := x ≤ n * x.gcd y ∧ y ≤ n * x.gcd y
    ∀ {n a b u v q : ℕ},
      0 < a →
      0 < b →
      0 < u →
      0 < v →
      a.Coprime b →
      u.Coprime v →
      q.Prime →
      ¬ q ∣ a*b →
      n^2 < 2*a^2 →
      Compatible n (a*u) (b*v) →
      Compatible n (a*v) (b*u) →
      ¬ q ∣ u*v := by
  intro Compatible n a b u v q ha hb hu hv hab huv hq hqab hclose h₁ h₂ hd
  let G := (a*u).gcd (b*v) * (a*v).gcd (b*u)
  have Gpos : 0 < G := Nat.mul_pos (Nat.gcd_pos_of_pos_left _ (Nat.mul_pos ha hu))
    (Nat.gcd_pos_of_pos_left _ (Nat.mul_pos ha hv))
  have duv : G ∣ u*v := cross_dvd ha hb hu hv hab
  have dab : G ∣ a*b := by
    simpa only [G, Nat.mul_comm u a, Nat.mul_comm v b, Nat.mul_comm u b, Nat.mul_comm v a,
      Nat.gcd_comm (b*u) (a*v)] using cross_dvd hu hv ha hb huv
  have cop := hq.coprime_iff_not_dvd.mpr (fun d => hqab (d.trans dab))
  have le := Nat.le_of_dvd (Nat.mul_pos hu hv) (cop.mul_dvd_of_dvd_of_dvd hd duv)
  have cost : a^2*q ≤ n^2 := by
    apply Nat.le_of_mul_le_mul_right _ Gpos
    calc
      a^2*q*G = a^2*(q*G) := by ring
      _ ≤ a^2*(u*v) := Nat.mul_le_mul_left _ le
      _ = (a*u)*(a*v) := by ring
      _ ≤ _ := Nat.mul_le_mul h₁.1 h₂.1
      _ = n^2*G := by dsimp [G]; ring
  have := Nat.mul_le_mul_right (a^2) hq.two_le
  rw [Nat.mul_comm q] at this
  omega

private lemma prime_scale_bound :
    let Compatible (n x y : ℕ) : Prop := x ≤ n * x.gcd y ∧ y ≤ n * x.gcd y
    ∀ {n a b u v s x q : ℕ},
      0 < a →
      0 < b →
      0 < u →
      0 < v →
      0 < s →
      0 < x →
      a.Coprime b →
      u.Coprime v →
      q.Prime →
      q ∣ s →
      ¬ q ∣ x →
      Compatible n (a*u) (b*v) →
      Compatible n (a*v) (b*u) →
      (∀ i ∈ ({a,b} : Finset ℕ), ∀ j ∈ ({u,v} : Finset ℕ), Compatible n x (s*(i*j))) →
      q^3*(a*b*v) ≤ n^5 := by
  intro Compatible n a b u v s x q ha hb hu hv hs hx hab huv hq hqs hqx h₁ h₂ H
  have hdiv := Nat.gcd_dvd_right x s
  have hd : q ∣ s / x.gcd s := by
    have dvd : q ∣ x.gcd s * (s / x.gcd s) := by rwa [Nat.mul_div_cancel' hdiv]
    exact (hq.dvd_mul.mp dvd).resolve_left (fun h => hqx (h.trans (Nat.gcd_dvd_left ..)))
  have hpos := Nat.div_pos (Nat.le_of_dvd hs hdiv) (Nat.gcd_pos_of_pos_left s hx)
  exact (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (Nat.le_of_dvd hpos hd) 3)).trans
    (grid_denominator_bound ha hb hu hv hx hab huv h₁ h₂ H)

/-- Reciprocating the four corners preserves the two directed inequalities.
Only the four displayed entries are needed, so no lcm of the whole set occurs. -/
private lemma reflect_grid :
    let Compatible (n x y : ℕ) : Prop := x ≤ n * x.gcd y ∧ y ≤ n * x.gcd y
    ∀ {n a b u v s x : ℕ},
      0 < a →
      0 < b →
      0 < u →
      0 < v →
      (∀ i ∈ ({a,b} : Finset ℕ), ∀ j ∈ ({u,v} : Finset ℕ), Compatible n x (s*(i*j))) →
      ∀ i ∈ ({a,b} : Finset ℕ), ∀ j ∈ ({u,v} : Finset ℕ),
            Compatible n (s*(a*b*u*v)) (x*(i*j)) := by
  intro Compatible n a b u v s x ha hb hu hv H
  have flip (k l : ℕ) (hk : 0 < k) (hk' : k*l = a*b*u*v) (hl : Compatible n x (s*l)) :
      Compatible n (s*(a*b*u*v)) (x*k) := by
    rw [← hk', Nat.mul_left_comm s k l, Nat.mul_comm x k]
    exact (scale_iff hk).mpr (compatible_symm hl)
  intro i hi j hj
  simp only [Finset.mem_insert, Finset.mem_singleton] at hi hj
  rcases hi with rfl | rfl <;> rcases hj with rfl | rfl
  · exact flip _ (b*v) (by positivity) (by ring) (H b (by simp) v (by simp))
  · exact flip _ (b*u) (by positivity) (by ring) (H b (by simp) u (by simp))
  · exact flip _ (a*v) (by positivity) (by ring) (H a (by simp) v (by simp))
  · exact flip _ (a*u) (by positivity) (by ring) (H a (by simp) u (by simp))

/-- Arithmetic part of BaSo96, Lemma 4.1. Every prime in a primitive family
outside the two row labels obeys this bound for every repeated coprime pair.
The column v need not be maximal. -/
theorem prime_bound_of_repeated_pair {A : Finset ℕ} {n a b u v s q : ℕ}
    (zero : 0 ∉ A) (primitive : A.gcd id = 1)
    (bound : ∀ x ∈ A, ∀ y ∈ A, x ≤ x.gcd y * n)
    (ha : 0 < a) (hb : 0 < b) (hu : 0 < u) (hv : 0 < v) (hs : 0 < s)
    (hab : a.Coprime b) (huv : u.Coprime v) (close : n^2 < 2*a^2)
    (corners : ∀ i ∈ ({a,b} : Finset ℕ), ∀ j ∈ ({u,v} : Finset ℕ), s*(i*j) ∈ A)
    (hq : q.Prime) (occurs : ∃ x ∈ A, q ∣ x) (outside : ¬ q ∣ a*b) :
    q^3*(a*b*v) ≤ n^5 := by
  let Compatible (n x y : ℕ) : Prop := x ≤ n * x.gcd y ∧ y ≤ n * x.gcd y
  have positive (x) (hx : x ∈ A) : 0 < x := Nat.pos_of_ne_zero (fun e => zero (e ▸ hx))
  have pair (x) (hx : x ∈ A) (y) (hy : y ∈ A) : Compatible n x y :=
    ⟨by simpa only [Nat.mul_comm n] using bound x hx y hy,
     by simpa only [Nat.gcd_comm y x, Nat.mul_comm n] using bound y hy x hx⟩
  have grid (x) (hx : x ∈ A) := fun i hi j hj => pair x hx _ (corners i hi j hj)
  have h₁ := (scale_iff hs).mp (pair _ (corners a (by simp) u (by simp))
    _ (corners b (by simp) v (by simp)))
  have h₂ := (scale_iff hs).mp (pair _ (corners a (by simp) v (by simp))
    _ (corners b (by simp) u (by simp)))
  by_cases hqs : q ∣ s
  · obtain ⟨x,hx,hqx⟩ : ∃ x ∈ A, ¬q ∣ x := by
      by_contra! h
      have e : q ∣ A.gcd id := Finset.dvd_gcd_iff.mpr h
      rw [primitive, Nat.dvd_one] at e
      exact hq.ne_one e
    exact prime_scale_bound ha hb hu hv hs (positive x hx) hab huv hq hqs hqx h₁ h₂ (grid x hx)
  · obtain ⟨x,hx,hqx⟩ := occurs
    have col := not_dvd_columns ha hb hu hv hab huv hq outside close h₁ h₂
    have missing : ¬ q ∣ s*(a*b*u*v) := by
      rw [Nat.mul_assoc (a*b) u v]
      simp only [hq.dvd_mul, not_or] at *
      tauto
    exact prime_scale_bound ha hb hu hv (positive x hx) (by positivity) hab huv hq hqx missing
      h₁ h₂ (reflect_grid ha hb hu hv (grid x hx))

/-- Cubing removes the cube root in BaSo96, Lemma 4.1. The window width G
is real, as in the logarithmic choices of Section 6. -/
theorem short_interval_prime_bound {A : Finset ℕ} {n a b u v s q : ℕ} {G : ℝ}
    (zero : 0 ∉ A) (primitive : A.gcd id = 1)
    (bound : ∀ x ∈ A, ∀ y ∈ A, x ≤ x.gcd y * n)
    (ha : 0 < a) (hb : 0 < b) (hu : 0 < u) (hv : 0 < v) (hs : 0 < s)
    (hab : a.Coprime b) (huv : u.Coprime v) (row : b ≤ a) (top : a ≤ n)
    (hG : 0 ≤ G) (width : 10*G ≤ n) (near : 2*(n:ℝ) ≤ a+b+2*G)
    (corners : ∀ i ∈ ({a,b} : Finset ℕ), ∀ j ∈ ({u,v} : Finset ℕ), s*(i*j) ∈ A)
    (hq : q.Prime) (occurs : ∃ x ∈ A, q ∣ x) (outside : ¬ q ∣ a*b) :
    (q:ℝ)^3*v ≤ (n+G)^3 := by
  have ar : (0:ℝ) < a := by exact_mod_cast ha
  have br : (0:ℝ) < b := by exact_mod_cast hb
  have ba : (b:ℝ) ≤ a := by exact_mod_cast row
  have an : (a:ℝ) ≤ n := by exact_mod_cast top
  have nr : (0:ℝ) < n := ar.trans_le an
  have h₁ : 9*(n:ℝ) ≤ 10*a := by linarith
  have close : (n:ℝ)^2 < 2*a^2 := by
    nlinarith only [mul_nonneg (sub_nonneg.mpr h₁) (show 0 ≤ 10*(a:ℝ)+9*n by positivity),
      sq_pos_of_pos ar]
  have hprime := prime_bound_of_repeated_pair zero primitive bound ha hb hu hv hs hab huv
    (by exact_mod_cast close) corners hq occurs outside
  have raw : (q:ℝ)^3*((a:ℝ)*b*v) ≤ (n:ℝ)^5 := by exact_mod_cast hprime
  have hprod : (n:ℝ)*(n-2*G) ≤ a*b := by
    nlinarith only [mul_nonneg (sub_nonneg.mpr an) (sub_nonneg.mpr (ba.trans an)),
      mul_nonneg nr.le (sub_nonneg.mpr near)]
  have numerical : (n:ℝ)^4 ≤ (n-2*G)*(n+G)^3 := by
    obtain ⟨k,hk,eq⟩ := exists_nonneg_add_of_le width
    apply sub_nonneg.mp
    rw [← eq]
    ring_nf
    positivity
  apply le_of_mul_le_mul_right (a := (a:ℝ)*b) _ (mul_pos ar br)
  calc
    (q:ℝ)^3*v*(a*b) = (q:ℝ)^3*(a*b*v) := by ring
    _ ≤ (n:ℝ)^5 := raw
    _ = (n:ℝ)*n^4 := by ring
    _ ≤ n*((n-2*G)*(n+G)^3) := mul_le_mul_of_nonneg_left numerical nr.le
    _ = (n+G)^3*(n*(n-2*G)) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hprod (by positivity)

private theorem one_large_factor {m n : ℕ} (hm : 0 < m) (hmn : m ≤ n) :
    (m.primeFactors.filter (fun q => n < q^2)).card ≤ 1 := by
  apply Finset.card_le_one.mpr
  intro q hq r hr
  obtain ⟨hqm,hqsize⟩ := Finset.mem_filter.mp hq
  obtain ⟨hrm,hrsize⟩ := Finset.mem_filter.mp hr
  obtain ⟨pq,dq,_⟩ := Nat.mem_primeFactors.mp hqm
  obtain ⟨pr,dr,_⟩ := Nat.mem_primeFactors.mp hrm
  by_contra hne
  have le := (Nat.le_of_dvd hm (((Nat.coprime_primes pq pr).mpr hne).mul_dvd_of_dvd_of_dvd dq dr)).trans hmn
  rcases le_total q r with h | h
  · have step : q^2 ≤ q*r := by simpa [pow_two] using Nat.mul_le_mul_left q h
    exact hqsize.not_ge (step.trans le)
  · have step : r^2 ≤ q*r := by simpa [pow_two] using Nat.mul_le_mul_right r h
    exact hrsize.not_ge (step.trans le)

/-- Second assertion of BaSo96 Lemma 4.1, for any chosen repeated pair.
It counts distinct primes over the whole family. -/
theorem at_most_two_large_primes {A : Finset ℕ} {n a b u v s : ℕ} {G : ℝ}
    (zero : 0 ∉ A) (primitive : A.gcd id = 1)
    (bound : ∀ x ∈ A, ∀ y ∈ A, x ≤ x.gcd y * n)
    (ha : 0 < a) (hb : 0 < b) (hu : 0 < u) (hv : 0 < v) (hs : 0 < s)
    (hab : a.Coprime b) (huv : u.Coprime v)
    (row : b ≤ a) (top : a ≤ n) (hG : 0 ≤ G) (width : 10*G ≤ n) (near : 2*(n:ℝ) ≤ a+b+2*G)
    (corners : ∀ i ∈ ({a,b} : Finset ℕ), ∀ j ∈ ({u,v} : Finset ℕ), s*(i*j) ∈ A) :
    ((A.biUnion Nat.primeFactors).filter (fun q : ℕ => (n+G)^3 < (q:ℝ)^3*v)).card ≤ 2 := by
  have hau := corners a (by simp) u (by simp)
  have hav := corners a (by simp) v (by simp)
  have mult : v ≤ n := by
    have h := bound _ hav _ hau
    rw [← Nat.mul_assoc, ← Nat.mul_assoc s a u, Nat.gcd_mul_left, huv.symm.gcd_eq_one,
      Nat.mul_one] at h
    exact Nat.le_of_mul_le_mul_left h (Nat.mul_pos hs ha)
  let large (k : ℕ) := k.primeFactors.filter (fun q => n < q^2)
  have sub : (A.biUnion Nat.primeFactors).filter (fun q : ℕ => (n+G)^3 < (q:ℝ)^3*v) ⊆
      large a ∪ large b := by
    intro q hq
    obtain ⟨hmem,hex⟩ := Finset.mem_filter.mp hq
    obtain ⟨x,hx,hqx⟩ := Finset.mem_biUnion.mp hmem
    obtain ⟨pq,dx,_⟩ := Nat.mem_primeFactors.mp hqx
    have d : q ∣ a*b := by
      by_contra outside
      exact (not_lt_of_ge (short_interval_prime_bound zero primitive bound ha hb hu hv hs hab huv
        row top hG width near corners pq ⟨x,hx,dx⟩ outside)) hex
    have square : n < q^2 := by
      by_contra! le
      have qsquare : q ≤ q^2 := by simpa [pow_two] using Nat.mul_le_mul_right q pq.one_le
      have small := qsquare.trans le
      have hnq : q^3*v ≤ n^3 := calc
        q^3*v = (q^2*q)*v := by ring
        _ ≤ (n*n)*n := Nat.mul_le_mul (Nat.mul_le_mul le small) mult
        _ = n^3 := by ring
      have castBound : (q:ℝ)^3*v ≤ (n:ℝ)^3 := by exact_mod_cast hnq
      have imposs : (q:ℝ)^3*v ≤ (n+G)^3 := castBound.trans (by gcongr; linarith)
      exact (not_lt_of_ge imposs) hex
    rcases pq.dvd_mul.mp d with h | h
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Nat.mem_primeFactors.mpr ⟨pq,h,ha.ne'⟩, square⟩)
    · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Nat.mem_primeFactors.mpr ⟨pq,h,hb.ne'⟩, square⟩)
  exact (Finset.card_le_card sub).trans ((Finset.card_union_le _ _).trans
    (Nat.add_le_add (one_large_factor ha top) (one_large_factor hb (row.trans top))))

/-- Starting with two actual multipliers of a complementary pair, normalize
them by their gcd. Apart from at most two exceptional primes, each prime
above the resulting cutoff forces an empty slot in every complementary pair
count. This is the exclusion used at the start of Lemma 4.2. -/
theorem empty_slots_of_repeat {A : Finset ℕ} {n a b d e : ℕ} {G : ℝ}
    (zero : 0 ∉ A) (primitive : A.gcd id = 1)
    (bound : ∀ x ∈ A, ∀ y ∈ A, x ≤ x.gcd y * n)
    (ha : 0 < a) (hb : 0 < b) (hd : 0 < d) (hde : d < e)
    (hab : a.Coprime b) (row : b ≤ a) (top : a ≤ n)
    (hG : 0 ≤ G) (width : 10*G ≤ n) (near : 2*(n:ℝ) ≤ a+b+2*G)
    (ad : a*d ∈ A) (ae : a*e ∈ A) (bd : b*d ∈ A) (be : b*e ∈ A) :
    ∃ exceptions : Finset ℕ, exceptions.card ≤ 2 ∧
      ∀ p α q : ℕ, q.Prime → (n+G)^3 < (q:ℝ)^3*(e / d.gcd e : ℕ) → q ∉ exceptions →
        (q ∣ α ∨ q ∣ p-α) → ¬ ∃ t : ℕ, α*t ∈ A ∧ (p-α)*t ∈ A := by
  let s := d.gcd e
  let u := d/s
  let v := e/s
  have hs : 0 < s := Nat.gcd_pos_of_pos_left _ hd
  have he := hd.trans hde
  have hu : 0 < u := Nat.div_pos (Nat.le_of_dvd hd (Nat.gcd_dvd_left ..)) hs
  have hv : 0 < v := Nat.div_pos (Nat.le_of_dvd he (Nat.gcd_dvd_right ..)) hs
  have su : s*u = d := Nat.mul_div_cancel' (Nat.gcd_dvd_left ..)
  have sv : s*v = e := Nat.mul_div_cancel' (Nat.gcd_dvd_right ..)
  have grid : ∀ i ∈ ({a,b} : Finset ℕ), ∀ j ∈ ({u,v} : Finset ℕ), s*(i*j) ∈ A := by
    intro i hi j hj
    simp only [Finset.mem_insert, Finset.mem_singleton] at hi hj
    rw [Nat.mul_left_comm s i j]
    rcases hi with hi | hi <;> rcases hj with hj | hj <;> rw [hi, hj] <;>
      first | rwa [su] | rwa [sv]
  let E := (A.biUnion Nat.primeFactors).filter (fun q : ℕ => (n+G)^3 < (q:ℝ)^3*v)
  refine ⟨E, at_most_two_large_primes zero primitive bound ha hb hu hv hs hab
    (Nat.coprime_div_gcd_div_gcd hs) row top hG width near grid, ?_⟩
  intro p α q hq hlarge hnot hdiv
  rintro ⟨t,h₁,h₂⟩
  apply hnot
  apply Finset.mem_filter.mpr
  refine ⟨?_, hlarge⟩
  apply Finset.mem_biUnion.mpr
  have member (k : ℕ) (hk : k*t ∈ A) (dvd : q ∣ k) : q ∈ (k*t).primeFactors :=
    Nat.mem_primeFactors.mpr ⟨hq, dvd.trans (dvd_mul_right ..), fun e => zero (e ▸ hk)⟩
  rcases hdiv with h | h
  · exact ⟨_,h₁,member _ h₁ h⟩
  · exact ⟨_,h₂,member _ h₂ h⟩

/-- With three distinct prime divisors above the cutoff, these four members
already force the precise ordered-pair conclusion of the task R1.H2. -/
theorem violation_of_three_large_primes {A : Finset ℕ} {n a b u v s : ℕ} {G : ℝ}
    (zero : 0 ∉ A) (primitive : A.gcd id = 1)
    (ha : 0 < a) (hb : 0 < b) (hu : 0 < u) (hv : 0 < v) (hs : 0 < s)
    (hab : a.Coprime b) (huv : u.Coprime v)
    (row : b ≤ a) (top : a ≤ n) (hG : 0 ≤ G) (width : 10*G ≤ n) (near : 2*(n:ℝ) ≤ a+b+2*G)
    (corners : ∀ i ∈ ({a,b} : Finset ℕ), ∀ j ∈ ({u,v} : Finset ℕ), s*(i*j) ∈ A)
    (many : 2 < ((A.biUnion Nat.primeFactors).filter
      (fun q : ℕ => (n+G)^3 < (q:ℝ)^3*v)).card) :
    ∃ x ∈ A, ∃ y ∈ A, x.gcd y * n < x := by
  by_contra! bounded
  exact many.not_ge (at_most_two_large_primes zero primitive bounded ha hb hu hv hs hab huv
    row top hG width near corners)

open scoped Classical in

/-- Finite counting step at the start of BaSo96 Lemma 4.2. Mark either
coordinate of a slot if it has a candidate prime divisor. Every marked slot
is empty, apart from the multiples of the (at most two) exceptional primes. -/
theorem count_marked_slots {A J Q E : Finset ℕ} {p M : ℕ} (label : ℕ → ℕ)
    (side : ∀ α ∈ J, label α = α ∨ label α = p-α)
    (blocked : ∀ α ∈ J, ∀ q ∈ Q, q ∉ E → (q ∣ α ∨ q ∣ p-α) →
      ¬ ∃ t : ℕ, α*t ∈ A ∧ (p-α)*t ∈ A)
    (two : E.card ≤ 2)
    (maxHits : ∀ q ∈ E, (J.filter (fun α => q ∣ label α)).card ≤ M) :
    (J.filter (fun α => ∃ q ∈ Q, q ∣ label α)).card ≤
      (J.filter (fun α => ¬ ∃ t : ℕ, α*t ∈ A ∧ (p-α)*t ∈ A)).card + 2*M := by
  classical
  let empty := J.filter (fun α => ¬ ∃ t : ℕ, α*t ∈ A ∧ (p-α)*t ∈ A)
  let hits (q : ℕ) := J.filter (fun α => q ∣ label α)
  have cover : J.filter (fun α => ∃ q ∈ Q, q ∣ label α) ⊆ empty ∪ E.biUnion hits := by
    intro α hα
    obtain ⟨hj,q,hq,hd⟩ := Finset.mem_filter.mp hα
    by_cases he : q ∈ E
    · exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨q,he,Finset.mem_filter.mpr ⟨hj,hd⟩⟩)
    · have dvd : q ∣ α ∨ q ∣ p-α := by
        rcases side α hj with h | h <;> rw [h] at hd
        · exact Or.inl hd
        · exact Or.inr hd
      exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hj,blocked α hj q hq he dvd⟩)
  have error : (E.biUnion hits).card ≤ 2*M := calc
    _ ≤ ∑ q ∈ E, (hits q).card := Finset.card_biUnion_le
    _ ≤ ∑ _q ∈ E, M := Finset.sum_le_sum maxHits
    _ = E.card * M := by simp
    _ ≤ _ := Nat.mul_le_mul_right _ two
  exact (Finset.card_le_card cover).trans ((Finset.card_union_le _ _).trans (Nat.add_le_add_left error _))

end OMA.R_Erdos402_erdos_402_variants_equality_R1_H2_R1.Analytic

/- Residue pigeonhole argument adapted from the merged H1 reduction
Erdos402.erdos_402.variants.equality.R1.H1.R1 at 129ae869e (Apache 2.0).
The complementary-pair count and both coordinate lemmas are from that reduction. -/

namespace OMA.R_Erdos402_erdos_402_variants_equality_R1_H2_R1.Analytic.ResidueCounting

open Finset

private theorem reduced_le {n a b : ℕ} (ha : 0 < a) (h : a ≤ a.gcd b * n) :
    a / a.gcd b ≤ n := by
  apply Nat.le_of_mul_le_mul_right _ (Nat.gcd_pos_of_pos_left b ha)
  rwa [Nat.div_mul_cancel (Nat.gcd_dvd_left a b), Nat.mul_comm]

private theorem nonzeroResidue {n p : ℕ} (A : Finset ℕ) (hg : A.gcd id = 1)
    (pos : ∀ a ∈ A, 0 < a) (bounds : ∀ a ∈ A, ∀ b ∈ A, a ≤ a.gcd b * n)
    (hp : p.Prime) (hnp : n < p) (a : ℕ) (ha : a ∈ A) : ¬ p ∣ a := by
  intro hpa
  have witness : ∃ b ∈ A, ¬ p ∣ b := by
    by_contra! no
    have hd : p ∣ A.gcd id := Finset.dvd_gcd no
    exact hp.not_dvd_one (hg ▸ hd)
  obtain ⟨b,hb,hpb⟩ := witness
  let g := a.gcd b
  have hpg : ¬ p ∣ g := fun h => hpb (h.trans (Nat.gcd_dvd_right a b))
  have he : a / g * g = a := Nat.div_mul_cancel (Nat.gcd_dvd_left a b)
  have hpq : p ∣ a / g := (hp.dvd_mul.mp (he.symm ▸ hpa)).resolve_right hpg
  have hqpos : 0 < a/g := Nat.div_pos (Nat.gcd_le_left b (pos a ha))
    (Nat.gcd_pos_of_pos_left b (pos a ha))
  exact (not_le_of_gt hnp) ((Nat.le_of_dvd hqpos hpq).trans (reduced_le (pos a ha) (bounds a ha b hb)))

private theorem normalizeResidue {n p a b : ℕ} (ha : 0 < a) (hb : 0 < b) (hpa : ¬ p ∣ a)
    (hab : a ≤ a.gcd b * n) (hba : b ≤ b.gcd a * n) :
    let g := a.gcd b
    a / g ≤ n ∧ b / g ≤ n ∧
    (a : ZMod p) = (a / g : ℕ) * (g : ZMod p) ∧
    (b : ZMod p) = (b / g : ℕ) * (g : ZMod p) ∧
    (g : ZMod p) ≠ 0 := by
  dsimp
  refine ⟨reduced_le ha hab, by rw [Nat.gcd_comm a b]; exact reduced_le hb hba, ?_, ?_, ?_⟩
  · simpa only [Nat.cast_mul] using congrArg (fun t : ℕ => (t : ZMod p)) (Nat.div_mul_cancel (Nat.gcd_dvd_left a b)).symm
  · simpa only [Nat.cast_mul] using congrArg (fun t : ℕ => (t : ZMod p)) (Nat.div_mul_cancel (Nat.gcd_dvd_right a b)).symm
  · rw [ZMod.natCast_eq_zero_iff]
    exact fun hd => hpa (hd.trans (Nat.gcd_dvd_left a b))

private theorem residuesInj {n p : ℕ} (A : Finset ℕ) (hg : A.gcd id = 1)
    (pos : ∀ a ∈ A, 0 < a) (bounds : ∀ a ∈ A, ∀ b ∈ A, a ≤ a.gcd b * n)
    (hp : p.Prime) (hnp : n < p) :
    Set.InjOn (fun a => a % p) ↑A := by
  let : Fact p.Prime := ⟨hp⟩
  intro a ha b hb he
  obtain ⟨hqa,hqb,hcasta,hcastb,hg0⟩ :=
    normalizeResidue (pos a ha) (pos b hb)
      (nonzeroResidue A hg pos bounds hp hnp a ha) (bounds a ha b hb) (bounds b hb a ha)
  have hc := (ZMod.natCast_eq_natCast_iff' a b p).mpr he
  rw [hcasta,hcastb] at hc
  have hqcast := mul_right_cancel₀ hg0 hc
  have ha' := ZMod.val_natCast_of_lt (hqa.trans_lt hnp)
  have hb' := ZMod.val_natCast_of_lt (hqb.trans_lt hnp)
  have hq : a / a.gcd b = b / a.gcd b := ha'.symm.trans ((congrArg ZMod.val hqcast).trans hb')
  rw [← Nat.div_mul_cancel (Nat.gcd_dvd_left a b), hq, Nat.div_mul_cancel (Nat.gcd_dvd_right a b)]

private theorem complementary {n p a b : ℕ} (hp : p.Prime) (hnp : n < p)
    (ha : 0 < a) (hb : 0 < b) (hpa : ¬ p ∣ a)
    (hab : a ≤ a.gcd b * n) (hba : b ≤ b.gcd a * n)
    (hsum : a % p + b % p = p) : a+b = p*(a.gcd b) := by
  let : Fact p.Prime := ⟨hp⟩
  obtain ⟨hqa,hqb,hcasta,hcastb,hg0⟩ := normalizeResidue ha hb hpa hab hba
  have hmod : (a : ZMod p) + (b : ZMod p) = 0 := by
    rw [← ZMod.natCast_mod a p, ← ZMod.natCast_mod b p, ← Nat.cast_add, hsum, ZMod.natCast_self]
  rw [hcasta,hcastb,← add_mul] at hmod
  have hqcast := (mul_eq_zero.mp hmod).resolve_right hg0
  have hdiv : p ∣ a / a.gcd b + b / a.gcd b := by
    rwa [← Nat.cast_add, ZMod.natCast_eq_zero_iff] at hqcast
  have hpos : 0 < a / a.gcd b :=
    Nat.div_pos (Nat.gcd_le_left b ha) (Nat.gcd_pos_of_pos_left b ha)
  obtain ⟨k,hk⟩ := hdiv
  have hk1 : k = 1 := by
    have hkp : 0 < k := by
      by_contra! hz
      have hzero : a / a.gcd b + b / a.gcd b = 0 := by
        simpa only [Nat.eq_zero_of_le_zero hz, Nat.mul_zero] using hk
      exact (Nat.ne_of_gt hpos) (Nat.eq_zero_of_add_eq_zero_right hzero)
    by_contra hk1
    have hk2 : 2 ≤ k := by omega
    have hc := Nat.mul_le_mul_left p hk2
    omega
  rw [hk1,mul_one] at hk
  calc
    a+b = (a / a.gcd b + b / a.gcd b)*(a.gcd b) := by
      rw [add_mul, Nat.div_mul_cancel (Nat.gcd_dvd_left a b),
        Nat.div_mul_cancel (Nat.gcd_dvd_right a b)]
    _ = _ := by rw [hk]

theorem complementCount {n p : ℕ} (A : Finset ℕ) (size : A.card = n)
    (hg : A.gcd id = 1) (pos : ∀ a ∈ A, 0 < a)
    (bounds : ∀ a ∈ A, ∀ b ∈ A, a ≤ a.gcd b * n)
    (hp : p.Prime) (hnp : n < p) :
    n-p/2 ≤ ((A ×ˢ A).filter (fun z : ℕ × ℕ =>
      z.1 < z.2 ∧ z.1+z.2 = p*(z.1.gcd z.2))).card := by
  classical
  let rs := A.image (· % p)
  let small := rs.filter (· ≤ p/2)
  let large := rs.filter (fun r => ¬ r ≤ p/2)
  let flip := large.image (p - ·)
  let paired := small ∩ flip
  have residuePos (r : ℕ) (hr : r ∈ rs) : 0 < r := by
    obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp hr
    have ht := nonzeroResidue A hg pos bounds hp hnp a ha
    omega
  have residueLt (r : ℕ) (hr : r ∈ rs) : r < p := by
    obtain ⟨a,_,rfl⟩ := Finset.mem_image.mp hr
    exact Nat.mod_lt _ hp.pos
  have hrs : rs.card = n := (Finset.card_image_of_injOn (residuesInj A hg pos bounds hp hnp)).trans size
  have hf : flip.card = large.card := by
    apply Finset.card_image_of_injOn
    intro a ha b hb he
    have hlt := residueLt _ (Finset.mem_filter.mp ha).1
    have hlt' := residueLt _ (Finset.mem_filter.mp hb).1
    change p-a = p-b at he
    omega
  have hsum : small.card + flip.card = n := by
    rw [hf, ← hrs]
    exact Finset.card_filter_add_card_filter_not _
  have hunion : (small ∪ flip).card ≤ p/2 := by
    have hs : small ∪ flip ⊆ Finset.Icc 1 (p/2) := by
      intro r hr
      rcases Finset.mem_union.mp hr with hl | hh
      · obtain ⟨hr', hrle⟩ := Finset.mem_filter.mp hl
        exact Finset.mem_Icc.mpr ⟨residuePos _ hr', hrle⟩
      · obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hh
        obtain ⟨hu', hule⟩ := Finset.mem_filter.mp hu
        have huLt := residueLt _ hu'
        apply Finset.mem_Icc.mpr
        omega
    simpa using Finset.card_le_card hs
  have pairedCount : n-p/2 ≤ paired.card := by
    have h := Finset.card_union_add_card_inter small flip
    change _ + paired.card = _ at h
    omega
  have pairExist (r : ℕ) (hr : r ∈ paired) :
      ∃ a ∈ A, ∃ b ∈ A, a % p = r ∧ b % p = p-r ∧ a % p < b % p := by
    obtain ⟨hx,hy⟩ := Finset.mem_inter.mp hr
    obtain ⟨hrs0,hrle⟩ := Finset.mem_filter.mp hx
    obtain ⟨s,hs,hsflip⟩ := Finset.mem_image.mp hy
    obtain ⟨hrs1,hsnle⟩ := Finset.mem_filter.mp hs
    obtain ⟨a,ha,har⟩ := Finset.mem_image.mp hrs0
    obtain ⟨b,hb,hbr⟩ := Finset.mem_image.mp hrs1
    have hlt := residueLt _ hrs1
    exact ⟨a,ha,b,hb,har, by omega, by omega⟩
  have sorted (r : ℕ) (hr : r ∈ paired) :
      ∃ z ∈ (A ×ˢ A).filter (fun z : ℕ × ℕ =>
        z.1 < z.2 ∧ z.1+z.2 = p*(z.1.gcd z.2)),
      min (z.1 % p) (z.2 % p) = r := by
    obtain ⟨a,ha,b,hb,hra,hrb,hab⟩ := pairExist r hr
    have hrl := residueLt _ (Finset.mem_filter.mp (Finset.mem_inter.mp hr).1).1
    have hs : a%p+b%p=p := by omega
    have h := complementary hp hnp (pos a ha) (pos b hb)
      (nonzeroResidue A hg pos bounds hp hnp a ha) (bounds a ha b hb) (bounds b hb a ha) hs
    by_cases hab' : a < b
    · exact ⟨(a,b), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨ha,hb⟩,hab',h⟩,
        (min_eq_left hab.le).trans hra⟩
    · have hba : b < a := by
        by_contra! hh
        have he : a=b := by omega
        simp [he] at hab
      exact ⟨(b,a), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hb,ha⟩,hba,
        by simpa only [Nat.gcd_comm b a, Nat.add_comm b a] using h⟩,
        (min_eq_right hab.le).trans hra⟩
  let pick (r : ℕ) : ℕ × ℕ := if hr : r ∈ paired then Classical.choose (sorted r hr) else (0,0)
  apply pairedCount.trans
  apply Finset.card_le_card_of_injOn pick
  · intro r hr
    have hr' : r ∈ paired := hr
    apply Finset.mem_coe.mpr
    simpa only [pick, dif_pos hr'] using (Classical.choose_spec (sorted r hr')).1
  · intro r hr s hs he
    have hr' : r ∈ paired := hr
    have hs' : s ∈ paired := hs
    simp only [pick, dif_pos hr', dif_pos hs'] at he
    have h1 := (Classical.choose_spec (sorted r hr')).2
    have h2 := (Classical.choose_spec (sorted s hs')).2
    exact h1.symm.trans (he ▸ h2)

theorem pairIndexData {A : Finset ℕ} {n p : ℕ} {z : ℕ × ℕ}
    (pos : ∀ a ∈ A, 0 < a) (bounds : ∀ a ∈ A, ∀ b ∈ A, a ≤ a.gcd b * n)
    (hz : z ∈ (A ×ˢ A).filter (fun w : ℕ × ℕ =>
      w.1 < w.2 ∧ w.1+w.2 = p*(w.1.gcd w.2))) :
    let d := z.1.gcd z.2
    let a := z.2/d
    0 < d ∧ z.2 = a*d ∧ z.1 = (p-a)*d ∧ p/2 < a ∧ a ≤ n := by
  rcases z with ⟨s,t⟩
  obtain ⟨hmem,hst,hpair⟩ := Finset.mem_filter.mp hz
  obtain ⟨hs,ht⟩ := Finset.mem_product.mp hmem
  let d := s.gcd t
  let a := t/d
  have hd : 0 < d := Nat.gcd_pos_of_pos_left t (pos s hs)
  have hds : (s/d)*d = s := Nat.div_mul_cancel (Nat.gcd_dvd_left s t)
  have hdt : a*d = t := Nat.div_mul_cancel (Nat.gcd_dvd_right s t)
  have sums : s/d+a = p := by
    apply Nat.eq_of_mul_eq_mul_right hd
    rw [add_mul,hds,hdt]
    exact hpair
  have diff : s/d < a := by
    have aux : (s/d)*d < a*d := by simpa only [hds,hdt] using hst
    exact Nat.lt_of_mul_lt_mul_right aux
  have hi : a ≤ n := by
    apply Nat.le_of_mul_le_mul_right _ hd
    rw [hdt,Nat.mul_comm n d]
    simpa only [d, Nat.gcd_comm s t] using bounds t ht s hs
  have small : s/d = p-a := by rw [← sums, Nat.add_sub_cancel]
  change 0 < d ∧ t = a*d ∧ s = (p-a)*d ∧ p/2 < a ∧ a ≤ n
  exact ⟨hd,hdt.symm,by rw [← small,hds],by omega,hi⟩

theorem pairCoprime {n p a : ℕ} (hp : p.Prime) (hnp : n < p)
    (ha : a ∈ Finset.Icc ((p+1)/2) n) : a.Coprime (p-a) := by
  obtain ⟨hlo,hhi⟩ := Finset.mem_Icc.mp ha
  have hpos : 0 < a := by have := hp.two_le; omega
  have he : a+(p-a) = p := by omega
  have hd : a.gcd (p-a) ∣ p := by
    have aux : a.gcd (p-a) ∣ a+(p-a) := Nat.dvd_add (Nat.gcd_dvd_left a _) (Nat.gcd_dvd_right a _)
    exact (congrArg (fun q => a.gcd (p-a) ∣ q) he).mp aux
  rcases hp.eq_one_or_self_of_dvd _ hd with one | all
  · exact one
  · have hg := Nat.gcd_le_left (p-a) hpos
    omega

end OMA.R_Erdos402_erdos_402_variants_equality_R1_H2_R1.Analytic.ResidueCounting

/- Complementary pairs, slot multiplicities, and the global maximum -/

namespace OMA.R_Erdos402_erdos_402_variants_equality_R1_H2_R1.Analytic

theorem family_positive :
    let BoundedFamily (A : Finset ℕ) (n : ℕ) : Prop :=
      A.card = n ∧ 0 ∉ A ∧ A.gcd id = 1 ∧
      (∀ x ∈ A, ∀ q : ℕ, q.Prime → q ∣ x → 2*q ≤ n) ∧
      (∀ x ∈ A, ∀ y ∈ A, x ≤ x.gcd y * n)
    ∀ {A n},
      BoundedFamily A n →
      ∀ {x},
      x ∈ A →
      0 < x := by
  intro BoundedFamily A n F x hx
  exact Nat.pos_of_ne_zero (fun e => F.2.1 (e ▸ hx))

theorem mem_slotMultipliers :
    let slotMultipliers (A : Finset ℕ) (p a : ℕ) : Finset ℕ :=
      (A.image (· / a)).filter (fun d => a*d ∈ A ∧ (p-a)*d ∈ A)
    ∀ {A p a d},
      0 < a →
      (d ∈ slotMultipliers A p a ↔ a*d ∈ A ∧ (p-a)*d ∈ A) := by
  intro slotMultipliers A p a d ha
  constructor
  · exact fun h => (Finset.mem_filter.mp h).2
  · intro h
    exact Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨_,h.1,Nat.mul_div_cancel_left d ha⟩,h⟩

/-- The modular pigeonhole count (BaSo96, Lemma 2.1) in terms of the
actual multiplier sets, which will be used in both analytic estimates. -/
theorem slot_mass :
    let BoundedFamily (A : Finset ℕ) (n : ℕ) : Prop :=
      A.card = n ∧ 0 ∉ A ∧ A.gcd id = 1 ∧
      (∀ x ∈ A, ∀ q : ℕ, q.Prime → q ∣ x → 2*q ≤ n) ∧
      (∀ x ∈ A, ∀ y ∈ A, x ≤ x.gcd y * n)
    let slotMultipliers (A : Finset ℕ) (p a : ℕ) : Finset ℕ :=
      (A.image (· / a)).filter (fun d => a*d ∈ A ∧ (p-a)*d ∈ A)
    ∀ {A n p},
      BoundedFamily A n →
      p.Prime →
      n < p →
      (Finset.Ioc (p/2) n).card ≤ ∑ a ∈ Finset.Ioc (p/2) n, (slotMultipliers A p a).card := by
  intro BoundedFamily slotMultipliers A n p F hp hnp
  classical
  let pairs := (A ×ˢ A).filter (fun z : ℕ × ℕ => z.1 < z.2 ∧ z.1+z.2 = p*(z.1.gcd z.2))
  let idx (z : ℕ × ℕ) := z.2 / z.1.gcd z.2
  let g (z : ℕ × ℕ) := z.1.gcd z.2
  have data {z} (hz : z ∈ pairs) :=
    ResidueCounting.pairIndexData (fun _ hx => family_positive F hx) F.2.2.2.2 hz
  have maps : Set.MapsTo idx (pairs : Set _) (↑(Finset.Ioc (p/2) n)) := by
    intro z hz
    exact Finset.mem_Ioc.mpr (data hz).2.2.2
  have mass := ResidueCounting.complementCount A F.1 F.2.2.1
    (fun _ hx => family_positive F hx) F.2.2.2.2 hp hnp
  calc
    (Finset.Ioc (p/2) n).card = n-p/2 := Nat.card_Ioc ..
    _ ≤ pairs.card := mass
    _ = _ := Finset.card_eq_sum_card_fiberwise maps
    _ ≤ _ := by
      apply Finset.sum_le_sum
      intro a ha
      apply Finset.card_le_card_of_injOn g
      · intro z hz
        obtain ⟨hz,iz⟩ := Finset.mem_filter.mp hz
        obtain ⟨_,t,s,_,_⟩ := data hz
        obtain ⟨hs,ht⟩ := Finset.mem_product.mp (Finset.mem_filter.mp hz).1
        change idx z = a at iz
        change z.2 = idx z*g z at t
        change z.1 = (p-idx z)*g z at s
        rw [iz] at t s
        exact (mem_slotMultipliers (by have := (Finset.mem_Ioc.mp ha).1; omega)).mpr ⟨t ▸ ht,s ▸ hs⟩
      · intro x hx y hy eq
        obtain ⟨hx,ix⟩ := Finset.mem_filter.mp hx
        obtain ⟨hy,iy⟩ := Finset.mem_filter.mp hy
        have get (z) (hz : z ∈ pairs) (iz : idx z = a) :
            z = ((p-a)*g z, a*g z) := by
          obtain ⟨_,t,s,_,_⟩ := data hz
          change z.2 = idx z*g z at t
          change z.1 = (p-idx z)*g z at s
          exact Prod.ext (iz ▸ s) (iz ▸ t)
        exact (get x hx ix).trans (by rw [eq, ← get y hy iy])

theorem empty_le_excess :
    let BoundedFamily (A : Finset ℕ) (n : ℕ) : Prop :=
      A.card = n ∧ 0 ∉ A ∧ A.gcd id = 1 ∧
      (∀ x ∈ A, ∀ q : ℕ, q.Prime → q ∣ x → 2*q ≤ n) ∧
      (∀ x ∈ A, ∀ y ∈ A, x ≤ x.gcd y * n)
    let slotMultipliers (A : Finset ℕ) (p a : ℕ) : Finset ℕ :=
      (A.image (· / a)).filter (fun d => a*d ∈ A ∧ (p-a)*d ∈ A)
    let slotExcess (A : Finset ℕ) (n p : ℕ) : ℕ :=
      ∑ a ∈ Finset.Ioc (p/2) n, ((slotMultipliers A p a).card-1)
    ∀ {A n p},
      BoundedFamily A n →
      p.Prime →
      n < p →
      ((Finset.Ioc (p/2) n).filter (fun a => slotMultipliers A p a = ∅)).card ≤ slotExcess A n p := by
  intro BoundedFamily slotMultipliers slotExcess A n p F hp hnp
  classical
  let J := Finset.Ioc (p/2) n
  let r a := (slotMultipliers A p a).card
  have balance : (∑ a ∈ J, r a) + (J.filter (fun a => slotMultipliers A p a = ∅)).card =
      (∑ a ∈ J, (r a-1)) + J.card := by
    rw [Finset.card_eq_sum_ones (J.filter _), Finset.sum_filter, Finset.card_eq_sum_ones J,
      ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro a _
    by_cases h : slotMultipliers A p a = ∅
    · simp [h,r]
    · have hr : 0 < r a := Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr h)
      simp only [if_neg h]
      omega
  have count : J.card ≤ ∑ a ∈ J, r a := slot_mass F hp hnp
  change (J.filter (fun a => slotMultipliers A p a = ∅)).card ≤ ∑ a ∈ J, (r a - 1)
  omega

end OMA.R_Erdos402_erdos_402_variants_equality_R1_H2_R1.Analytic

namespace OMA.R_Erdos402_erdos_402_variants_equality_R1_H2_R1.Analytic

theorem repeat_height_bounds :
    let BoundedFamily (A : Finset ℕ) (n : ℕ) : Prop :=
      A.card = n ∧ 0 ∉ A ∧ A.gcd id = 1 ∧
      (∀ x ∈ A, ∀ q : ℕ, q.Prime → q ∣ x → 2*q ≤ n) ∧
      (∀ x ∈ A, ∀ y ∈ A, x ≤ x.gcd y * n)
    let slotMultipliers (A : Finset ℕ) (p a : ℕ) : Finset ℕ :=
      (A.image (· / a)).filter (fun d => a*d ∈ A ∧ (p-a)*d ∈ A)
    let primeWindow (n : ℕ) (G : ℝ) : Finset ℕ :=
      (Finset.Ioc n (2*n)).filter (fun p : ℕ =>
        p.Prime ∧ 2*(n:ℝ)-2*G ≤ p ∧ (p:ℝ) ≤ 2*n-G)
    let SlotRepeat (A : Finset ℕ) (n : ℕ) (G : ℝ) :=
      {z : ℕ × ℕ × ℕ × ℕ // z.1 ∈ primeWindow n G ∧ z.2.1 ∈ Finset.Ioc (z.1/2) n ∧
        z.2.2.1 ∈ slotMultipliers A z.1 z.2.1 ∧ z.2.2.2 ∈ slotMultipliers A z.1 z.2.1 ∧
        z.2.2.1 < z.2.2.2}
    let repeatHeight (z : ℕ × ℕ × ℕ × ℕ) := z.2.2.2 / z.2.2.1.gcd z.2.2.2
    ∀ {A n G},
      BoundedFamily A n →
      ∀ (w : SlotRepeat A n G),
      2 ≤ (repeatHeight w.val) ∧ (repeatHeight w.val) ≤ n := by
  intro BoundedFamily slotMultipliers primeWindow SlotRepeat repeatHeight A n G F w
  have ha : 0 < w.val.2.1 := (Nat.zero_le _).trans_lt (Finset.mem_Ioc.mp w.property.2.1).1
  have hd := ((mem_slotMultipliers ha).mp w.property.2.2.1).1
  have he := ((mem_slotMultipliers ha).mp w.property.2.2.2.1).1
  have dp : 0 < w.val.2.2.1 := Nat.pos_of_ne_zero (fun hz => F.2.1 (by simpa [hz] using hd))
  have hg := Nat.gcd_pos_of_pos_left w.val.2.2.2 dp
  have hd' := Nat.div_mul_cancel (Nat.gcd_dvd_left w.val.2.2.1 w.val.2.2.2)
  have he' := Nat.div_mul_cancel (Nat.gcd_dvd_right w.val.2.2.1 w.val.2.2.2)
  have cmp : w.val.2.2.1 / w.val.2.2.1.gcd w.val.2.2.2 < (repeatHeight w.val) := by
    have h : w.val.2.2.1 / w.val.2.2.1.gcd w.val.2.2.2 * w.val.2.2.1.gcd w.val.2.2.2 < (repeatHeight w.val) * w.val.2.2.1.gcd w.val.2.2.2 := by
      simpa only [repeatHeight,hd',he'] using w.property.2.2.2.2
    exact Nat.lt_of_mul_lt_mul_right h
  have hpos := Nat.div_pos (Nat.gcd_le_left w.val.2.2.2 dp) hg
  refine ⟨by omega, ?_⟩
  have h := F.2.2.2.2 _ he _ hd
  rw [Nat.gcd_mul_left, Nat.mul_assoc, Nat.gcd_comm w.val.2.2.2 w.val.2.2.1] at h
  have h' := Nat.le_of_mul_le_mul_left h ha
  apply Nat.le_of_mul_le_mul_right _ hg
  simpa only [repeatHeight, he', Nat.mul_comm n] using h'

/-- One prime q in (n-G,n] excludes a slot for *every* prime in the
chosen window. Under smoothness, the residue count then forces a repeat. -/
theorem repeat_at_prime :
    let BoundedFamily (A : Finset ℕ) (n : ℕ) : Prop :=
      A.card = n ∧ 0 ∉ A ∧ A.gcd id = 1 ∧
      (∀ x ∈ A, ∀ q : ℕ, q.Prime → q ∣ x → 2*q ≤ n) ∧
      (∀ x ∈ A, ∀ y ∈ A, x ≤ x.gcd y * n)
    let slotMultipliers (A : Finset ℕ) (p a : ℕ) : Finset ℕ :=
      (A.image (· / a)).filter (fun d => a*d ∈ A ∧ (p-a)*d ∈ A)
    let primeWindow (n : ℕ) (G : ℝ) : Finset ℕ :=
      (Finset.Ioc n (2*n)).filter (fun p : ℕ =>
        p.Prime ∧ 2*(n:ℝ)-2*G ≤ p ∧ (p:ℝ) ≤ 2*n-G)
    let SlotRepeat (A : Finset ℕ) (n : ℕ) (G : ℝ) :=
      {z : ℕ × ℕ × ℕ × ℕ // z.1 ∈ primeWindow n G ∧ z.2.1 ∈ Finset.Ioc (z.1/2) n ∧
        z.2.2.1 ∈ slotMultipliers A z.1 z.2.1 ∧ z.2.2.2 ∈ slotMultipliers A z.1 z.2.1 ∧
        z.2.2.1 < z.2.2.2}
    ∀ {A : Finset ℕ} {n p q : ℕ} {G : ℝ},
      BoundedFamily A n →
      10 ≤ n →
      2*G ≤ n →
      p ∈ primeWindow n G →
      q.Prime →
      (n:ℝ)-G < q →
      q ≤ n →
      ∃ w : SlotRepeat A n G, w.val.1 = p := by
  intro BoundedFamily slotMultipliers primeWindow SlotRepeat A n p q G F hn width hp hq hql hqu
  let slotExcess (A : Finset ℕ) (n p : ℕ) : ℕ :=
    ∑ a ∈ Finset.Ioc (p/2) n, ((slotMultipliers A p a).card-1)
  obtain ⟨hpn,pr,_,ph⟩ := Finset.mem_filter.mp hp
  obtain ⟨np,_⟩ := Finset.mem_Ioc.mp hpn
  have pq : p ≤ n+q := by exact_mod_cast (show (p:ℝ) ≤ n+q by linarith)
  have big : n < 2*q := by exact_mod_cast (show (n:ℝ) < 2*q by linarith)
  obtain ⟨k,hodd⟩ := pr.odd_of_ne_two (by omega)
  let a := max q (p-q)
  have hj : a ∈ Finset.Ioc (p/2) n := Finset.mem_Ioc.mpr (by dsimp [a]; omega)
  have ha : 0 < a := (Nat.zero_le _).trans_lt (Finset.mem_Ioc.mp hj).1
  have empty : slotMultipliers A p a = ∅ := by
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro t ht
    obtain ⟨h₁,h₂⟩ := (mem_slotMultipliers ha).mp ht
    have side : q = a ∨ q = p-a := by dsimp [a]; omega
    rcases side with e | e
    · exact big.not_ge (F.2.2.2.1 _ h₁ q hq (e ▸ dvd_mul_right ..))
    · exact big.not_ge (F.2.2.2.1 _ h₂ q hq (e ▸ dvd_mul_right ..))
  have pos : 0 < ((Finset.Ioc (p/2) n).filter (fun a => slotMultipliers A p a = ∅)).card := Finset.card_pos.mpr ⟨a, Finset.mem_filter.mpr ⟨hj,empty⟩⟩
  have nonzero : 0 < slotExcess A n p := pos.trans_le (empty_le_excess F pr np)
  obtain ⟨b,hb,hr⟩ : ∃ b ∈ Finset.Ioc (p/2) n, 1 < (slotMultipliers A p b).card := by
    by_contra! no
    have z : slotExcess A n p = 0 := Finset.sum_eq_zero (fun i hi => Nat.sub_eq_zero_of_le (no i hi))
    omega
  obtain ⟨d,hd,e,he,ne⟩ := Finset.one_lt_card.mp hr
  rcases ne.lt_or_gt with lt | gt
  · exact ⟨⟨(p,b,d,e),hp,hb,hd,he,lt⟩,rfl⟩
  · exact ⟨⟨(p,b,e,d),hp,hb,he,hd,gt⟩,rfl⟩

/-- A single globally maximal normalized multiplier, realized by four members of A.
The two prime inputs follow from the two prime-count estimates in §6.1. -/
theorem exists_maximal_repeat :
    let BoundedFamily (A : Finset ℕ) (n : ℕ) : Prop :=
      A.card = n ∧ 0 ∉ A ∧ A.gcd id = 1 ∧
      (∀ x ∈ A, ∀ q : ℕ, q.Prime → q ∣ x → 2*q ≤ n) ∧
      (∀ x ∈ A, ∀ y ∈ A, x ≤ x.gcd y * n)
    let slotMultipliers (A : Finset ℕ) (p a : ℕ) : Finset ℕ :=
      (A.image (· / a)).filter (fun d => a*d ∈ A ∧ (p-a)*d ∈ A)
    let primeWindow (n : ℕ) (G : ℝ) : Finset ℕ :=
      (Finset.Ioc n (2*n)).filter (fun p : ℕ =>
        p.Prime ∧ 2*(n:ℝ)-2*G ≤ p ∧ (p:ℝ) ≤ 2*n-G)
    let SlotRepeat (A : Finset ℕ) (n : ℕ) (G : ℝ) :=
      {z : ℕ × ℕ × ℕ × ℕ // z.1 ∈ primeWindow n G ∧ z.2.1 ∈ Finset.Ioc (z.1/2) n ∧
        z.2.2.1 ∈ slotMultipliers A z.1 z.2.1 ∧ z.2.2.2 ∈ slotMultipliers A z.1 z.2.1 ∧
        z.2.2.1 < z.2.2.2}
    let repeatHeight (z : ℕ × ℕ × ℕ × ℕ) := z.2.2.2 / z.2.2.1.gcd z.2.2.2
    ∀ {A n} {G : ℝ},
      BoundedFamily A n →
      10 ≤ n →
      2*G ≤ n →
      (primeWindow n G).Nonempty →
      (∃ q : ℕ, q.Prime ∧ (n:ℝ)-G < q ∧ q ≤ n) →
      ∃ w : SlotRepeat A n G, (2 ≤ (repeatHeight w.val) ∧ (repeatHeight w.val) ≤ n) ∧
            ∀ z : SlotRepeat A n G, (repeatHeight z.val) ≤ (repeatHeight w.val) := by
  intro BoundedFamily slotMultipliers primeWindow SlotRepeat repeatHeight A n G F hn width window seed
  classical
  obtain ⟨p,hp⟩ := window
  obtain ⟨q,hq,hql,hqu⟩ := seed
  obtain ⟨w,_⟩ := repeat_at_prime F hn width hp hq hql hqu
  let S := (Finset.Icc 2 n).filter (fun v => ∃ z : SlotRepeat A n G, (repeatHeight z.val) = v)
  have mem (z : SlotRepeat A n G) : (repeatHeight z.val) ∈ S :=
    Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr (repeat_height_bounds F z),z,rfl⟩
  have hS : S.Nonempty := ⟨(repeatHeight w.val),mem w⟩
  obtain ⟨_,⟨best,hbest⟩⟩ := Finset.mem_filter.mp (S.max'_mem hS)
  exact ⟨best,repeat_height_bounds F best,fun z => hbest ▸ S.le_max' _ (mem z)⟩

end OMA.R_Erdos402_erdos_402_variants_equality_R1_H2_R1.Analytic

namespace OMA.R_Erdos402_erdos_402_variants_equality_R1_H2_R1.Analytic

/-- At most floor(W/q)+1 distinct multiples of q fit in a window of
diameter W. The label allows either α or its reflected value p−α. -/
theorem hits_in_diameter {J : Finset ℕ} {W q : ℕ} (label : ℕ → ℕ)
    (inj : Set.InjOn label (J : Set ℕ))
    (diam : ∀ i ∈ J, ∀ j ∈ J, label i ≤ label j+W) :
    (J.filter (fun a => q ∣ label a)).card ≤ W/q+1 := by
  classical
  let hits := J.filter (fun i => q ∣ label i)
  by_cases h : hits.Nonempty
  · obtain ⟨i,hi,least⟩ := hits.exists_min_image label h
    let rank (j : ℕ) := (label j - label i)/q
    have lower (j) (hj : j ∈ hits) : label i ≤ label j := least j hj
    have recover (j) (hj : j ∈ hits) : rank j*q + label i = label j := by
      have d := Nat.dvd_sub (Finset.mem_filter.mp hj).2 (Finset.mem_filter.mp hi).2
      exact (congrArg (· + label i) (Nat.div_mul_cancel d)).trans (Nat.sub_add_cancel (lower j hj))
    have card := Finset.card_le_card_of_injOn (s := hits) (t := Finset.range (W/q+1)) rank
      (by
        intro j hj
        have le := diam j (Finset.mem_filter.mp hj).1 i (Finset.mem_filter.mp hi).1
        apply Finset.mem_range.mpr
        exact Nat.lt_succ_of_le (Nat.div_le_div_right (by omega : label j-label i ≤ W)))
      (by
        intro j hj k hk eq
        apply inj (Finset.mem_filter.mp hj).1 (Finset.mem_filter.mp hk).1
        rw [← recover j hj, ← recover k hk, eq])
    simpa only [Finset.card_range] using card
  · change hits.card ≤ _
    simp [Finset.not_nonempty_iff_eq_empty.mp h]

end OMA.R_Erdos402_erdos_402_variants_equality_R1_H2_R1.Analytic

/- Prime counts and Chebyshev functions -/

namespace OMA.R_Erdos402_erdos_402_variants_equality_R1_H2_R1.Analytic

theorem mem_primesBetween :
    let primesBetween (x y : ℝ) := Nat.primesLE ⌊y⌋₊ \ Nat.primesLE ⌊x⌋₊
    ∀ {x y : ℝ} {p : ℕ},
      0 ≤ x →
      0 ≤ y →
      (p ∈ primesBetween x y ↔ p.Prime ∧ x < p ∧ (p:ℝ) ≤ y) := by
  intro primesBetween x y p hx hy
  simp only [primesBetween, Finset.mem_sdiff, Nat.mem_primesLE, Nat.le_floor_iff hx,
    Nat.le_floor_iff hy]
  grind

/-- §6.1's conversion from Chebyshev estimates to counts, retaining the
upper endpoint in the logarithmic denominator. -/
theorem theta_increment_le :
    let primesBetween (x y : ℝ) := Nat.primesLE ⌊y⌋₊ \ Nat.primesLE ⌊x⌋₊
    ∀ {x y : ℝ},
      0 ≤ x →
      x ≤ y →
      Chebyshev.theta y - Chebyshev.theta x ≤ (primesBetween x y).card * Real.log y := by
  intro primesBetween x y hx hxy
  have sub := Nat.primesLE_mono (Nat.floor_mono hxy)
  have s := Finset.sum_sdiff sub (f := fun p : ℕ => Real.log p)
  have eq : Chebyshev.theta y - Chebyshev.theta x = ∑ p ∈ primesBetween x y, Real.log p := by
    rw [Chebyshev.theta_eq_sum_primesLE, Chebyshev.theta_eq_sum_primesLE]
    change _ = ∑ p ∈ Nat.primesLE ⌊y⌋₊ \ Nat.primesLE ⌊x⌋₊, Real.log p
    linarith
  rw [eq]
  calc
    _ ≤ ∑ _p ∈ primesBetween x y, Real.log y := by
      apply Finset.sum_le_sum
      intro p hp
      obtain ⟨pr,_,le⟩ := (mem_primesBetween hx (hx.trans hxy)).mp hp
      exact Real.log_le_log (by exact_mod_cast pr.pos) le
    _ = _ := by simp

theorem prime_count_from_psi :
    let primesBetween (x y : ℝ) := Nat.primesLE ⌊y⌋₊ \ Nat.primesLE ⌊x⌋₊
    ∀ {x y ex ey rem : ℝ},
      0 ≤ x →
      x ≤ y →
      1 < y →
      |Chebyshev.psi x - x| ≤ ex →
      |Chebyshev.psi y - y| ≤ ey →
      Chebyshev.psi y - Chebyshev.theta y ≤ rem →
      (y-x-ex-ey-rem) / Real.log y ≤ (primesBetween x y).card := by
  intro primesBetween x y ex ey rem hx hxy hy errX errY powers
  apply (div_le_iff₀ (Real.log_pos hy)).mpr
  have c := theta_increment_le hx hxy
  have upper := (abs_le.mp errX).2
  have lower := (abs_le.mp errY).1
  linarith [Chebyshev.theta_le_psi x]

end OMA.R_Erdos402_erdos_402_variants_equality_R1_H2_R1.Analytic

namespace OMA.R_Erdos402_erdos_402_variants_equality_R1_H2_R1.Analytic

/-- Put the two applications of the §6.1 density bounds into the
pigeonhole argument. In the inner estimate it suffices to take y=G, r=1. -/
theorem maximal_repeat_of_density :
    let BoundedFamily (A : Finset ℕ) (n : ℕ) : Prop :=
      A.card = n ∧ 0 ∉ A ∧ A.gcd id = 1 ∧
      (∀ x ∈ A, ∀ q : ℕ, q.Prime → q ∣ x → 2*q ≤ n) ∧
      (∀ x ∈ A, ∀ y ∈ A, x ≤ x.gcd y * n)
    let slotMultipliers (A : Finset ℕ) (p a : ℕ) : Finset ℕ :=
      (A.image (· / a)).filter (fun d => a*d ∈ A ∧ (p-a)*d ∈ A)
    let primeWindow (n : ℕ) (G : ℝ) : Finset ℕ :=
      (Finset.Ioc n (2*n)).filter (fun p : ℕ =>
        p.Prime ∧ 2*(n:ℝ)-2*G ≤ p ∧ (p:ℝ) ≤ 2*n-G)
    let SlotRepeat (A : Finset ℕ) (n : ℕ) (G : ℝ) :=
      {z : ℕ × ℕ × ℕ × ℕ // z.1 ∈ primeWindow n G ∧ z.2.1 ∈ Finset.Ioc (z.1/2) n ∧
        z.2.2.1 ∈ slotMultipliers A z.1 z.2.1 ∧ z.2.2.2 ∈ slotMultipliers A z.1 z.2.1 ∧
        z.2.2.1 < z.2.2.2}
    let repeatHeight (z : ℕ × ℕ × ℕ × ℕ) := z.2.2.2 / z.2.2.1.gcd z.2.2.2
    let primesBetween (x y : ℝ) := Nat.primesLE ⌊y⌋₊ \ Nat.primesLE ⌊x⌋₊
    let PrimeDensity (n : ℕ) (G θ : ℝ) : Prop :=
      (θ*G / Real.log n ≤ (primesBetween (2*n-2*G) (2*n-G)).card) ∧
      (∀ y r : ℝ, G ≤ y → y ≤ n → 1 ≤ r → r ≤ n/G →
        θ*y / (r*Real.log n) ≤ (primesBetween ((n-y)/r) (n/r)).card)
    ∀ {A n} {G θ : ℝ},
      BoundedFamily A n →
      10 ≤ n →
      0 < G →
      10*G ≤ n →
      0 < θ →
      PrimeDensity n G θ →
      ∃ w : SlotRepeat A n G, (2 ≤ (repeatHeight w.val) ∧ (repeatHeight w.val) ≤ n) ∧
            ∀ z : SlotRepeat A n G, (repeatHeight z.val) ≤ (repeatHeight w.val) := by
  intro BoundedFamily slotMultipliers primeWindow SlotRepeat repeatHeight primesBetween PrimeDensity A n G θ F hn hG width ht hd
  have ln : 0 < Real.log n := Real.log_pos (by exact_mod_cast (show 1 < n by omega))
  have mass : 0 < θ*G/Real.log n := by positivity
  have inner := hd.2 G 1 le_rfl (by linarith) le_rfl ((le_div_iff₀ hG).mpr (by linarith))
  simp only [div_one, one_mul] at inner
  have occupied (x y : ℝ) (h : θ*G/Real.log n ≤ (primesBetween x y).card) :
      (primesBetween x y).Nonempty :=
    Finset.card_pos.mp (by exact_mod_cast mass.trans_le h)
  obtain ⟨p,hp⟩ := occupied _ _ hd.1
  obtain ⟨q,hq⟩ := occupied _ _ inner
  obtain ⟨pr,pl,ph⟩ := (mem_primesBetween (by linarith) (by linarith)).mp hp
  obtain ⟨qr,ql,qh⟩ := (mem_primesBetween (by linarith) (by positivity)).mp hq
  have np : n < p := by exact_mod_cast (show (n:ℝ) < p by linarith)
  have pn : p ≤ 2*n := by exact_mod_cast (show (p:ℝ) ≤ 2*n by linarith)
  exact exists_maximal_repeat F hn (by linarith)
    ⟨p,Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨np,pn⟩,pr,pl.le,ph⟩⟩
    ⟨q,qr,ql,by exact_mod_cast qh⟩

private theorem repeat_blocked :
    let BoundedFamily (A : Finset ℕ) (n : ℕ) : Prop :=
      A.card = n ∧ 0 ∉ A ∧ A.gcd id = 1 ∧
      (∀ x ∈ A, ∀ q : ℕ, q.Prime → q ∣ x → 2*q ≤ n) ∧
      (∀ x ∈ A, ∀ y ∈ A, x ≤ x.gcd y * n)
    let slotMultipliers (A : Finset ℕ) (p a : ℕ) : Finset ℕ :=
      (A.image (· / a)).filter (fun d => a*d ∈ A ∧ (p-a)*d ∈ A)
    let primeWindow (n : ℕ) (G : ℝ) : Finset ℕ :=
      (Finset.Ioc n (2*n)).filter (fun p : ℕ =>
        p.Prime ∧ 2*(n:ℝ)-2*G ≤ p ∧ (p:ℝ) ≤ 2*n-G)
    let SlotRepeat (A : Finset ℕ) (n : ℕ) (G : ℝ) :=
      {z : ℕ × ℕ × ℕ × ℕ // z.1 ∈ primeWindow n G ∧ z.2.1 ∈ Finset.Ioc (z.1/2) n ∧
        z.2.2.1 ∈ slotMultipliers A z.1 z.2.1 ∧ z.2.2.2 ∈ slotMultipliers A z.1 z.2.1 ∧
        z.2.2.1 < z.2.2.2}
    let repeatHeight (z : ℕ × ℕ × ℕ × ℕ) := z.2.2.2 / z.2.2.1.gcd z.2.2.2
    ∀ {A n} {G : ℝ},
      BoundedFamily A n →
      0 ≤ G →
      10*G ≤ n →
      ∀ (w : SlotRepeat A n G),
      ∃ E : Finset ℕ, E.card ≤ 2 ∧ ∀ p a q : ℕ, q.Prime →
            (n+G)^3 < (q:ℝ)^3*(repeatHeight w.val) → q ∉ E → (q ∣ a ∨ q ∣ p-a) →
            ¬ ∃ t : ℕ, a*t ∈ A ∧ (p-a)*t ∈ A := by
  intro BoundedFamily slotMultipliers primeWindow SlotRepeat repeatHeight A n G F hg width w
  obtain ⟨hw,pr,lo,_⟩ := Finset.mem_filter.mp w.property.1
  obtain ⟨np,_⟩ := Finset.mem_Ioc.mp hw
  obtain ⟨al,au⟩ := Finset.mem_Ioc.mp w.property.2.1
  have ha : 0 < w.val.2.1 := by omega
  have hb : 0 < w.val.1-w.val.2.1 := by omega
  have eq : (w.val.2.1:ℝ) + (w.val.1-w.val.2.1 : ℕ) = w.val.1 := by exact_mod_cast (show w.val.2.1 + (w.val.1-w.val.2.1) = w.val.1 by omega)
  obtain ⟨ad,bd⟩ := (mem_slotMultipliers ha).mp w.property.2.2.1
  obtain ⟨ae,be⟩ := (mem_slotMultipliers ha).mp w.property.2.2.2.1
  have dp : 0 < w.val.2.2.1 := Nat.pos_of_ne_zero (fun h => F.2.1 (by simpa [h] using ad))
  exact empty_slots_of_repeat F.2.1 F.2.2.1 F.2.2.2.2 ha hb dp w.property.2.2.2.2
    (ResidueCounting.pairCoprime pr np (Finset.mem_Icc.mpr ⟨by omega,au⟩))
    (by omega) au hg width (by linarith) ad ae bd be

/-- Explicit price of the two exceptional primes on a single side of J_p. -/
theorem marked_side_le_excess :
    let BoundedFamily (A : Finset ℕ) (n : ℕ) : Prop :=
      A.card = n ∧ 0 ∉ A ∧ A.gcd id = 1 ∧
      (∀ x ∈ A, ∀ q : ℕ, q.Prime → q ∣ x → 2*q ≤ n) ∧
      (∀ x ∈ A, ∀ y ∈ A, x ≤ x.gcd y * n)
    let slotMultipliers (A : Finset ℕ) (p a : ℕ) : Finset ℕ :=
      (A.image (· / a)).filter (fun d => a*d ∈ A ∧ (p-a)*d ∈ A)
    let slotExcess (A : Finset ℕ) (n p : ℕ) : ℕ :=
      ∑ a ∈ Finset.Ioc (p/2) n, ((slotMultipliers A p a).card-1)
    let primeWindow (n : ℕ) (G : ℝ) : Finset ℕ :=
      (Finset.Ioc n (2*n)).filter (fun p : ℕ =>
        p.Prime ∧ 2*(n:ℝ)-2*G ≤ p ∧ (p:ℝ) ≤ 2*n-G)
    let SlotRepeat (A : Finset ℕ) (n : ℕ) (G : ℝ) :=
      {z : ℕ × ℕ × ℕ × ℕ // z.1 ∈ primeWindow n G ∧ z.2.1 ∈ Finset.Ioc (z.1/2) n ∧
        z.2.2.1 ∈ slotMultipliers A z.1 z.2.1 ∧ z.2.2.2 ∈ slotMultipliers A z.1 z.2.1 ∧
        z.2.2.1 < z.2.2.2}
    let repeatHeight (z : ℕ × ℕ × ℕ × ℕ) := z.2.2.2 / z.2.2.1.gcd z.2.2.2
    ∀ {A n} {G : ℝ},
      BoundedFamily A n →
      0 ≤ G →
      10*G ≤ n →
      ∀ (w : SlotRepeat A n G) {p B : ℕ},
      p.Prime →
      n < p →
      ∀ {Q : Finset ℕ},
      (∀ q ∈ Q, q.Prime ∧ B ≤ q ∧ (n+G)^3 < (q:ℝ)^3*(repeatHeight w.val)) →
      0 < B →
      ∀ (label : ℕ → ℕ),
      (∀ a ∈ Finset.Ioc (p/2) n, label a = a ∨ label a = p-a) →
      Set.InjOn label (Finset.Ioc (p/2) n) →
      (∀ a ∈ Finset.Ioc (p/2) n, ∀ b ∈ Finset.Ioc (p/2) n, label a ≤ label b+(n-p/2)) →
      ((Finset.Ioc (p/2) n).filter (fun a => ∃ q ∈ Q, q ∣ label a)).card ≤
            slotExcess A n p + 2*((n-p/2)/B+1) := by
  intro BoundedFamily slotMultipliers slotExcess primeWindow SlotRepeat repeatHeight A n G F hg width w p B hp np Q cut hB label side inj diam
  classical
  let J := Finset.Ioc (p/2) n
  obtain ⟨E,two,excluded⟩ := repeat_blocked F hg width w
  have blocked (a) (_ : a ∈ J) (q) (hq : q ∈ Q) (out : q ∉ E ∩ Q)
      (dvd : q ∣ a ∨ q ∣ p-a) : ¬∃ t : ℕ, a*t ∈ A ∧ (p-a)*t ∈ A :=
    excluded p a q (cut q hq).1 (cut q hq).2.2 (fun he => out (Finset.mem_inter.mpr ⟨he,hq⟩)) dvd
  have estimate := count_marked_slots label side blocked
    ((Finset.card_le_card Finset.inter_subset_left).trans two)
    (M := (n-p/2)/B+1) (fun q hq =>
      (hits_in_diameter (q := q) label inj diam).trans
        (Nat.add_le_add_right (Nat.div_le_div_left (cut q (Finset.mem_inter.mp hq).2).2.1 hB) 1))
  have eq : J.filter (fun a => ¬ ∃ t : ℕ, a*t ∈ A ∧ (p-a)*t ∈ A) =
      J.filter (fun a => slotMultipliers A p a = ∅) := by
    ext a
    simp only [Finset.mem_filter]
    apply and_congr_right
    intro hj
    have ha := (Nat.zero_le _).trans_lt (Finset.mem_Ioc.mp hj).1
    have mem (t : ℕ) : t ∈ slotMultipliers A p a ↔ a*t ∈ A ∧ (p-a)*t ∈ A :=
      mem_slotMultipliers ha
    simp [Finset.eq_empty_iff_forall_notMem,mem]
  rw [eq] at estimate
  exact estimate.trans (Nat.add_le_add_right (empty_le_excess F hp np) _)

end OMA.R_Erdos402_erdos_402_variants_equality_R1_H2_R1.Analytic

/- Divisor clusters for normalized multipliers -/

namespace OMA.R_Erdos402_erdos_402_variants_equality_R1_H2_R1.Analytic

/-- Fix the smallest divisor x in a cluster. Every other divisor y
injects into k_D(m) by dividing (x,y) by their common gcd. -/
theorem divisor_cluster_card :
    let divisorPairs (n D m : ℕ) : Finset (ℕ × ℕ) :=
      ((Finset.Icc 2 D) ×ˢ (Finset.Icc 2 D)).filter
        (fun z => z.1 < z.2 ∧ z.1*z.2 ∣ m ∧ m*z.2 ≤ n*z.1)
    ∀ {S : Finset ℕ} {n D m : ℕ},
      0 < m →
      n < 2*m →
      (∀ x ∈ S, x ∣ m) →
      (∀ x ∈ S, ∀ y ∈ S, m*y ≤ n*x) →
      (∀ x ∈ S, ∀ y ∈ S, y / x.gcd y ≤ D) →
      S.card ≤ (divisorPairs n D m).card+1 := by
  intro divisorPairs S n D m hm near div ratio height
  classical
  by_cases hs : S.Nonempty
  · let x := S.min' hs
    have hx : x ∈ S := S.min'_mem hs
    have xpos := Nat.pos_of_dvd_of_pos (div x hx) hm
    let f (y : ℕ) := (x / x.gcd y, y / x.gcd y)
    have room : (S.erase x).card ≤ (divisorPairs n D m).card := by
      apply Finset.card_le_card_of_injOn f
      · intro y hy
        obtain ⟨ne,hy⟩ := Finset.mem_erase.mp hy
        have xy : x < y := lt_of_le_of_ne (S.min'_le _ hy) ne.symm
        let g := x.gcd y
        let X := x/g
        let Y := y/g
        have gp : 0 < g := Nat.gcd_pos_of_pos_left _ xpos
        have Xg : X*g = x := Nat.div_mul_cancel (Nat.gcd_dvd_left ..)
        have Yg : Y*g = y := Nat.div_mul_cancel (Nat.gcd_dvd_right ..)
        have Xp : 0 < X := Nat.div_pos (Nat.gcd_le_left y xpos) gp
        have lt : X < Y := Nat.lt_of_mul_lt_mul_right (show X*g < Y*g by rwa [Xg,Yg])
        have rel : m*Y ≤ n*X := by
          apply Nat.le_of_mul_le_mul_right _ gp
          simpa only [Nat.mul_assoc, Yg, Xg] using (show m*Y*g ≤ n*X*g by
            simpa only [Nat.mul_assoc, Yg, Xg] using ratio x hx y hy)
        have two : 2 ≤ X := by
          by_contra! h
          have e : X = 1 := by omega
          have le := Nat.mul_le_mul_left m (show 2 ≤ Y by omega)
          rw [e,mul_one] at rel
          omega
        have cap : Y ≤ D := height x hx y hy
        have cop : X.Coprime Y := Nat.coprime_div_gcd_div_gcd gp
        have dvd := cop.mul_dvd_of_dvd_of_dvd
          ((Nat.div_dvd_of_dvd (Nat.gcd_dvd_left x y)).trans (div x hx))
          ((Nat.div_dvd_of_dvd (Nat.gcd_dvd_right x y)).trans (div y hy))
        exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
          ⟨Finset.mem_Icc.mpr ⟨two,lt.le.trans cap⟩,Finset.mem_Icc.mpr ⟨two.trans lt.le,cap⟩⟩,
          lt,dvd,rel⟩
      · intro y _ z _ eq
        have h₁ : x / x.gcd y = x / x.gcd z := congrArg Prod.fst eq
        have h₂ : y / x.gcd y = z / x.gcd z := congrArg Prod.snd eq
        have cpos := Nat.div_pos (Nat.gcd_le_left y xpos) (Nat.gcd_pos_of_pos_left y xpos)
        have gcdEq : x.gcd y = x.gcd z := by
          apply Nat.eq_of_mul_eq_mul_left cpos
          calc
            x/x.gcd y * x.gcd y = x := Nat.div_mul_cancel (Nat.gcd_dvd_left ..)
            _ = x/x.gcd z * x.gcd z := (Nat.div_mul_cancel (Nat.gcd_dvd_left ..)).symm
            _ = _ := by rw [h₁]
        calc
          y = y / x.gcd y * x.gcd y := (Nat.div_mul_cancel (Nat.gcd_dvd_right ..)).symm
          _ = z / x.gcd z * x.gcd z := by rw [h₂,gcdEq]
          _ = z := Nat.div_mul_cancel (Nat.gcd_dvd_right ..)
    have erased := Finset.card_erase_add_one hx
    omega
  · simp [Finset.not_nonempty_iff_eq_empty.mp hs]

private lemma gcd_exp' {x y : ℕ} (hx : 0 < x) (hy : 0 < y) (p : ℕ) :
    (x.gcd y).factorization p = min (x.factorization p) (y.factorization p) := by
  rw [Nat.factorization_gcd hx.ne' hy.ne', Finsupp.inf_apply]

/-- Projection x ↦ gcd(x,m) can only lower the reduced numerator of y/x. -/
theorem projected_numerator_dvd {m x y : ℕ} (hm : 0 < m) (hx : 0 < x) (hy : 0 < y) :
    (y.gcd m) / (x.gcd m).gcd (y.gcd m) ∣ y / x.gcd y := by
  have h₁ := Nat.gcd_pos_of_pos_left m hx
  have h₂ := Nat.gcd_pos_of_pos_left m hy
  have h₃ := Nat.gcd_pos_of_pos_left (y.gcd m) h₁
  have h₄ := Nat.gcd_pos_of_pos_left y hx
  have ha := Nat.gcd_dvd_right (x.gcd m) (y.gcd m)
  have hb := Nat.gcd_dvd_right x y
  apply (Nat.factorization_le_iff_dvd
    (Nat.div_pos (Nat.le_of_dvd h₂ ha) h₃).ne' (Nat.div_pos (Nat.le_of_dvd hy hb) h₄).ne').mp
  intro p
  simp only [Nat.factorization_div ha, Nat.factorization_div hb, Finsupp.tsub_apply,
    gcd_exp' h₁ h₂, gcd_exp' hx hm, gcd_exp' hy hm, gcd_exp' hx hy]
  omega

/-- After normalization each multiplier divides a*b. At a prime dividing a,
the gcd takes the whole a-part of y; at a prime dividing b it takes the b-part of x. -/
theorem crossed_gcd_of_divisors {a b x y : ℕ} (ha : 0 < a) (hb : 0 < b)
    (hx : 0 < x) (hy : 0 < y) (cop : a.Coprime b) (dx : x ∣ a*b) (dy : y ∣ a*b) :
    (a*x).gcd (b*y) = y.gcd a * x.gcd b := by
  have hab := Nat.mul_pos ha hb
  apply Nat.eq_of_factorization_eq (Nat.gcd_pos_of_pos_left _ (Nat.mul_pos ha hx)).ne' (by positivity)
  intro p
  have lx := (Nat.factorization_le_iff_dvd hx.ne' hab.ne').mpr dx p
  have ly := (Nat.factorization_le_iff_dvd hy.ne' hab.ne').mpr dy p
  have sep : min (a.factorization p) (b.factorization p) = 0 := by
    rw [← gcd_exp' ha hb, cop.gcd_eq_one]; simp
  simp (disch := positivity) only [gcd_exp', Nat.factorization_mul, Finsupp.add_apply] at lx ly ⊢
  omega

end OMA.R_Erdos402_erdos_402_variants_equality_R1_H2_R1.Analytic

namespace OMA.R_Erdos402_erdos_402_variants_equality_R1_H2_R1.Analytic.SplitFactors

/- The cross-factor calculation and pairwise cancellation below are adapted
from the merged equality.R1.H1.R1 reduction at 129ae869e (Apache 2.0). -/
private theorem gcd_exponent {a b : ℕ} (ha : a ≠ 0) (hb : b ≠ 0) (q : ℕ) :
    (a.gcd b).factorization q = min (a.factorization q) (b.factorization q) := by
  rw [Nat.factorization_gcd ha hb, Finsupp.inf_apply]

/-- With the two row-wise coprimality conditions, a common prime factor of
the crossed products must come from one of the two crossed pairs. -/
theorem cross_gcd {a b u v : ℕ} (ha : 0 < a) (hb : 0 < b) (hu : 0 < u) (hv : 0 < v)
    (hab : a.Coprime b) (huv : u.Coprime v) :
    (a * u).gcd (b * v) = v.gcd a * u.gcd b := by
  apply Nat.eq_of_factorization_eq
    (Nat.gcd_pos_of_pos_left _ (Nat.mul_pos ha hu)).ne'
    (Nat.mul_pos (Nat.gcd_pos_of_pos_left a hv) (Nat.gcd_pos_of_pos_left b hu)).ne'
  intro q
  have hAB : min (a.factorization q) (b.factorization q) = 0 := by
    rw [← gcd_exponent ha.ne' hb.ne', hab.gcd_eq_one]
    simp
  have hUV : min (u.factorization q) (v.factorization q) = 0 := by
    rw [← gcd_exponent hu.ne' hv.ne', huv.gcd_eq_one]
    simp
  rw [gcd_exponent (Nat.mul_pos ha hu).ne' (Nat.mul_pos hb hv).ne',
    Nat.factorization_mul ha.ne' hu.ne', Nat.factorization_mul hb.ne' hv.ne',
    Nat.factorization_mul (Nat.gcd_pos_of_pos_left a hv).ne'
      (Nat.gcd_pos_of_pos_left b hu).ne']
  simp only [Finsupp.add_apply, gcd_exponent hv.ne' ha.ne', gcd_exponent hu.ne' hb.ne']
  omega

private theorem crossed_component_bounds {a b n u v X Y Z X' Y' Z' : ℕ}
    (hU : u = X * Y * Z) (hV : v = X' * Y' * Z') (hY : 0 < Y) (hX' : 0 < X')
    (hG : (a * u).gcd (b * v) = X' * Y)
    (h : a * u ≤ (a * u).gcd (b * v) * n ∧
      b * v ≤ (a * u).gcd (b * v) * n) :
    a * X * Z ≤ n * X' ∧ b * Y' * Z' ≤ n * Y := by
  constructor
  · apply Nat.le_of_mul_le_mul_right _ hY
    calc
      a * X * Z * Y = a * u := by rw [hU]; ac_rfl
      _ ≤ (a * u).gcd (b * v) * n := h.1
      _ = n * X' * Y := by rw [hG]; ac_rfl
  · apply Nat.le_of_mul_le_mul_right _ hX'
    calc
      b * Y' * Z' * X' = b * v := by rw [hV]; ac_rfl
      _ ≤ (a * u).gcd (b * v) * n := h.2
      _ = n * Y * X' := by rw [hG]; ac_rfl

/-- Lemma 2.3 in integral form. The quotient factors left after taking the
two gcds must be 1, since their product costs more than the squared budget
as soon as it reaches 2. -/
theorem coprime_pair_factors {a b n u v : ℕ}
    (ha : 0 < a) (hb : 0 < b) (hu : 0 < u) (hv : 0 < v)
    (hab : a.Coprime b) (huv : u.Coprime v) (hlarge : n ^ 2 < 2 * a ^ 2)
    (h : a * u ≤ (a * u).gcd (b * v) * n ∧
      b * v ≤ (a * u).gcd (b * v) * n)
    (h' : a * v ≤ (a * v).gcd (b * u) * n ∧
      b * u ≤ (a * v).gcd (b * u) * n) :
    u = u.gcd a * u.gcd b ∧ v = v.gcd a * v.gcd b ∧
    a * u.gcd a ≤ n * v.gcd a ∧ a * v.gcd a ≤ n * u.gcd a ∧
    b * u.gcd b ≤ n * v.gcd b ∧ b * v.gcd b ≤ n * u.gcd b := by
  let X := u.gcd a
  let Y := u.gcd b
  let X' := v.gcd a
  let Y' := v.gcd b
  have hX : 0 < X := Nat.gcd_pos_of_pos_left _ hu
  have hY : 0 < Y := Nat.gcd_pos_of_pos_left _ hu
  have hX' : 0 < X' := Nat.gcd_pos_of_pos_left _ hv
  have hY' : 0 < Y' := Nat.gcd_pos_of_pos_left _ hv
  obtain ⟨Z, hU⟩ : X * Y ∣ u :=
    (hab.gcd_both u u).mul_dvd_of_dvd_of_dvd (Nat.gcd_dvd_left u a) (Nat.gcd_dvd_left u b)
  obtain ⟨Z', hV⟩ : X' * Y' ∣ v :=
    (hab.gcd_both v v).mul_dvd_of_dvd_of_dvd (Nat.gcd_dvd_left v a) (Nat.gcd_dvd_left v b)
  have hZ : 0 < Z := by
    by_contra! h0
    have he := Nat.eq_zero_of_le_zero h0
    rw [hU, he, Nat.mul_zero] at hu
    omega
  have hZ' : 0 < Z' := by
    by_contra! h0
    have he := Nat.eq_zero_of_le_zero h0
    rw [hV, he, Nat.mul_zero] at hv
    omega
  obtain ⟨hAX, hBY'⟩ := crossed_component_bounds hU hV hY hX' (cross_gcd ha hb hu hv hab huv) h
  obtain ⟨hAX', hBY⟩ := crossed_component_bounds hV hU hY' hX (cross_gcd ha hb hv hu hab huv.symm) h'
  have hCost : a ^ 2 * (Z * Z') ≤ n ^ 2 := by
    apply Nat.le_of_mul_le_mul_right _ (Nat.mul_pos hX hX')
    calc
      a ^ 2 * (Z * Z') * (X * X') = (a * X * Z) * (a * X' * Z') := by ring
      _ ≤ (n * X') * (n * X) := Nat.mul_le_mul hAX hAX'
      _ = n ^ 2 * (X * X') := by ring
  have hProduct : Z * Z' = 1 := by
    have hpos := Nat.mul_pos hZ hZ'
    by_contra hne
    have htwo : 2 ≤ Z * Z' := by omega
    have hmul := Nat.mul_le_mul_left (a ^ 2) htwo
    have hh : 2 * a ^ 2 ≤ n ^ 2 := (by simpa [Nat.mul_comm] using hmul.trans hCost)
    omega
  have hZOne : Z = 1 := Nat.dvd_one.mp ⟨Z', hProduct.symm⟩
  have hZ'One : Z' = 1 := Nat.dvd_one.mp ⟨Z, by simpa [Nat.mul_comm] using hProduct.symm⟩
  subst Z
  subst Z'
  simp only [Nat.mul_one] at hU hV hAX hAX' hBY hBY'
  exact ⟨hU, hV, hAX, hAX', hBY, hBY'⟩

theorem crossed_div {a b n u v g : ℕ} (hg : 0 < g) (hgu : g ∣ u) (hgv : g ∣ v)
    (h : a * u ≤ (a * u).gcd (b * v) * n ∧
      b * v ≤ (a * u).gcd (b * v) * n) :
    a * (u / g) ≤ (a * (u / g)).gcd (b * (v / g)) * n ∧
      b * (v / g) ≤ (a * (u / g)).gcd (b * (v / g)) * n := by
  let x := u / g
  let y := v / g
  have hU : x * g = u := Nat.div_mul_cancel hgu
  have hV : y * g = v := Nat.div_mul_cancel hgv
  have hAX : a * u = (a * x) * g := by rw [Nat.mul_assoc, hU]
  have hBY : b * v = (b * y) * g := by rw [Nat.mul_assoc, hV]
  rw [hAX, hBY, Nat.gcd_mul_right] at h
  exact ⟨Nat.le_of_mul_le_mul_right (by simpa only [Nat.mul_right_comm] using h.1) hg,
    Nat.le_of_mul_le_mul_right (by simpa only [Nat.mul_right_comm] using h.2) hg⟩

end OMA.R_Erdos402_erdos_402_variants_equality_R1_H2_R1.Analytic.SplitFactors

namespace OMA.R_Erdos402_erdos_402_variants_equality_R1_H2_R1.Analytic

/-- Normalize all multipliers at once. After removing their common gcd they
divide ab (BaSo96, Lemma 2.4). -/
theorem multiplier_dvd_common_scale {S : Finset ℕ} {a b n : ℕ} (ha : 0 < a) (hb : 0 < b)
    (hab : a.Coprime b) (close : n^2 < 2*a^2) (pos : ∀ t ∈ S, 0 < t)
    (cross : ∀ x ∈ S, ∀ y ∈ S, a*x ≤ (a*x).gcd (b*y)*n ∧ b*y ≤ (a*x).gcd (b*y)*n) :
    ∀ t ∈ S, t ∣ (a*b)*S.gcd id := by
  intro t ht
  have h : t ∣ S.gcd (fun y => (a*b)*id y) := by
    apply Finset.dvd_gcd
    intro y hy
    let g := t.gcd y
    have gp : 0 < g := Nat.gcd_pos_of_pos_left _ (pos t ht)
    have dt : g ∣ t := Nat.gcd_dvd_left ..
    have dy : g ∣ y := Nat.gcd_dvd_right ..
    have xt := Nat.div_pos (Nat.le_of_dvd (pos t ht) dt) gp
    have yt := Nat.div_pos (Nat.le_of_dvd (pos y hy) dy) gp
    have H := SplitFactors.coprime_pair_factors ha hb xt yt hab (Nat.coprime_div_gcd_div_gcd gp) close
      (SplitFactors.crossed_div gp dt dy (cross t ht y hy))
      (SplitFactors.crossed_div gp dy dt (cross y hy t ht))
    have d : t/g ∣ a*b := (Nat.gcd_mul_gcd_eq_iff_dvd_mul_of_coprime hab).mp H.1.symm
    simpa only [Nat.div_mul_cancel dt,id_eq] using Nat.mul_dvd_mul d dy
  simpa only [Finset.gcd_mul_left,normalize_eq] using h

private theorem pair_height_le :
    let slotMultipliers (A : Finset ℕ) (p a : ℕ) : Finset ℕ :=
      (A.image (· / a)).filter (fun d => a*d ∈ A ∧ (p-a)*d ∈ A)
    let primeWindow (n : ℕ) (G : ℝ) : Finset ℕ :=
      (Finset.Ioc n (2*n)).filter (fun p : ℕ =>
        p.Prime ∧ 2*(n:ℝ)-2*G ≤ p ∧ (p:ℝ) ≤ 2*n-G)
    let SlotRepeat (A : Finset ℕ) (n : ℕ) (G : ℝ) :=
      {z : ℕ × ℕ × ℕ × ℕ // z.1 ∈ primeWindow n G ∧ z.2.1 ∈ Finset.Ioc (z.1/2) n ∧
        z.2.2.1 ∈ slotMultipliers A z.1 z.2.1 ∧ z.2.2.2 ∈ slotMultipliers A z.1 z.2.1 ∧
        z.2.2.1 < z.2.2.2}
    let repeatHeight (z : ℕ × ℕ × ℕ × ℕ) := z.2.2.2 / z.2.2.1.gcd z.2.2.2
    ∀ {A n G} (w : SlotRepeat A n G),
      (∀ z : SlotRepeat A n G, (repeatHeight z.val) ≤ (repeatHeight w.val)) →
      ∀ {p a},
      p ∈ primeWindow n G →
      a ∈ Finset.Ioc (p/2) n →
      ∀ (d e : ℕ),
      d ∈ slotMultipliers A p a →
      e ∈ slotMultipliers A p a →
      2 ≤ (repeatHeight w.val) →
      e / d.gcd e ≤ (repeatHeight w.val) := by
  intro slotMultipliers primeWindow SlotRepeat repeatHeight A n G w maximal p a hp hj d e hd he hD
  rcases lt_trichotomy d e with lt | eq | gt
  · exact maximal ⟨(p,a,d,e),hp,hj,hd,he,lt⟩
  · subst e
    simp only [Nat.gcd_self]
    by_cases hz : d=0
    · simp [hz]
    · simpa [Nat.div_self (Nat.pos_of_ne_zero hz)] using (by omega : 1 ≤ (repeatHeight w.val))
  · have le := maximal ⟨(p,a,e,d),hp,hj,he,hd,gt⟩
    change d / e.gcd d ≤ (repeatHeight w.val) at le
    rw [Nat.gcd_comm e d] at le
    exact (Nat.div_le_div_right gt.le).trans le

/-- Per-slot upper bound of BaSo96 Lemma 2.5. A normalized multiplier is
determined by its two gcds with a and b. Each set of such gcds forms one
divisor cluster whose reduced numerators are at most the same global D. -/
theorem slot_upper_product :
    let BoundedFamily (A : Finset ℕ) (n : ℕ) : Prop :=
      A.card = n ∧ 0 ∉ A ∧ A.gcd id = 1 ∧
      (∀ x ∈ A, ∀ q : ℕ, q.Prime → q ∣ x → 2*q ≤ n) ∧
      (∀ x ∈ A, ∀ y ∈ A, x ≤ x.gcd y * n)
    let slotMultipliers (A : Finset ℕ) (p a : ℕ) : Finset ℕ :=
      (A.image (· / a)).filter (fun d => a*d ∈ A ∧ (p-a)*d ∈ A)
    let primeWindow (n : ℕ) (G : ℝ) : Finset ℕ :=
      (Finset.Ioc n (2*n)).filter (fun p : ℕ =>
        p.Prime ∧ 2*(n:ℝ)-2*G ≤ p ∧ (p:ℝ) ≤ 2*n-G)
    let SlotRepeat (A : Finset ℕ) (n : ℕ) (G : ℝ) :=
      {z : ℕ × ℕ × ℕ × ℕ // z.1 ∈ primeWindow n G ∧ z.2.1 ∈ Finset.Ioc (z.1/2) n ∧
        z.2.2.1 ∈ slotMultipliers A z.1 z.2.1 ∧ z.2.2.2 ∈ slotMultipliers A z.1 z.2.1 ∧
        z.2.2.1 < z.2.2.2}
    let repeatHeight (z : ℕ × ℕ × ℕ × ℕ) := z.2.2.2 / z.2.2.1.gcd z.2.2.2
    let divisorPairs (n D m : ℕ) : Finset (ℕ × ℕ) :=
      ((Finset.Icc 2 D) ×ˢ (Finset.Icc 2 D)).filter
        (fun z => z.1 < z.2 ∧ z.1*z.2 ∣ m ∧ m*z.2 ≤ n*z.1)
    ∀ {A n} {G : ℝ},
      BoundedFamily A n →
      ∀ (w : SlotRepeat A n G),
      (∀ z : SlotRepeat A n G, (repeatHeight z.val) ≤ (repeatHeight w.val)) →
      ∀ {p a : ℕ},
      p ∈ primeWindow n G →
      a ∈ Finset.Ioc (p/2) n →
      n^2 < 2*a^2 →
      n < 2*(p-a) →
      (slotMultipliers A p a).card ≤
            ((divisorPairs n (repeatHeight w.val) a).card+1)*((divisorPairs n (repeatHeight w.val) (p-a)).card+1) := by
  intro BoundedFamily slotMultipliers primeWindow SlotRepeat repeatHeight divisorPairs A n G F w maximal p a hp hj close near
  classical
  let b := p-a
  let S := slotMultipliers A p a
  obtain ⟨interval,prime,_⟩ := Finset.mem_filter.mp hp
  obtain ⟨np,_⟩ := Finset.mem_Ioc.mp interval
  obtain ⟨lo,hi⟩ := Finset.mem_Ioc.mp hj
  have ha : 0 < a := by omega
  have hb : 0 < b := by dsimp [b]; omega
  have ba : b ≤ a := by dsimp [b]; omega
  have hab : a.Coprime b := ResidueCounting.pairCoprime prime np (Finset.mem_Icc.mpr ⟨by omega,hi⟩)
  have raw (t) (ht : t ∈ S) : a*t ∈ A ∧ b*t ∈ A := (mem_slotMultipliers ha).mp ht
  have pos (t) (ht : t ∈ S) : 0 < t := Nat.pos_of_ne_zero (fun e => F.2.1 (by simpa [e] using (raw t ht).1))
  have cross (x) (hx : x ∈ S) (y) (hy : y ∈ S) :
      a*x ≤ (a*x).gcd (b*y)*n ∧ b*y ≤ (a*x).gcd (b*y)*n :=
    ⟨F.2.2.2.2 _ (raw x hx).1 _ (raw y hy).2,
      by simpa only [Nat.gcd_comm (b*y)] using F.2.2.2.2 _ (raw y hy).2 _ (raw x hx).1⟩
  change S.card ≤ _
  by_cases hs : S.Nonempty
  · let g := S.gcd id
    let T := S.image (· / g)
    have dvd (t) (ht : t ∈ S) : g ∣ t := Finset.gcd_dvd ht
    have gp : 0 < g := by
      obtain ⟨t,ht⟩ := hs
      exact Nat.pos_of_ne_zero (Finset.gcd_ne_zero_iff.mpr ⟨t,ht,(pos t ht).ne'⟩)
    have recover (t) (ht : t ∈ S) : g*(t/g)=t := Nat.mul_div_cancel' (dvd t ht)
    have liftMem (u) (hu : u ∈ T) : g*u ∈ S := by
      obtain ⟨t,ht,rfl⟩ := Finset.mem_image.mp hu
      rwa [recover t ht]
    have positive (u) (hu : u ∈ T) : 0 < u := Nat.pos_of_ne_zero
      (fun hz => by have := pos _ (liftMem u hu); simp_all)
    have divAB (u) (hu : u ∈ T) : u ∣ a*b := by
      have d := multiplier_dvd_common_scale ha hb hab close pos cross _ (liftMem u hu)
      change g*u ∣ (a*b)*g at d
      rw [Nat.mul_comm (a*b) g] at d
      exact Nat.dvd_of_mul_dvd_mul_left gp d
    have proj (u) (hu : u ∈ T) := (Nat.gcd_mul_gcd_eq_iff_dvd_mul_of_coprime hab).mpr (divAB u hu)
    have bounds (u) (hu : u ∈ T) (v) (hv : v ∈ T) :
        a*(u.gcd a) ≤ n*(v.gcd a) ∧ b*(v.gcd b) ≤ n*(u.gcd b) := by
      have h := cross _ (liftMem u hu) _ (liftMem v hv)
      rw [Nat.mul_left_comm a g u, Nat.mul_left_comm b g v, Nat.gcd_mul_left, Nat.mul_assoc] at h
      obtain ⟨h₁,h₂⟩ := h
      have k₁ := Nat.le_of_mul_le_mul_left h₁ gp
      have k₂ := Nat.le_of_mul_le_mul_left h₂ gp
      rw [crossed_gcd_of_divisors ha hb (positive u hu) (positive v hv) hab (divAB u hu) (divAB v hv)] at k₁ k₂
      constructor
      · refine Nat.le_of_mul_le_mul_right (c := u.gcd b) ?_ (Nat.gcd_pos_of_pos_left _ (positive u hu))
        calc
          a*u.gcd a*u.gcd b = a*u := by rw [Nat.mul_assoc,proj u hu]
          _ ≤ _ := k₁
          _ = _ := by ring
      · refine Nat.le_of_mul_le_mul_right (c := v.gcd a) ?_ (Nat.gcd_pos_of_pos_left _ (positive v hv))
        calc
          b*v.gcd b*v.gcd a = b*v := by rw [Nat.mul_assoc, Nat.mul_comm (v.gcd b),proj v hv]
          _ ≤ _ := k₂
          _ = _ := by ring
    have cap (m : ℕ) (hm : 0 < m) (u) (hu : u ∈ T) (v) (hv : v ∈ T) :
        (v.gcd m) / (u.gcd m).gcd (v.gcd m) ≤ (repeatHeight w.val) := by
      have H := pair_height_le w maximal hp hj (g*u) (g*v) (liftMem u hu) (liftMem v hv) (repeat_height_bounds F w).1
      rw [Nat.gcd_mul_left, Nat.mul_div_mul_left _ _ gp] at H
      apply le_trans _ H
      exact Nat.le_of_dvd (Nat.div_pos (Nat.gcd_le_right u (positive v hv)) (Nat.gcd_pos_of_pos_left v (positive u hu)))
        (projected_numerator_dvd hm (positive u hu) (positive v hv))
    let X := T.image (fun u => u.gcd a)
    let Y := T.image (fun u => u.gcd b)
    have cx : X.card ≤ (divisorPairs n (repeatHeight w.val) a).card+1 := by
      apply divisor_cluster_card ha (by omega)
      · rintro _ hx; obtain ⟨u,_,rfl⟩ := Finset.mem_image.mp hx; exact Nat.gcd_dvd_right ..
      · rintro _ hx _ hy; obtain ⟨u,hu,rfl⟩ := Finset.mem_image.mp hx; obtain ⟨v,hv,rfl⟩ := Finset.mem_image.mp hy
        exact (bounds v hv u hu).1
      · rintro _ hx _ hy; obtain ⟨u,hu,rfl⟩ := Finset.mem_image.mp hx; obtain ⟨v,hv,rfl⟩ := Finset.mem_image.mp hy
        exact cap a ha u hu v hv
    have cy : Y.card ≤ (divisorPairs n (repeatHeight w.val) b).card+1 := by
      apply divisor_cluster_card hb near
      · rintro _ hx; obtain ⟨u,_,rfl⟩ := Finset.mem_image.mp hx; exact Nat.gcd_dvd_right ..
      · rintro _ hx _ hy; obtain ⟨u,hu,rfl⟩ := Finset.mem_image.mp hx; obtain ⟨v,hv,rfl⟩ := Finset.mem_image.mp hy
        exact (bounds u hu v hv).2
      · rintro _ hx _ hy; obtain ⟨u,hu,rfl⟩ := Finset.mem_image.mp hx; obtain ⟨v,hv,rfl⟩ := Finset.mem_image.mp hy
        exact cap b hb u hu v hv
    calc
      S.card = T.card := (Finset.card_image_of_injOn (by
        intro u hu v hv h
        change u/g=v/g at h
        rw [← recover u hu, ← recover v hv, h])).symm
      _ ≤ (X ×ˢ Y).card := Finset.card_le_card_of_injOn (fun u : ℕ => (u.gcd a,u.gcd b))
        (fun u hu => Finset.mem_product.mpr ⟨Finset.mem_image_of_mem _ hu,Finset.mem_image_of_mem _ hu⟩)
        (by
          intro u hu v hv h
          exact (proj u hu).symm.trans ((congrArg (fun z : ℕ × ℕ => z.1*z.2) h).trans (proj v hv)))
      _ = _ := Finset.card_product X Y
      _ ≤ _ := Nat.mul_le_mul cx cy
  · simp [Finset.not_nonempty_iff_eq_empty.mp hs]

end OMA.R_Erdos402_erdos_402_variants_equality_R1_H2_R1.Analytic

/- Counting vacant slots on both sides of a prime -/

namespace OMA.R_Erdos402_erdos_402_variants_equality_R1_H2_R1.Analytic

/-- The finite form of the two-sided empty-slot estimate on p−n ≤ α ≤ n
in the proof of Lemma 4.2. Reflection accounts for the factor of two. -/
theorem full_interval_marked_le :
    let BoundedFamily (A : Finset ℕ) (n : ℕ) : Prop :=
      A.card = n ∧ 0 ∉ A ∧ A.gcd id = 1 ∧
      (∀ x ∈ A, ∀ q : ℕ, q.Prime → q ∣ x → 2*q ≤ n) ∧
      (∀ x ∈ A, ∀ y ∈ A, x ≤ x.gcd y * n)
    let slotMultipliers (A : Finset ℕ) (p a : ℕ) : Finset ℕ :=
      (A.image (· / a)).filter (fun d => a*d ∈ A ∧ (p-a)*d ∈ A)
    let slotExcess (A : Finset ℕ) (n p : ℕ) : ℕ :=
      ∑ a ∈ Finset.Ioc (p/2) n, ((slotMultipliers A p a).card-1)
    let primeWindow (n : ℕ) (G : ℝ) : Finset ℕ :=
      (Finset.Ioc n (2*n)).filter (fun p : ℕ =>
        p.Prime ∧ 2*(n:ℝ)-2*G ≤ p ∧ (p:ℝ) ≤ 2*n-G)
    let SlotRepeat (A : Finset ℕ) (n : ℕ) (G : ℝ) :=
      {z : ℕ × ℕ × ℕ × ℕ // z.1 ∈ primeWindow n G ∧ z.2.1 ∈ Finset.Ioc (z.1/2) n ∧
        z.2.2.1 ∈ slotMultipliers A z.1 z.2.1 ∧ z.2.2.2 ∈ slotMultipliers A z.1 z.2.1 ∧
        z.2.2.1 < z.2.2.2}
    let repeatHeight (z : ℕ × ℕ × ℕ × ℕ) := z.2.2.2 / z.2.2.1.gcd z.2.2.2
    ∀ {A n} {G : ℝ},
      BoundedFamily A n →
      10 ≤ n →
      0 ≤ G →
      10*G ≤ n →
      ∀ (w : SlotRepeat A n G) {p B : ℕ},
      p ∈ primeWindow n G →
      ∀ {Q : Finset ℕ},
      0 < B →
      (∀ q ∈ Q, q.Prime ∧ B ≤ q ∧ (n+G)^3 < (q:ℝ)^3*(repeatHeight w.val)) →
      ((Finset.Icc (p-n) n).filter (fun a => ∃ q ∈ Q, q ∣ a)).card ≤
            2*slotExcess A n p + 4*((n-p/2)/B+1) := by
  intro BoundedFamily slotMultipliers slotExcess primeWindow SlotRepeat repeatHeight A n G F hn hg width w p B hp Q hB cut
  classical
  obtain ⟨pw,pr,_,_⟩ := Finset.mem_filter.mp hp
  obtain ⟨np,_⟩ := Finset.mem_Ioc.mp pw
  obtain ⟨k,odd⟩ := pr.odd_of_ne_two (by omega)
  let J := Finset.Ioc (p/2) n
  let high := J.filter (fun a => ∃ q ∈ Q, q ∣ a)
  let low := J.filter (fun a => ∃ q ∈ Q, q ∣ p-a)
  have range {a : ℕ} (ha : a ∈ J) := Finset.mem_Ioc.mp ha
  have highCount : high.card ≤ slotExcess A n p + 2*((n-p/2)/B+1) := marked_side_le_excess F hg width w pr np cut hB id
    (fun _ _ => Or.inl rfl) Function.injective_id.injOn
    (fun i hi j hj => by have := range hi; have := range hj; change i ≤ j+(n-p/2); omega)
  have lowCount : low.card ≤ slotExcess A n p + 2*((n-p/2)/B+1) := marked_side_le_excess F hg width w pr np cut hB (p-·)
    (fun _ _ => Or.inr rfl)
    (by intro i hi j hj e; have := range hi; have := range hj; change p-i=p-j at e; omega)
    (by intro i hi j hj; have := range hi; have := range hj; change p-i ≤ p-j+(n-p/2); omega)
  have sub : (Finset.Icc (p-n) n).filter (fun a => ∃ q ∈ Q, q ∣ a) ⊆ high ∪ low.image (p-·) := by
    intro a ha
    obtain ⟨hi,hq⟩ := Finset.mem_filter.mp ha
    obtain ⟨lo,up⟩ := Finset.mem_Icc.mp hi
    by_cases half : p/2 < a
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨half,up⟩,hq⟩)
    · have reflect_eq : p-(p-a) = a := by omega
      apply Finset.mem_union_right _
      refine Finset.mem_image.mpr ⟨p-a,Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨by omega,by omega⟩,?_⟩,reflect_eq⟩
      simpa only [reflect_eq] using hq
  have cnt := (Finset.card_le_card sub).trans ((Finset.card_union_le _ _).trans
    (Nat.add_le_add_left (Finset.card_image_le (s := low)) high.card))
  omega

/-- Distinct large prime factors cannot label the same integer at most n.
This is the injectivity behind the sum of prime-count differences in §4. -/
private lemma unique_large_prime {x n q r : ℕ} (hx : 0 < x) (le : x ≤ n)
    (pq : q.Prime) (pr : r.Prime) (dq : q ∣ x) (dr : r ∣ x)
    (hq : n < q^2) (hr : n < r^2) : q = r := by
  by_contra ne
  have cap := (Nat.le_of_dvd hx (((Nat.coprime_primes pq pr).mpr ne).mul_dvd_of_dvd_of_dvd dq dr)).trans le
  rcases le_total q r with lt | lt
  · have sq : q^2 ≤ q*r := by simpa [pow_two] using Nat.mul_le_mul_left q lt
    exact hq.not_ge (sq.trans cap)
  · have sq : r^2 ≤ q*r := by simpa [pow_two] using Nat.mul_le_mul_right r lt
    exact hr.not_ge (sq.trans cap)

/-- Each prime counted at cofactor r gives a distinct marked integer rq. -/
theorem cofactor_prime_count_le :
    let primesBetween (x y : ℝ) := Nat.primesLE ⌊y⌋₊ \ Nat.primesLE ⌊x⌋₊
    ∀ {n p : ℕ},
      n < p →
      ∀ (R Q : Finset ℕ),
      (∀ r ∈ R, 0 < r) →
      (∀ r ∈ R, ∀ q ∈ primesBetween (((p:ℝ)-n)/r) ((n:ℝ)/r),
      q ∈ Q ∧ n < q^2) →
      (∑ r ∈ R, (primesBetween (((p:ℝ)-n)/r) ((n:ℝ)/r)).card) ≤
            ((Finset.Icc (p-n) n).filter (fun a => ∃ q ∈ Q, q ∣ a)).card := by
  intro primesBetween n p np R Q positive eligible
  classical
  let primes r := primesBetween (((p:ℝ)-n)/(r:ℕ)) ((n:ℝ)/r)
  let S := R.sigma primes
  have data (z : (r : ℕ) × ℕ) (hz : z ∈ S) :
      z.2.Prime ∧ z.2 ∈ Q ∧ n < z.2^2 ∧ p-n < z.1*z.2 ∧ z.1*z.2 ≤ n := by
    obtain ⟨hr,hq⟩ := Finset.mem_sigma.mp hz
    have rp : (0:ℝ) < z.1 := by exact_mod_cast positive _ hr
    have below : (0:ℝ) ≤ p-n := sub_nonneg.mpr (by exact_mod_cast np.le)
    obtain ⟨pr,lo,hi⟩ := (mem_primesBetween (div_nonneg below rp.le) (by positivity)).mp hq
    have l := (div_lt_iff₀ rp).mp lo
    have u := (le_div_iff₀ rp).mp hi
    obtain ⟨ok,sq⟩ := eligible _ hr _ hq
    refine ⟨pr,ok,sq,?_,?_⟩
    · have h : (p:ℝ)-n < z.1*z.2 := by linarith
      exact_mod_cast (by simpa only [Nat.cast_sub np.le] using h : ((p-n:ℕ):ℝ) < (z.1:ℝ)*z.2)
    · exact_mod_cast (show (z.1:ℝ)*z.2 ≤ n by linarith)
  rw [← Finset.card_sigma]
  apply Finset.card_le_card_of_injOn (fun z : (r : ℕ) × ℕ => z.1*z.2)
  · intro z hz
    obtain ⟨_,hq,_,lo,hi⟩ := data z hz
    exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨lo.le,hi⟩,z.2,hq,dvd_mul_left ..⟩
  · rintro ⟨r,q⟩ hz ⟨s,t⟩ hw eq
    obtain ⟨pq,_,sq,lo,hi⟩ := data _ hz
    obtain ⟨pt,_,st,_,_⟩ := data _ hw
    change r*q=s*t at eq
    have same : q = t := unique_large_prime ((Nat.zero_le _).trans_lt lo) hi pq pt
      (dvd_mul_left ..) (eq ▸ dvd_mul_left ..) sq st
    subst t
    have := Nat.eq_of_mul_eq_mul_right pq.pos eq
    subst s
    rfl

end OMA.R_Erdos402_erdos_402_variants_equality_R1_H2_R1.Analytic

namespace OMA.R_Erdos402_erdos_402_variants_equality_R1_H2_R1.Analytic

theorem density_slot_counts :
    let primeWindow (n : ℕ) (G : ℝ) : Finset ℕ :=
      (Finset.Ioc n (2*n)).filter (fun p : ℕ =>
        p.Prime ∧ 2*(n:ℝ)-2*G ≤ p ∧ (p:ℝ) ≤ 2*n-G)
    let primesBetween (x y : ℝ) := Nat.primesLE ⌊y⌋₊ \ Nat.primesLE ⌊x⌋₊
    let PrimeDensity (n : ℕ) (G θ : ℝ) : Prop :=
      (θ*G / Real.log n ≤ (primesBetween (2*n-2*G) (2*n-G)).card) ∧
      (∀ y r : ℝ, G ≤ y → y ≤ n → 1 ≤ r → r ≤ n/G →
        θ*y / (r*Real.log n) ≤ (primesBetween ((n-y)/r) (n/r)).card)
    let SlotPrimeCounts (n p : ℕ) (θ K : ℝ) : Prop :=
      ∀ r : ℕ, 0 < r → (r:ℝ) ≤ K →
        θ*(2*(n:ℝ)-p)/((r:ℝ)*Real.log n) ≤ (primesBetween (((p:ℝ)-n)/r) ((n:ℝ)/r)).card
    ∀ {n p : ℕ} {G θ : ℝ},
      PrimeDensity n G θ →
      p ∈ primeWindow n G →
      SlotPrimeCounts n p θ (n/G) := by
  intro primeWindow primesBetween PrimeDensity SlotPrimeCounts n p G θ hd hp
  obtain ⟨hw,_,_,pu⟩ := Finset.mem_filter.mp hp
  have np : (n:ℝ) < p := by exact_mod_cast (Finset.mem_Ioc.mp hw).1
  intro r hr cap
  have H := hd.2 (2*(n:ℝ)-p) r (by linarith) (by linarith) (by exact_mod_cast hr) cap
  rwa [show (n:ℝ)-(2*n-p) = p-n by ring] at H

/-- The cofactor sum in the proof of Lemma 4.2, with its exception term.
B is a lower bound on the primes actually counted. Strictness at the lower
endpoint permits the cubic cutoff to be attained at B. -/
theorem harmonic_lower_of_counts :
    let BoundedFamily (A : Finset ℕ) (n : ℕ) : Prop :=
      A.card = n ∧ 0 ∉ A ∧ A.gcd id = 1 ∧
      (∀ x ∈ A, ∀ q : ℕ, q.Prime → q ∣ x → 2*q ≤ n) ∧
      (∀ x ∈ A, ∀ y ∈ A, x ≤ x.gcd y * n)
    let slotMultipliers (A : Finset ℕ) (p a : ℕ) : Finset ℕ :=
      (A.image (· / a)).filter (fun d => a*d ∈ A ∧ (p-a)*d ∈ A)
    let slotExcess (A : Finset ℕ) (n p : ℕ) : ℕ :=
      ∑ a ∈ Finset.Ioc (p/2) n, ((slotMultipliers A p a).card-1)
    let primeWindow (n : ℕ) (G : ℝ) : Finset ℕ :=
      (Finset.Ioc n (2*n)).filter (fun p : ℕ =>
        p.Prime ∧ 2*(n:ℝ)-2*G ≤ p ∧ (p:ℝ) ≤ 2*n-G)
    let SlotRepeat (A : Finset ℕ) (n : ℕ) (G : ℝ) :=
      {z : ℕ × ℕ × ℕ × ℕ // z.1 ∈ primeWindow n G ∧ z.2.1 ∈ Finset.Ioc (z.1/2) n ∧
        z.2.2.1 ∈ slotMultipliers A z.1 z.2.1 ∧ z.2.2.2 ∈ slotMultipliers A z.1 z.2.1 ∧
        z.2.2.1 < z.2.2.2}
    let repeatHeight (z : ℕ × ℕ × ℕ × ℕ) := z.2.2.2 / z.2.2.1.gcd z.2.2.2
    let primesBetween (x y : ℝ) := Nat.primesLE ⌊y⌋₊ \ Nat.primesLE ⌊x⌋₊
    let SlotPrimeCounts (n p : ℕ) (θ K : ℝ) : Prop :=
      ∀ r : ℕ, 0 < r → (r:ℝ) ≤ K →
        θ*(2*(n:ℝ)-p)/((r:ℝ)*Real.log n) ≤ (primesBetween (((p:ℝ)-n)/r) ((n:ℝ)/r)).card
    ∀ {A n} {G θ K : ℝ},
      BoundedFamily A n →
      10 ≤ n →
      0 < G →
      10*G ≤ n →
      ∀ (w : SlotRepeat A n G) {p B : ℕ},
      p ∈ primeWindow n G →
      0 < B →
      n ≤ B^2 →
      (n+G)^3 ≤ (B:ℝ)^3*(repeatHeight w.val) →
      ∀ (R : Finset ℕ),
      (∀ r ∈ R, 0 < r ∧ (r:ℝ) ≤ K) →
      (∀ r ∈ R, (B:ℝ) ≤ ((p:ℝ)-n)/r) →
      SlotPrimeCounts n p θ K →
      θ*(2*(n:ℝ)-p)/Real.log n * (∑ r ∈ R, 1/(r:ℝ)) ≤
            2*(slotExcess A n p:ℝ) + 4*(((n-p/2)/B+1:ℕ):ℝ) := by
  intro BoundedFamily slotMultipliers slotExcess primeWindow SlotRepeat repeatHeight primesBetween SlotPrimeCounts A n G θ K F hn hG width w p B hp hB square cut R rangeR above counts
  classical
  obtain ⟨window,_,pl,pu⟩ := Finset.mem_filter.mp hp
  obtain ⟨np,_⟩ := Finset.mem_Ioc.mp window
  have np' : (n:ℝ) < p := by exact_mod_cast np
  let Q := (Nat.primesLE n).filter (B < ·)
  have elig (r) (hr : r ∈ R) (q) (hq : q ∈ primesBetween (((p:ℝ)-n)/r) ((n:ℝ)/r)) :
      q ∈ Q ∧ n < q^2 := by
    have rp : (0:ℝ) < r := by exact_mod_cast (rangeR r hr).1
    obtain ⟨pr,lo,hi⟩ := (mem_primesBetween (div_nonneg (sub_nonneg.mpr np'.le) rp.le) (by positivity)).mp hq
    have gt : B < q := by exact_mod_cast (above r hr).trans_lt lo
    have r1 : (1:ℝ) ≤ r := by exact_mod_cast (rangeR r hr).1
    have le : q ≤ n := by exact_mod_cast hi.trans (div_le_self (by positivity) r1)
    exact ⟨Finset.mem_filter.mpr ⟨Nat.mem_primesLE.mpr ⟨le,pr⟩,gt⟩,square.trans_lt (by gcongr)⟩
  have gap (q) (hq : q ∈ Q) : q.Prime ∧ B ≤ q ∧ (n+G)^3 < (q:ℝ)^3*(repeatHeight w.val) := by
    obtain ⟨mem,gt⟩ := Finset.mem_filter.mp hq
    have gt' : (B:ℝ) < q := by exact_mod_cast gt
    have D : (0:ℝ) < (repeatHeight w.val) := by exact_mod_cast (show 0 < (repeatHeight w.val) from (by decide : 0 < 2).trans_le (repeat_height_bounds F w).1)
    exact ⟨(Nat.mem_primesLE.mp mem).2,gt.le,cut.trans_lt (by gcongr)⟩
  have count := (cofactor_prime_count_le np R Q (fun r hr => (rangeR r hr).1) elig).trans
    (full_interval_marked_le F hn hG.le width w hp hB gap)
  calc
    _ = ∑ r ∈ R, θ*(2*(n:ℝ)-p)/((r:ℝ)*Real.log n) := by
      rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intros; ring
    _ ≤ ∑ r ∈ R, ((primesBetween (((p:ℝ)-n)/r) ((n:ℝ)/r)).card : ℝ) := by
      apply Finset.sum_le_sum
      intro r hr
      exact counts r (rangeR r hr).1 (rangeR r hr).2
    _ ≤ _ := by exact_mod_cast count

/-- Specialization to the original density range in Lemma 6.1. -/
theorem harmonic_lower :
    let BoundedFamily (A : Finset ℕ) (n : ℕ) : Prop :=
      A.card = n ∧ 0 ∉ A ∧ A.gcd id = 1 ∧
      (∀ x ∈ A, ∀ q : ℕ, q.Prime → q ∣ x → 2*q ≤ n) ∧
      (∀ x ∈ A, ∀ y ∈ A, x ≤ x.gcd y * n)
    let slotMultipliers (A : Finset ℕ) (p a : ℕ) : Finset ℕ :=
      (A.image (· / a)).filter (fun d => a*d ∈ A ∧ (p-a)*d ∈ A)
    let slotExcess (A : Finset ℕ) (n p : ℕ) : ℕ :=
      ∑ a ∈ Finset.Ioc (p/2) n, ((slotMultipliers A p a).card-1)
    let primeWindow (n : ℕ) (G : ℝ) : Finset ℕ :=
      (Finset.Ioc n (2*n)).filter (fun p : ℕ =>
        p.Prime ∧ 2*(n:ℝ)-2*G ≤ p ∧ (p:ℝ) ≤ 2*n-G)
    let SlotRepeat (A : Finset ℕ) (n : ℕ) (G : ℝ) :=
      {z : ℕ × ℕ × ℕ × ℕ // z.1 ∈ primeWindow n G ∧ z.2.1 ∈ Finset.Ioc (z.1/2) n ∧
        z.2.2.1 ∈ slotMultipliers A z.1 z.2.1 ∧ z.2.2.2 ∈ slotMultipliers A z.1 z.2.1 ∧
        z.2.2.1 < z.2.2.2}
    let repeatHeight (z : ℕ × ℕ × ℕ × ℕ) := z.2.2.2 / z.2.2.1.gcd z.2.2.2
    let primesBetween (x y : ℝ) := Nat.primesLE ⌊y⌋₊ \ Nat.primesLE ⌊x⌋₊
    let PrimeDensity (n : ℕ) (G θ : ℝ) : Prop :=
      (θ*G / Real.log n ≤ (primesBetween (2*n-2*G) (2*n-G)).card) ∧
      (∀ y r : ℝ, G ≤ y → y ≤ n → 1 ≤ r → r ≤ n/G →
        θ*y / (r*Real.log n) ≤ (primesBetween ((n-y)/r) (n/r)).card)
    ∀ {A n} {G θ : ℝ},
      BoundedFamily A n →
      10 ≤ n →
      0 < G →
      10*G ≤ n →
      PrimeDensity n G θ →
      ∀ (w : SlotRepeat A n G) {p B : ℕ},
      p ∈ primeWindow n G →
      0 < B →
      n ≤ B^2 →
      (n+G)^3 ≤ (B:ℝ)^3*(repeatHeight w.val) →
      ∀ (R : Finset ℕ),
      (∀ r ∈ R, 0 < r ∧ (r:ℝ) ≤ n/G) →
      (∀ r ∈ R, (B:ℝ) ≤ ((p:ℝ)-n)/r) →
      θ*(2*(n:ℝ)-p)/Real.log n * (∑ r ∈ R, 1/(r:ℝ)) ≤
            2*(slotExcess A n p:ℝ) + 4*(((n-p/2)/B+1:ℕ):ℝ) := by
  intro BoundedFamily slotMultipliers slotExcess primeWindow SlotRepeat repeatHeight primesBetween PrimeDensity A n G θ F hn hG width density w p B hp hB square cut R rangeR above
  exact harmonic_lower_of_counts F hn hG width w hp hB square cut R rangeR above (density_slot_counts density hp)

end OMA.R_Erdos402_erdos_402_variants_equality_R1_H2_R1.Analytic

namespace OMA.R_Erdos402_erdos_402_variants_equality_R1_H2_R1.Analytic

/-- The other contribution in §4.2. For small primes we count multiples
directly, alongside the prime counts at large cofactors. Squares exceeding
n make the two families disjoint. -/
theorem mixed_prime_lower :
    let BoundedFamily (A : Finset ℕ) (n : ℕ) : Prop :=
      A.card = n ∧ 0 ∉ A ∧ A.gcd id = 1 ∧
      (∀ x ∈ A, ∀ q : ℕ, q.Prime → q ∣ x → 2*q ≤ n) ∧
      (∀ x ∈ A, ∀ y ∈ A, x ≤ x.gcd y * n)
    let slotMultipliers (A : Finset ℕ) (p a : ℕ) : Finset ℕ :=
      (A.image (· / a)).filter (fun d => a*d ∈ A ∧ (p-a)*d ∈ A)
    let slotExcess (A : Finset ℕ) (n p : ℕ) : ℕ :=
      ∑ a ∈ Finset.Ioc (p/2) n, ((slotMultipliers A p a).card-1)
    let primeWindow (n : ℕ) (G : ℝ) : Finset ℕ :=
      (Finset.Ioc n (2*n)).filter (fun p : ℕ =>
        p.Prime ∧ 2*(n:ℝ)-2*G ≤ p ∧ (p:ℝ) ≤ 2*n-G)
    let SlotRepeat (A : Finset ℕ) (n : ℕ) (G : ℝ) :=
      {z : ℕ × ℕ × ℕ × ℕ // z.1 ∈ primeWindow n G ∧ z.2.1 ∈ Finset.Ioc (z.1/2) n ∧
        z.2.2.1 ∈ slotMultipliers A z.1 z.2.1 ∧ z.2.2.2 ∈ slotMultipliers A z.1 z.2.1 ∧
        z.2.2.1 < z.2.2.2}
    let repeatHeight (z : ℕ × ℕ × ℕ × ℕ) := z.2.2.2 / z.2.2.1.gcd z.2.2.2
    let primesBetween (x y : ℝ) := Nat.primesLE ⌊y⌋₊ \ Nat.primesLE ⌊x⌋₊
    ∀ {A n} {G : ℝ},
      BoundedFamily A n →
      10 ≤ n →
      0 ≤ G →
      10*G ≤ n →
      ∀ (w : SlotRepeat A n G) {p B : ℕ},
      p ∈ primeWindow n G →
      0<B →
      ∀ (R U V : Finset ℕ),
      Disjoint U V →
      (∀ q ∈ U ∪ V, q.Prime ∧ B ≤ q ∧ n < q^2 ∧ (n+G)^3 < (q:ℝ)^3*(repeatHeight w.val)) →
      (∀ r ∈ R, 0<r) →
      (∀ r ∈ R, ∀ q ∈ primesBetween (((p:ℝ)-n)/r) ((n:ℝ)/r), q ∈ V) →
      (∑ r ∈ R, (primesBetween (((p:ℝ)-n)/r) ((n:ℝ)/r)).card) +
            (∑ q ∈ U, (n/q-(p-n)/q)) ≤ 2*slotExcess A n p+4*((n-p/2)/B+1) := by
  intro BoundedFamily slotMultipliers slotExcess primeWindow SlotRepeat repeatHeight primesBetween A n G F hn g width w p B hp bp R U V dis cut rpos large
  classical
  let I := Finset.Icc (p-n) n
  let marks (Q : Finset ℕ) := I.filter (fun a => ∃ q ∈ Q, q ∣ a)
  have np := (Finset.mem_Ioc.mp (Finset.mem_filter.mp hp).1).1
  have high : _ ≤ (marks V).card := cofactor_prime_count_le np R V rpos (by
    intro r hr q hq
    have hv := large r hr q hq
    exact ⟨hv,(cut q (Finset.mem_union_right _ hv)).2.2.1⟩)
  let T := U.sigma (fun q => Finset.Ioc ((p-n)/q) (n/q))
  have item {q k : ℕ} (h : (⟨q,k⟩ : (q : ℕ) × ℕ) ∈ T) :
      q ∈ U ∧ q.Prime ∧ n<q^2 ∧ p-n<k*q ∧ k*q ≤ n := by
    obtain ⟨hu,hk⟩ := Finset.mem_sigma.mp h
    change q ∈ U at hu
    change k ∈ Finset.Ioc ((p-n)/q) (n/q) at hk
    obtain ⟨lo,hi⟩ := Finset.mem_Ioc.mp hk
    obtain ⟨prime,_,sq,_⟩ := cut q (Finset.mem_union_left _ hu)
    exact ⟨hu,prime,sq,(Nat.div_lt_iff_lt_mul prime.pos).mp lo,(Nat.le_div_iff_mul_le prime.pos).mp hi⟩
  have small : T.card ≤ (marks U).card := by
    apply Finset.card_le_card_of_injOn (fun z : (q : ℕ) × ℕ => z.2*z.1)
    · rintro ⟨q,k⟩ h
      obtain ⟨hu,_,_,lo,hi⟩ := item h
      exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨lo.le,hi⟩,q,hu,dvd_mul_left ..⟩
    · rintro ⟨q,k⟩ hz ⟨r,j⟩ hw eq
      obtain ⟨_,pq,sq,lo,hi⟩ := item hz
      obtain ⟨_,pr,sr,_,_⟩ := item hw
      change k*q=j*r at eq
      have qr := unique_large_prime ((Nat.zero_le _).trans_lt lo) hi pq pr
        (dvd_mul_left ..) (eq ▸ dvd_mul_left ..) sq sr
      subst r
      have kj := Nat.eq_of_mul_eq_mul_right pq.pos eq
      subst j
      rfl
  have separated : Disjoint (marks V) (marks U) := by
    apply Finset.disjoint_left.mpr
    intro a hv hu
    obtain ⟨ia,q,hq,dq⟩ := Finset.mem_filter.mp hv
    obtain ⟨_,r,hr,dr⟩ := Finset.mem_filter.mp hu
    obtain ⟨lo,hi⟩ := Finset.mem_Icc.mp ia
    have Q := cut q (Finset.mem_union_right _ hq)
    have H := cut r (Finset.mem_union_left _ hr)
    have eq := unique_large_prime (by omega : 0<a) hi Q.1 H.1 dq dr Q.2.2.1 H.2.2.1
    exact Finset.disjoint_left.mp dis hr (eq ▸ hq)
  have sub : marks V ∪ marks U ⊆ marks (U ∪ V) := by
    intro a ha
    rcases Finset.mem_union.mp ha with h | h
    · obtain ⟨ia,q,hq,dq⟩ := Finset.mem_filter.mp h
      exact Finset.mem_filter.mpr ⟨ia,q,Finset.mem_union_right _ hq,dq⟩
    · obtain ⟨ia,q,hq,dq⟩ := Finset.mem_filter.mp h
      exact Finset.mem_filter.mpr ⟨ia,q,Finset.mem_union_left _ hq,dq⟩
  have both := Nat.add_le_add high small
  rw [← Finset.card_union_of_disjoint separated] at both
  have upper := full_interval_marked_le F hn g width w hp bp (Q := U ∪ V)
    (fun q hq => ⟨(cut q hq).1,(cut q hq).2.1,(cut q hq).2.2.2⟩)
  simpa [T,Finset.card_sigma,Nat.card_Ioc] using (both.trans (Finset.card_le_card sub)).trans upper

end OMA.R_Erdos402_erdos_402_variants_equality_R1_H2_R1.Analytic

/- Summing the divisor upper bounds -/

namespace OMA.R_Erdos402_erdos_402_variants_equality_R1_H2_R1.Analytic

theorem slot_proximity :
    let primeWindow (n : ℕ) (G : ℝ) : Finset ℕ :=
      (Finset.Ioc n (2*n)).filter (fun p : ℕ =>
        p.Prime ∧ 2*(n:ℝ)-2*G ≤ p ∧ (p:ℝ) ≤ 2*n-G)
    ∀ {n p a : ℕ} {G : ℝ},
      p ∈ primeWindow n G →
      a ∈ Finset.Ioc (p/2) n →
      10*G ≤ n →
      n^2 < 2*a^2 ∧ n < 2*(p-a) := by
  intro primeWindow n p a G hp ha width
  obtain ⟨hw,_,lo,_⟩ := Finset.mem_filter.mp hp
  obtain ⟨np,_⟩ := Finset.mem_Ioc.mp hw
  obtain ⟨al,au⟩ := Finset.mem_Ioc.mp ha
  have pa : p < 2*a := by omega
  have pa' : (p:ℝ) < 2*a := by exact_mod_cast pa
  have au' : (a:ℝ) ≤ n := by exact_mod_cast au
  have close : n^2 < 2*a^2 := by
    have comp : (n:ℝ) < (6/5:ℝ)*a := by linarith
    have sq := (sq_lt_sq₀ (by positivity) (by positivity)).mpr comp
    exact_mod_cast (show (n:ℝ)^2 < 2*(a:ℝ)^2 by nlinarith [sq_nonneg (a:ℝ)])
  have near : n < 2*(p-a) := by
    have h : (n:ℝ) < 2*((p:ℝ)-a) := by
      have : (0:ℝ) < n := by
        have : 0<n := by omega
        exact_mod_cast this
      linarith
    rw [← Nat.cast_sub (au.trans np.le)] at h
    exact_mod_cast h
  exact ⟨close,near⟩

theorem totalExcess_le_divisorMajorant :
    let BoundedFamily (A : Finset ℕ) (n : ℕ) : Prop :=
      A.card = n ∧ 0 ∉ A ∧ A.gcd id = 1 ∧
      (∀ x ∈ A, ∀ q : ℕ, q.Prime → q ∣ x → 2*q ≤ n) ∧
      (∀ x ∈ A, ∀ y ∈ A, x ≤ x.gcd y * n)
    let slotMultipliers (A : Finset ℕ) (p a : ℕ) : Finset ℕ :=
      (A.image (· / a)).filter (fun d => a*d ∈ A ∧ (p-a)*d ∈ A)
    let slotExcess (A : Finset ℕ) (n p : ℕ) : ℕ :=
      ∑ a ∈ Finset.Ioc (p/2) n, ((slotMultipliers A p a).card-1)
    let primeWindow (n : ℕ) (G : ℝ) : Finset ℕ :=
      (Finset.Ioc n (2*n)).filter (fun p : ℕ =>
        p.Prime ∧ 2*(n:ℝ)-2*G ≤ p ∧ (p:ℝ) ≤ 2*n-G)
    let SlotRepeat (A : Finset ℕ) (n : ℕ) (G : ℝ) :=
      {z : ℕ × ℕ × ℕ × ℕ // z.1 ∈ primeWindow n G ∧ z.2.1 ∈ Finset.Ioc (z.1/2) n ∧
        z.2.2.1 ∈ slotMultipliers A z.1 z.2.1 ∧ z.2.2.2 ∈ slotMultipliers A z.1 z.2.1 ∧
        z.2.2.1 < z.2.2.2}
    let repeatHeight (z : ℕ × ℕ × ℕ × ℕ) := z.2.2.2 / z.2.2.1.gcd z.2.2.2
    let divisorPairs (n D m : ℕ) : Finset (ℕ × ℕ) :=
      ((Finset.Icc 2 D) ×ˢ (Finset.Icc 2 D)).filter
        (fun z => z.1 < z.2 ∧ z.1*z.2 ∣ m ∧ m*z.2 ≤ n*z.1)
    let totalExcess (A : Finset ℕ) (n : ℕ) (G : ℝ) : ℕ :=
      ∑ p ∈ primeWindow n G, slotExcess A n p
    let divisorMajorant (n D : ℕ) (G : ℝ) : ℕ :=
      ∑ p ∈ primeWindow n G, ∑ a ∈ Finset.Ioc (p/2) n,
        let u := (divisorPairs n D a).card
        let v := (divisorPairs n D (p-a)).card
        u + v + u*v
    ∀ {A n} {G : ℝ},
      BoundedFamily A n →
      ∀ (w : SlotRepeat A n G),
      (∀ z : SlotRepeat A n G, (repeatHeight z.val) ≤ (repeatHeight w.val)) →
      10*G ≤ n →
      totalExcess A n G ≤ divisorMajorant n (repeatHeight w.val) G := by
  intro BoundedFamily slotMultipliers slotExcess primeWindow SlotRepeat repeatHeight divisorPairs totalExcess divisorMajorant A n G F w maximal width
  apply Finset.sum_le_sum
  intro p hp
  apply Finset.sum_le_sum
  intro a ha
  obtain ⟨close,near⟩ := slot_proximity hp ha width
  have bound := slot_upper_product F w maximal hp ha close near
  let u := (divisorPairs n (repeatHeight w.val) a).card
  let v := (divisorPairs n (repeatHeight w.val) (p-a)).card
  change (slotMultipliers A p a).card ≤ (u+1)*(v+1) at bound
  change (slotMultipliers A p a).card-1 ≤ u+v+u*v
  rw [show (u+1)*(v+1) = u+v+u*v+1 by ring] at bound
  omega

theorem windowMass_pos :
    let slotMultipliers (A : Finset ℕ) (p a : ℕ) : Finset ℕ :=
      (A.image (· / a)).filter (fun d => a*d ∈ A ∧ (p-a)*d ∈ A)
    let primeWindow (n : ℕ) (G : ℝ) : Finset ℕ :=
      (Finset.Ioc n (2*n)).filter (fun p : ℕ =>
        p.Prime ∧ 2*(n:ℝ)-2*G ≤ p ∧ (p:ℝ) ≤ 2*n-G)
    let SlotRepeat (A : Finset ℕ) (n : ℕ) (G : ℝ) :=
      {z : ℕ × ℕ × ℕ × ℕ // z.1 ∈ primeWindow n G ∧ z.2.1 ∈ Finset.Ioc (z.1/2) n ∧
        z.2.2.1 ∈ slotMultipliers A z.1 z.2.1 ∧ z.2.2.2 ∈ slotMultipliers A z.1 z.2.1 ∧
        z.2.2.1 < z.2.2.2}
    let windowMass (n : ℕ) (G : ℝ) : ℕ :=
      ∑ p ∈ primeWindow n G, (2*n-p)
    ∀ {A n} {G : ℝ},
      SlotRepeat A n G →
      0 < G →
      0 < windowMass n G := by
  intro slotMultipliers primeWindow SlotRepeat windowMass A n G w hG
  have hp := (Finset.mem_filter.mp w.property.1).2.2.2
  have lt : w.val.1 < 2*n := by exact_mod_cast (show (w.val.1:ℝ) < 2*n by linarith)
  exact (Nat.sub_pos_of_lt lt).trans_le (Finset.single_le_sum (f := fun p : ℕ => 2*n-p)
    (fun p _ => Nat.zero_le _) w.property.1)

end OMA.R_Erdos402_erdos_402_variants_equality_R1_H2_R1.Analytic

namespace OMA.R_Erdos402_erdos_402_variants_equality_R1_H2_R1.Analytic

/-- Every nonzero term k_D(m) forces n ≤ (n-m)D. -/
theorem height_of_divisor_pair :
    let divisorPairs (n D m : ℕ) : Finset (ℕ × ℕ) :=
      ((Finset.Icc 2 D) ×ˢ (Finset.Icc 2 D)).filter
        (fun z => z.1 < z.2 ∧ z.1*z.2 ∣ m ∧ m*z.2 ≤ n*z.1)
    ∀ {n D m : ℕ},
      m ≤ n →
      (divisorPairs n D m).Nonempty →
      n ≤ (n-m)*D := by
  intro divisorPairs n D m le h
  obtain ⟨⟨x,y⟩,hy⟩ := h
  obtain ⟨ij,lt,_,R⟩ := Finset.mem_filter.mp hy
  change x<y at lt
  change m*y≤ n*x at R
  have prod := (Nat.mul_le_mul_left n (show x+1≤y from lt))
  have eq : n*y = m*y+(n-m)*y := by rw [← Nat.add_mul,Nat.add_sub_cancel' le]
  have limit := (Finset.mem_Icc.mp (Finset.mem_product.mp ij).2).2
  change y≤D at limit
  have bound := Nat.mul_le_mul_left (n-m) limit
  rw [Nat.mul_add,mul_one] at prod
  omega

/-- A repeat forces a minimum normalized height, with the actual deficit
2n−p. The weaker window-wide inequality is n ≤ 2GD. -/
theorem repeat_height_gap :
    let BoundedFamily (A : Finset ℕ) (n : ℕ) : Prop :=
      A.card = n ∧ 0 ∉ A ∧ A.gcd id = 1 ∧
      (∀ x ∈ A, ∀ q : ℕ, q.Prime → q ∣ x → 2*q ≤ n) ∧
      (∀ x ∈ A, ∀ y ∈ A, x ≤ x.gcd y * n)
    let slotMultipliers (A : Finset ℕ) (p a : ℕ) : Finset ℕ :=
      (A.image (· / a)).filter (fun d => a*d ∈ A ∧ (p-a)*d ∈ A)
    let primeWindow (n : ℕ) (G : ℝ) : Finset ℕ :=
      (Finset.Ioc n (2*n)).filter (fun p : ℕ =>
        p.Prime ∧ 2*(n:ℝ)-2*G ≤ p ∧ (p:ℝ) ≤ 2*n-G)
    let SlotRepeat (A : Finset ℕ) (n : ℕ) (G : ℝ) :=
      {z : ℕ × ℕ × ℕ × ℕ // z.1 ∈ primeWindow n G ∧ z.2.1 ∈ Finset.Ioc (z.1/2) n ∧
        z.2.2.1 ∈ slotMultipliers A z.1 z.2.1 ∧ z.2.2.2 ∈ slotMultipliers A z.1 z.2.1 ∧
        z.2.2.1 < z.2.2.2}
    let repeatHeight (z : ℕ × ℕ × ℕ × ℕ) := z.2.2.2 / z.2.2.1.gcd z.2.2.2
    ∀ {A n} {G : ℝ},
      BoundedFamily A n →
      ∀ (w : SlotRepeat A n G),
      (∀ z : SlotRepeat A n G, (repeatHeight z.val) ≤ (repeatHeight w.val)) →
      10*G ≤ n →
      ∀ (z : SlotRepeat A n G),
      n ≤ (2*n-z.val.1)*(repeatHeight w.val) := by
  intro BoundedFamily slotMultipliers primeWindow SlotRepeat repeatHeight A n G F w maximal width z
  let divisorPairs (n D m : ℕ) : Finset (ℕ × ℕ) :=
    ((Finset.Icc 2 D) ×ˢ (Finset.Icc 2 D)).filter
      (fun z => z.1 < z.2 ∧ z.1*z.2 ∣ m ∧ m*z.2 ≤ n*z.1)
  obtain ⟨c,v⟩ := slot_proximity z.property.1 z.property.2.1 width
  have count : (slotMultipliers A z.val.1 z.val.2.1).card ≤
      ((divisorPairs n (repeatHeight w.val) z.val.2.1).card+1)*
      ((divisorPairs n (repeatHeight w.val) (z.val.1-z.val.2.1)).card+1) :=
    slot_upper_product F w maximal z.property.1 z.property.2.1 c v
  have gt := Finset.one_lt_card.mpr ⟨z.val.2.2.1,z.property.2.2.1,z.val.2.2.2,z.property.2.2.2.1,z.property.2.2.2.2.ne⟩
  obtain ⟨al,au⟩ := Finset.mem_Ioc.mp z.property.2.1
  obtain ⟨np,_⟩ := Finset.mem_Ioc.mp (Finset.mem_filter.mp z.property.1).1
  have side (m : ℕ) (lo : z.val.1-n ≤ m) (hi : m ≤ n) (pop : (divisorPairs n (repeatHeight w.val) m).Nonempty) :
      n ≤ (2*n-z.val.1)*(repeatHeight w.val) :=
    (height_of_divisor_pair hi pop).trans (Nat.mul_le_mul_right _ (by omega))
  by_cases a : (divisorPairs n (repeatHeight w.val) z.val.2.1).Nonempty
  · exact side _ (by omega) au a
  · by_cases b : (divisorPairs n (repeatHeight w.val) (z.val.1-z.val.2.1)).Nonempty
    · exact side _ (by omega) (by omega) b
    · rw [Finset.not_nonempty_iff_eq_empty.mp a,Finset.not_nonempty_iff_eq_empty.mp b] at count
      exact False.elim (gt.not_ge (by simpa using count))

/-- For a fixed larger divisor y and its cofactor λ, all possible smaller
divisors x lie in the terminal interval y−⌊Wy/n⌋ ≤ x < y. -/
theorem divisor_pair_parameters :
    let divisorPairs (n D m : ℕ) : Finset (ℕ × ℕ) :=
      ((Finset.Icc 2 D) ×ˢ (Finset.Icc 2 D)).filter
        (fun z => z.1 < z.2 ∧ z.1*z.2 ∣ m ∧ m*z.2 ≤ n*z.1)
    ∀ {n m D W x y : ℕ},
      0 < m →
      m≤ n →
      n-m ≤ W →
      (x,y) ∈ divisorPairs n D m →
      ∃ l : ℕ, 0<l ∧ m=l*x*y ∧ l*y^2 ≤ n ∧ n*(y-x) ≤ W*y ∧ y≤D := by
  intro divisorPairs n m D W x y positive le deficit h
  obtain ⟨ij,lt,div,R⟩ := Finset.mem_filter.mp h
  change x<y at lt
  change x*y ∣ m at div
  change m*y ≤ n*x at R
  obtain ⟨l,eq⟩ := div
  have xp : 0<x := (by have := (Finset.mem_Icc.mp (Finset.mem_product.mp ij).1).1; omega)
  have eq' : m=l*x*y := by rw [eq]; ring
  have lpos : 0<l := by
    by_contra! h
    have z : l=0 := by omega
    simp_all
  have cap : l*y^2 ≤ n := Nat.le_of_mul_le_mul_right (c := x) (by
    calc
      l*y^2*x = m*y := by rw [eq']; ring
      _ ≤ _ := R) xp
  have xy : y-x+x=y := Nat.sub_add_cancel lt.le
  have diff : n-m+m=n := Nat.sub_add_cancel le
  have cost := Nat.mul_le_mul_right y deficit
  have h₁ : n*(y-x)+n*x = n*y := by rw [← Nat.mul_add,xy]
  have h₂ : (n-m)*y+m*y=n*y := by rw [← Nat.add_mul,diff]
  exact ⟨l,lpos,eq',cap,by omega,(Finset.mem_Icc.mp (Finset.mem_product.mp ij).2).2⟩

end OMA.R_Erdos402_erdos_402_variants_equality_R1_H2_R1.Analytic

namespace OMA.R_Erdos402_erdos_402_variants_equality_R1_H2_R1.Analytic

/-- Encode a divisor pair by its larger divisor, cofactor and gap.
An arbitrary predicate on these parameters can be retained when counting. -/
theorem sum_divisorPairs_le_gap_counts :
    let divisorPairs (n D m : ℕ) : Finset (ℕ × ℕ) :=
      ((Finset.Icc 2 D) ×ˢ (Finset.Icc 2 D)).filter
        (fun z => z.1 < z.2 ∧ z.1*z.2 ∣ m ∧ m*z.2 ≤ n*z.1)
    ∀ {n W D : ℕ},
      W < n →
      ∀ (M : Finset ℕ),
      M ⊆ Finset.Icc (n-W) n →
      ∀ (accept : ℕ → ℕ → ℕ → Prop) [_decideAccept : ∀ y l, DecidablePred (accept y l)],
      (∀ m x y l : ℕ, m ∈ M → (x,y) ∈ divisorPairs n D m → m=l*x*y → accept y l (y-x)) →
      (∑ m ∈ M, (divisorPairs n D m).card) ≤
            ∑ y ∈ Finset.Icc 2 D, ∑ l ∈ Finset.Ioc ((n-W)/y^2) (n/y^2),
              ((Finset.Icc 1 (W*y/n)).filter (accept y l)).card := by
  intro divisorPairs n W D short M sub accept decideAccept survive
  classical
  let S := M.sigma (divisorPairs n D)
  let C (y : ℕ) := (Finset.Ioc ((n-W)/y^2) (n/y^2)).sigma (fun l => (Finset.Icc 1 (W*y/n)).filter (accept y l))
  let T := (Finset.Icc 2 D).sigma C
  let f (z : (m : ℕ) × (ℕ × ℕ)) : (y : ℕ) × ((l : ℕ) × ℕ) :=
    ⟨z.2.2,z.1/(z.2.1*z.2.2),z.2.2-z.2.1⟩
  have data {m x y : ℕ} (hz : (⟨m,(x,y)⟩ : (m : ℕ) × (ℕ × ℕ)) ∈ S) :
      let l := m/(x*y)
      x<y ∧ m=l*x*y ∧ f ⟨m,(x,y)⟩ ∈ T := by
    obtain ⟨hm,hxy⟩ := Finset.mem_sigma.mp hz
    change m ∈ M at hm
    change (x,y) ∈ divisorPairs n D m at hxy
    obtain ⟨lower,upper⟩ := Finset.mem_Icc.mp (sub hm)
    obtain ⟨ij,lt,_,_⟩ := Finset.mem_filter.mp hxy
    obtain ⟨X,Y⟩ := Finset.mem_product.mp ij
    change x ∈ Finset.Icc 2 D at X
    change x<y at lt
    obtain ⟨l,lp,eq,cap,cost,_⟩ := divisor_pair_parameters (by omega) upper (by omega : n-m ≤ W) hxy
    have xp : 0<x := by have := (Finset.mem_Icc.mp X).1; omega
    have yp : 0<y := by omega
    have val : m/(x*y)=l := by rw [eq,mul_assoc,Nat.mul_div_cancel _ (by positivity : 0<x*y)]
    have y2 : 0<y^2 := by positivity
    have msmall : m < l*y^2 := calc
      m = l*(x*y) := by rw [eq,mul_assoc]
      _ < l*(y*y) := Nat.mul_lt_mul_of_pos_left (Nat.mul_lt_mul_of_pos_right lt yp) lp
      _ = _ := by ring
    refine ⟨lt,by simpa only [val] using eq,Finset.mem_sigma.mpr ⟨Y,?_⟩⟩
    change (⟨m/(x*y),y-x⟩ : (l : ℕ) × ℕ) ∈ (Finset.Ioc ((n-W)/y^2) (n/y^2)).sigma (fun l => (Finset.Icc 1 (W*y/n)).filter (accept y l))
    rw [val]
    refine Finset.mem_sigma.mpr ⟨Finset.mem_Ioc.mpr ⟨(Nat.div_lt_iff_lt_mul y2).mpr (lower.trans_lt msmall),
      (Nat.le_div_iff_mul_le y2).mpr cap⟩,Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨show 1 ≤ y-x by omega,?_⟩,?_⟩⟩
    · exact (Nat.le_div_iff_mul_le (by omega)).mpr (by simpa only [Nat.mul_comm (y-x) n] using cost)
    · exact survive m x y l hm hxy eq
  have card : S.card ≤ T.card := by
    apply Finset.card_le_card_of_injOn f
    · rintro ⟨m,x,y⟩ hz
      exact (data hz).2.2
    · rintro ⟨m,x,y⟩ hz ⟨b,u,v⟩ hw eq
      obtain ⟨lt,em,_⟩ := data hz
      obtain ⟨lt',eb,_⟩ := data hw
      have yv : y=v := congrArg Sigma.fst eq
      subst v
      have h := Sigma.mk.inj eq
      have H : (⟨m/(x*y),y-x⟩ : (l : ℕ) × ℕ) = ⟨b/(u*y),y-u⟩ := eq_of_heq h.2
      have gap := congrArg (fun z : (l : ℕ) × ℕ => (z.2 : ℕ)) H
      change y-x=y-u at gap
      have xu : x=u := by omega
      subst u
      have same := congrArg Sigma.fst H
      change m/(x*y)=b/(x*y) at same
      have mb : m=b := em.trans ((congrArg (fun l => l*x*y) same).trans eb.symm)
      subst b
      rfl
  simpa only [S,T,C,Finset.card_sigma] using card

/-- The first divisor sum in §5.1, bounded using only squared-divisor
floor differences. At fixed y its cofactor lies in ((n−W)/y²,n/y²]
and its divisor gap takes at most ⌊Wy/n⌋ values. -/
theorem sum_divisorPairs_le_floors :
    let divisorPairs (n D m : ℕ) : Finset (ℕ × ℕ) :=
      ((Finset.Icc 2 D) ×ˢ (Finset.Icc 2 D)).filter
        (fun z => z.1 < z.2 ∧ z.1*z.2 ∣ m ∧ m*z.2 ≤ n*z.1)
    ∀ {n W D : ℕ},
      W < n →
      (∑ m ∈ Finset.Icc (n-W) n, (divisorPairs n D m).card) ≤
            ∑ y ∈ Finset.Icc 2 D, (n/y^2 - (n-W)/y^2) * (W*y/n) := by
  intro divisorPairs n W D short
  have bound := sum_divisorPairs_le_gap_counts (D := D) short (Finset.Icc (n-W) n)
    (by rfl) (fun _ _ _ => True) (by intros; trivial)
  simpa [Nat.card_Ioc,Nat.card_Icc] using bound

end OMA.R_Erdos402_erdos_402_variants_equality_R1_H2_R1.Analytic

namespace OMA.R_Erdos402_erdos_402_variants_equality_R1_H2_R1.Analytic

/-- Reflection from the upper half of the window to the lower half. -/
theorem sum_both_sides {n p : ℕ} (hn : 10 ≤ n) (np : n<p) (pn : p≤2*n) (prime : p.Prime)
    (f : ℕ → ℕ) : (∑ a ∈ Finset.Ioc (p/2) n, (f a+f (p-a))) = ∑ a ∈ Finset.Icc (p-n) n, f a := by
  obtain ⟨k,odd⟩ := prime.odd_of_ne_two (by omega)
  let L := Finset.Icc (p-n) (p/2)
  let J := Finset.Ioc (p/2) n
  have reflect : ∑ a ∈ J, f (p-a) = ∑ b ∈ L, f b := by
    apply Finset.sum_bij (fun a _ => p-a)
    · intro a ha
      obtain ⟨lo,hi⟩ := Finset.mem_Ioc.mp ha
      exact Finset.mem_Icc.mpr ⟨by omega,by omega⟩
    · intro a ha b hb e
      have := (Finset.mem_Ioc.mp ha).2
      have := (Finset.mem_Ioc.mp hb).2
      omega
    · intro b hb
      obtain ⟨lo,hi⟩ := Finset.mem_Icc.mp hb
      exact ⟨p-b,Finset.mem_Ioc.mpr ⟨by omega,by omega⟩,by omega⟩
    · intros; rfl
  have dis : Disjoint J L := Finset.disjoint_left.mpr (by
    intro a hj hl; exact (Finset.mem_Ioc.mp hj).1.not_ge (Finset.mem_Icc.mp hl).2)
  have union : J ∪ L = Finset.Icc (p-n) n := by
    ext a
    simp only [J,L,Finset.mem_union,Finset.mem_Ioc,Finset.mem_Icc]
    omega
  rw [Finset.sum_add_distrib, ← union,Finset.sum_union dis]
  exact congrArg (_ + ·) reflect

/-- The linear part of the averaged upper bound now depends only on the
width and the integer floor differences. The second term is the prime
correlation estimated by the sieve in §5.2. -/
theorem divisorMajorant_le_floors_and_correlation :
    let primeWindow (n : ℕ) (G : ℝ) : Finset ℕ :=
      (Finset.Ioc n (2*n)).filter (fun p : ℕ =>
        p.Prime ∧ 2*(n:ℝ)-2*G ≤ p ∧ (p:ℝ) ≤ 2*n-G)
    let divisorPairs (n D m : ℕ) : Finset (ℕ × ℕ) :=
      ((Finset.Icc 2 D) ×ˢ (Finset.Icc 2 D)).filter
        (fun z => z.1 < z.2 ∧ z.1*z.2 ∣ m ∧ m*z.2 ≤ n*z.1)
    let divisorMajorant (n D : ℕ) (G : ℝ) : ℕ :=
      ∑ p ∈ primeWindow n G, ∑ a ∈ Finset.Ioc (p/2) n,
        let u := (divisorPairs n D a).card
        let v := (divisorPairs n D (p-a)).card
        u + v + u*v
    ∀ {n D : ℕ} {G : ℝ},
      10 ≤ n →
      divisorMajorant n D G ≤ ∑ p ∈ primeWindow n G,
            ((∑ y ∈ Finset.Icc 2 D, (n/y^2 - (p-n)/y^2)*((2*n-p)*y/n)) +
             ∑ a ∈ Finset.Ioc (p/2) n, (divisorPairs n D a).card*(divisorPairs n D (p-a)).card) := by
  intro primeWindow divisorPairs divisorMajorant n D G hn
  apply Finset.sum_le_sum
  intro p hp
  obtain ⟨hw,pr,_,_⟩ := Finset.mem_filter.mp hp
  obtain ⟨np,pn⟩ := Finset.mem_Ioc.mp hw
  let f (a : ℕ) := (divisorPairs n D a).card
  change (∑ a ∈ Finset.Ioc (p/2) n, ((f a+f (p-a))+f a*f (p-a))) ≤ _
  rw [Finset.sum_add_distrib,sum_both_sides hn np pn pr]
  apply Nat.add_le_add_right
  have h := sum_divisorPairs_le_floors (D := D) (by omega : 2*n-p < n)
  rwa [show n-(2*n-p) = p-n by omega] at h

end OMA.R_Erdos402_erdos_402_variants_equality_R1_H2_R1.Analytic

/- The three parameter ranges in Section 6 -/

namespace OMA.R_Erdos402_erdos_402_variants_equality_R1_H2_R1.Analytic

theorem log_gt_28_of_large {n : ℕ} (hn : 2220000000000 < n) : 28 < Real.log n := by
  apply (Real.lt_log_iff_exp_lt (by exact_mod_cast (show 0<n by omega))).mpr
  have e : Real.exp 1 ≤ (11:ℝ)/4 := Real.exp_one_lt_d9.le.trans (by norm_num)
  calc
    Real.exp 28 = Real.exp 1 ^ (28:ℕ) := by simp [← Real.exp_nat_mul]
    _ ≤ ((11:ℝ)/4)^28 := by gcongr
    _ ≤ (2220000000000:ℝ) := by norm_num
    _ < n := by exact_mod_cast hn

theorem paperWidth_bounds :
    let paperWidth (n : ℕ) : ℝ :=
      if Real.log n < 50 then n/(5*Real.log n^2)
      else if Real.log n < 2000 then n/(30*Real.log n) else 40*n/Real.log n^2
    let paperDensity (n : ℕ) : ℝ := if Real.log n < 50 then 1/3 else 1/2
    ∀ {n : ℕ},
      2220000000000 < n →
      0 < paperWidth n ∧ 1000*paperWidth n ≤ n ∧ 0 < paperDensity n := by
  intro paperWidth paperDensity n hn
  have L := log_gt_28_of_large hn
  have np : (0:ℝ)<n := by exact_mod_cast (show 0<n by omega)
  have lp : 0 < Real.log n := by linarith
  have cmp {a b : ℝ} (hb : 0 < b) (h : 1000*a ≤ b) : 1000*(a*n/b) ≤ n := by
    rw [← mul_div_assoc,div_le_iff₀ hb]
    nlinarith [mul_le_mul_of_nonneg_right h np.le]
  unfold paperWidth paperDensity
  split_ifs with h u
  · exact ⟨by positivity,by simpa using cmp (a := 1) (b := 5*Real.log n^2) (by positivity) (by nlinarith [sq_nonneg (Real.log n-28)]),by norm_num⟩
  · exact ⟨by positivity,by simpa using cmp (a := 1) (b := 30*Real.log n) (by positivity) (by linarith),by norm_num⟩
  · exact ⟨by positivity,cmp (by positivity) (by nlinarith [sq_nonneg (Real.log n-2000)]),by norm_num⟩

theorem paper_upper_lt_lower :
    let paperDensity (n : ℕ) : ℝ := if Real.log n < 50 then 1/3 else 1/2
    let paperUpperCoefficient (n : ℕ) : ℝ :=
      if Real.log n < 50 then (3.6/10)/Real.log n^2
      else if Real.log n < 2000 then (3.72/60)/Real.log n
      else (20*2.9)/Real.log n^2
    ∀ {n : ℕ},
      2220000000000 < n →
      paperUpperCoefficient n < paperDensity n / (8 * Real.log n) := by
  intro paperDensity paperUpperCoefficient n hn
  have h := log_gt_28_of_large hn
  have p : 0 < Real.log n := by linarith
  unfold paperUpperCoefficient paperDensity
  split_ifs with h₁ h₂
  all_goals rw [div_lt_div_iff₀ (by positivity) (by positivity)]
  · nlinarith [mul_pos p (show 0 < Real.log n-28 by linarith)]
  · linarith
  · nlinarith [mul_nonneg p.le (show 0 ≤ Real.log n-2000 by linarith)]

end OMA.R_Erdos402_erdos_402_variants_equality_R1_H2_R1.Analytic

/- Prime certificates and the initial interval above the cutoff -/

namespace OMA.R_Erdos402_erdos_402_variants_equality_R1_H2_R1.Analytic

/-- Lucas certificates used for the explicit windows at the lower endpoint of H2. -/
private theorem prime_by_factors (p a : ℕ) (f : List (ℕ × ℕ))
    (prod : p-1 = (f.map (fun z => z.1^z.2)).prod)
    (one : (a : ZMod p)^(p-1) = 1)
    (test : ∀ z ∈ f, z.1.Prime ∧ (a : ZMod p)^((p-1)/z.1) ≠ 1) : p.Prime := by
  apply lucas_primality p a one
  intro q hq hd
  rw [prod] at hd
  obtain ⟨x,hx,hdiv⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
  obtain ⟨z,hz,rfl⟩ := List.mem_map.mp hx
  obtain ⟨pr,ne⟩ := test z hz
  simpa only [(Nat.prime_dvd_prime_iff_eq hq pr).mp (hq.dvd_of_dvd_pow hdiv)] using ne

private theorem corridor_prime : Nat.Prime 4439999719937 := by
  apply prime_by_factors 4439999719937 5 [(2, 9),(11, 1),(41, 1),(1069, 1),(17987, 1)] (by decide)
  · change (5 : ZMod 4439999719937)^4439999719936 = 1
    reduce_mod_char
  · intro z hz
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hz
    rcases hz with rfl | rfl | rfl | rfl | rfl
    all_goals refine ⟨by norm_num, ?_⟩
    · change (5 : ZMod 4439999719937)^2219999859968 ≠ 1
      reduce_mod_char
      all_goals decide
    · change (5 : ZMod 4439999719937)^403636338176 ≠ 1
      reduce_mod_char
      all_goals decide
    · change (5 : ZMod 4439999719937)^108292676096 ≠ 1
      reduce_mod_char
      all_goals decide
    · change (5 : ZMod 4439999719937)^4153414144 ≠ 1
      reduce_mod_char
      all_goals decide
    · change (5 : ZMod 4439999719937)^246844928 ≠ 1
      reduce_mod_char
      all_goals decide

private theorem seed_prime : Nat.Prime 2219999951489 := by
  apply prime_by_factors 2219999951489 3 [(2, 7),(11, 1),(109, 1),(1873, 1),(7723, 1)] (by decide)
  · change (3 : ZMod 2219999951489)^2219999951488 = 1
    reduce_mod_char
  · intro z hz
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hz
    rcases hz with rfl | rfl | rfl | rfl | rfl
    all_goals refine ⟨by norm_num, ?_⟩
    · change (3 : ZMod 2219999951489)^1109999975744 ≠ 1
      reduce_mod_char
      all_goals decide
    · change (3 : ZMod 2219999951489)^201818177408 ≠ 1
      reduce_mod_char
      all_goals decide
    · change (3 : ZMod 2219999951489)^20366972032 ≠ 1
      reduce_mod_char
      all_goals decide
    · change (3 : ZMod 2219999951489)^1185264256 ≠ 1
      reduce_mod_char
      all_goals decide
    · change (3 : ZMod 2219999951489)^287453056 ≠ 1
      reduce_mod_char
      all_goals decide

private theorem analytic_prime : Nat.Prime 4439350009729 := by
  apply prime_by_factors 4439350009729 11 [(2, 7),(3, 2),(19, 2),(191, 1),(55889, 1)] (by decide)
  · change (11 : ZMod 4439350009729)^4439350009728 = 1
    reduce_mod_char
  · intro z hz
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hz
    rcases hz with rfl | rfl | rfl | rfl | rfl
    all_goals refine ⟨by norm_num, ?_⟩
    · change (11 : ZMod 4439350009729)^2219675004864 ≠ 1
      reduce_mod_char
      all_goals decide
    · change (11 : ZMod 4439350009729)^1479783336576 ≠ 1
      reduce_mod_char
      all_goals decide
    · change (11 : ZMod 4439350009729)^233650000512 ≠ 1
      reduce_mod_char
      all_goals decide
    · change (11 : ZMod 4439350009729)^23242670208 ≠ 1
      reduce_mod_char
      all_goals decide
    · change (11 : ZMod 4439350009729)^79431552 ≠ 1
      reduce_mod_char
      all_goals decide

end OMA.R_Erdos402_erdos_402_variants_equality_R1_H2_R1.Analytic

namespace OMA.R_Erdos402_erdos_402_variants_equality_R1_H2_R1.Analytic

/-- Near n the divisor cluster has no distinct pair. This is the sharp
square-root obstruction used in the finite prime corridors. -/
theorem divisorPairs_empty_of_gap :
    let divisorPairs (n D m : ℕ) : Finset (ℕ × ℕ) :=
      ((Finset.Icc 2 D) ×ˢ (Finset.Icc 2 D)).filter
        (fun z => z.1 < z.2 ∧ z.1*z.2 ∣ m ∧ m*z.2 ≤ n*z.1)
    ∀ {n D m : ℕ},
      0 < m →
      m ≤ n →
      (n-m)^2 < n →
      divisorPairs n D m = ∅ := by
  intro divisorPairs n D m pos le small
  apply Finset.eq_empty_iff_forall_notMem.mpr
  rintro ⟨x,y⟩ h
  obtain ⟨interval,lt,div,ratio⟩ := Finset.mem_filter.mp h
  change x < y at lt
  change x*y ∣ m at div
  change m*y ≤ n*x at ratio
  have xp : 0 < x := (by have := (Finset.mem_Icc.mp (Finset.mem_product.mp interval).1).1; omega)
  let k := n-m
  have eq : n=m+k := by dsimp [k]; omega
  have prod := Nat.le_of_dvd pos div
  have mx : m ≤ k*x := by
    have next := (Nat.mul_le_mul_left m (show x+1 ≤ y from lt)).trans ratio
    rw [eq,Nat.add_mul,Nat.mul_add,mul_one] at next
    omega
  have xn : x+1 ≤ k := Nat.le_of_mul_le_mul_left (a := x+1) (b := k)
    (by simpa only [Nat.mul_comm k x] using ((Nat.mul_le_mul_left x lt).trans prod).trans mx) xp
  have bad : n ≤ k*k := calc
    n = m+k := eq
    _ ≤ k*x+k := by omega
    _ = k*(x+1) := by ring
    _ ≤ _ := Nat.mul_le_mul_left _ xn
  exact small.not_ge (by simpa [k,pow_two] using bad)

/-- Unconditional criterion for H2 at a specific cardinality: a pair
of certified primes in an overlapping square-root corridor suffices. -/
theorem contradiction_of_prime_corridor :
    let BoundedFamily (A : Finset ℕ) (n : ℕ) : Prop :=
      A.card = n ∧ 0 ∉ A ∧ A.gcd id = 1 ∧
      (∀ x ∈ A, ∀ q : ℕ, q.Prime → q ∣ x → 2*q ≤ n) ∧
      (∀ x ∈ A, ∀ y ∈ A, x ≤ x.gcd y * n)
    ∀ {A n p q},
      BoundedFamily A n →
      10 ≤ n →
      Nat.Prime p →
      n < p →
      p < 2*n →
      10*(2*n-p) ≤ n →
      (2*n-p)^2 < n →
      Nat.Prime q →
      p-n < q →
      q ≤ n →
      False := by
  intro BoundedFamily A n p q F hn pr np pn thin short qr seed qn
  let slotMultipliers (A : Finset ℕ) (p a : ℕ) : Finset ℕ :=
    (A.image (· / a)).filter (fun d => a*d ∈ A ∧ (p-a)*d ∈ A)
  let primeWindow (n : ℕ) (G : ℝ) : Finset ℕ :=
    (Finset.Ioc n (2*n)).filter (fun p : ℕ =>
      p.Prime ∧ 2*(n:ℝ)-2*G ≤ p ∧ (p:ℝ) ≤ 2*n-G)
  let repeatHeight (z : ℕ × ℕ × ℕ × ℕ) := z.2.2.2 / z.2.2.1.gcd z.2.2.2
  let divisorPairs (n D m : ℕ) : Finset (ℕ × ℕ) :=
    ((Finset.Icc 2 D) ×ˢ (Finset.Icc 2 D)).filter
      (fun z => z.1 < z.2 ∧ z.1*z.2 ∣ m ∧ m*z.2 ≤ n*z.1)
  let G : ℝ := (2*n-p : ℕ)
  have formula : G = 2*(n:ℝ)-p := by simp [G,Nat.cast_sub pn.le]
  have g : 0<G := by dsimp [G]; exact_mod_cast Nat.sub_pos_of_lt pn
  have width : 10*G ≤ n := by dsimp [G]; exact_mod_cast thin
  have lo : (n:ℝ)-G < q := by
    have lt : (p:ℝ)-n < q := by rw [← Nat.cast_sub np.le]; exact_mod_cast seed
    linarith
  have hp : p ∈ primeWindow n G := Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨np,pn.le⟩,pr,by linarith,by linarith⟩
  obtain ⟨w,_,hm⟩ := exists_maximal_repeat F hn (by linarith) ⟨p,hp⟩ ⟨q,qr,lo,qn⟩
  obtain ⟨z,hpEq⟩ := repeat_at_prime F hn (by linarith) hp qr lo qn
  have hj := z.property.2.1
  have hd := z.property.2.2.1
  have he := z.property.2.2.2.1
  rw [hpEq] at hj hd he
  obtain ⟨half,up⟩ := Finset.mem_Ioc.mp hj
  have vanish (m : ℕ) (lm : p-n ≤ m) (um : m ≤ n) : divisorPairs n (repeatHeight w.val) m = ∅ := by
    apply divisorPairs_empty_of_gap (by omega) um
    exact lt_of_le_of_lt (Nat.pow_le_pow_left (by omega : n-m ≤ 2*n-p) 2) short
  obtain ⟨c,v⟩ := slot_proximity hp hj width
  have count : (slotMultipliers A p z.val.2.1).card ≤
      ((divisorPairs n (repeatHeight w.val) z.val.2.1).card+1)*
      ((divisorPairs n (repeatHeight w.val) (p-z.val.2.1)).card+1) :=
    slot_upper_product F w hm hp hj c v
  rw [vanish z.val.2.1 (by omega) up,vanish (p-z.val.2.1) (by omega) (by omega)] at count
  exact (Finset.one_lt_card.mpr ⟨z.val.2.2.1,hd,z.val.2.2.2,he,z.property.2.2.2.2.ne⟩).not_ge (by simpa using count)

/-- First 600,000 consecutive cardinalities of H2, with two Lucas-certified
primes. All hypotheses here are precisely those of H2 restricted to this block. -/
theorem H2_initial_corridor {n : ℕ} (hn : 2220000000000 < n) (upper : n ≤ 2220000600000)
    (A : Finset ℕ) (size : A.card=n) (zero : 0 ∉ A) (primitive : A.gcd id=1)
    (smooth : ∀ a ∈ A, ∀ p : ℕ, p.Prime → p ∣ a → 2*p ≤ n) :
    ∃ a ∈ A, ∃ b ∈ A, a.gcd b*n < a := by
  by_contra! no
  apply contradiction_of_prime_corridor (A := A) (n := n) ⟨size,zero,primitive,smooth,no⟩
    (by omega) corridor_prime (by omega) (by omega) (by omega) _ seed_prime (by omega) (by omega)
  calc
    (2*n-4439999719937)^2 ≤ 1480063^2 := Nat.pow_le_pow_left (by omega) _
    _ < n := by omega

end OMA.R_Erdos402_erdos_402_variants_equality_R1_H2_R1.Analytic

namespace OMA.R_Erdos402_erdos_402_variants_equality_R1_H2_R1.Analytic

/-- The actual §6.2 width, for the first 150,000,000 cardinalities of H2.
Two explicit prime certificates here replace both short-interval hypotheses. -/
theorem maximal_repeat_in_initial_window :
    let BoundedFamily (A : Finset ℕ) (n : ℕ) : Prop :=
      A.card = n ∧ 0 ∉ A ∧ A.gcd id = 1 ∧
      (∀ x ∈ A, ∀ q : ℕ, q.Prime → q ∣ x → 2*q ≤ n) ∧
      (∀ x ∈ A, ∀ y ∈ A, x ≤ x.gcd y * n)
    let slotMultipliers (A : Finset ℕ) (p a : ℕ) : Finset ℕ :=
      (A.image (· / a)).filter (fun d => a*d ∈ A ∧ (p-a)*d ∈ A)
    let primeWindow (n : ℕ) (G : ℝ) : Finset ℕ :=
      (Finset.Ioc n (2*n)).filter (fun p : ℕ =>
        p.Prime ∧ 2*(n:ℝ)-2*G ≤ p ∧ (p:ℝ) ≤ 2*n-G)
    let SlotRepeat (A : Finset ℕ) (n : ℕ) (G : ℝ) :=
      {z : ℕ × ℕ × ℕ × ℕ // z.1 ∈ primeWindow n G ∧ z.2.1 ∈ Finset.Ioc (z.1/2) n ∧
        z.2.2.1 ∈ slotMultipliers A z.1 z.2.1 ∧ z.2.2.2 ∈ slotMultipliers A z.1 z.2.1 ∧
        z.2.2.1 < z.2.2.2}
    let repeatHeight (z : ℕ × ℕ × ℕ × ℕ) := z.2.2.2 / z.2.2.1.gcd z.2.2.2
    let paperWidth (n : ℕ) : ℝ :=
      if Real.log n < 50 then n/(5*Real.log n^2)
      else if Real.log n < 2000 then n/(30*Real.log n) else 40*n/Real.log n^2
    ∀ {A n},
      BoundedFamily A n →
      2220000000000 < n →
      n ≤ 2220150000000 →
      ∃ w : SlotRepeat A n (paperWidth n), (2 ≤ (repeatHeight w.val) ∧ (repeatHeight w.val) ≤ n) ∧
            ∀ z : SlotRepeat A n (paperWidth n), (repeatHeight z.val) ≤ (repeatHeight w.val) := by
  intro BoundedFamily slotMultipliers primeWindow SlotRepeat repeatHeight paperWidth A n F hn upper
  have low : (2220000000000:ℝ) < n := by exact_mod_cast hn
  have high : (n:ℝ) ≤ 2220150000000 := by exact_mod_cast upper
  have L := log_gt_28_of_large hn
  have e : (8:ℝ)/3 ≤ Real.exp 1 := le_trans (by norm_num) Real.exp_one_gt_d9.le
  have U : Real.log n < 29 := by
    apply (Real.log_lt_iff_lt_exp (by linarith)).mpr
    calc
      (n:ℝ) ≤ 2220150000000 := high
      _ < ((8:ℝ)/3)^29 := by norm_num
      _ ≤ Real.exp 1 ^ (29:ℕ) := by gcongr
      _ = Real.exp 29 := by simp [← Real.exp_nat_mul]
  have width : paperWidth n = n/(5*Real.log n^2) := if_pos (by linarith)
  have pos : 0 < 5*Real.log n^2 := by
    have lp : 0 < Real.log n := by linarith
    positivity
  have sqL := (sq_lt_sq₀ (by norm_num : (0:ℝ)≤28) (by linarith)).mpr L
  have sqU := (sq_lt_sq₀ (by linarith : 0≤Real.log n) (by norm_num)).mpr U
  have lowG : 520000000 ≤ paperWidth n := by rw [width,le_div_iff₀ pos]; linarith
  have highG : paperWidth n ≤ 570000000 := by rw [width,div_le_iff₀ pos]; linarith
  apply exists_maximal_repeat F (by omega) (by linarith)
  · refine ⟨4439350009729,Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨by omega,by omega⟩,analytic_prime,?_,?_⟩⟩ <;>
      push_cast <;> linarith
  · exact ⟨2219999951489,seed_prime,by push_cast; linarith,by omega⟩

end OMA.R_Erdos402_erdos_402_variants_equality_R1_H2_R1.Analytic

/- The quantitative lower bound up to the fourth-power threshold -/

namespace OMA.R_Erdos402_erdos_402_variants_equality_R1_H2_R1.Analytic

/-- Uniform margins for both the exceptional-prime term and the three widths. -/
theorem sqrt_log_margins {n : ℕ} (hn : 2220000000000 < n) :
    128*Real.log n ≤ Real.sqrt n ∧ 5*Real.log n^2 ≤ Real.sqrt n := by
  let x := Real.log n/2
  have hx : 14 ≤ x := by have := log_gt_28_of_large hn; dsimp [x]; linarith
  have h0 : 0 ≤ x := by linarith
  have xp : (0:ℝ) < n := by exact_mod_cast (show 0<n by omega)
  have ex : Real.exp x = Real.sqrt n := by
    rw [← Real.sqrt_sq (Real.exp_pos x).le, sq, ← Real.exp_add, show x+x=Real.log n by dsimp [x]; ring,
      Real.exp_log xp]
  have A := Real.pow_div_factorial_le_exp x h0 5
  have B := Real.pow_div_factorial_le_exp x h0 6
  rw [ex] at A B
  norm_num [Nat.factorial] at A B
  have q : (14:ℝ)^4 ≤ x^4 := by gcongr
  have l : Real.log n = 2*x := by dsimp [x]; ring
  rw [l]
  constructor
  · nlinarith only [A,mul_le_mul_of_nonneg_right q h0,h0]
  · nlinarith only [B,mul_le_mul_of_nonneg_right q (sq_nonneg x),sq_nonneg x]

theorem sqrt_le_paperWidth :
    let paperWidth (n : ℕ) : ℝ :=
      if Real.log n < 50 then n/(5*Real.log n^2)
      else if Real.log n < 2000 then n/(30*Real.log n) else 40*n/Real.log n^2
    ∀ {n : ℕ},
      2220000000000 < n →
      Real.sqrt n ≤ paperWidth n := by
  intro paperWidth n hn
  have xp : (0:ℝ) < n := by exact_mod_cast (show 0<n by omega)
  have lp : 0 < Real.log n := by linarith [log_gt_28_of_large hn]
  obtain ⟨linear,quad⟩ := sqrt_log_margins hn
  have sq := Real.sq_sqrt xp.le
  have S := Real.sqrt_nonneg (n:ℝ)
  unfold paperWidth
  split_ifs
  all_goals apply (le_div_iff₀ (by positivity)).mpr
  · nlinarith only [mul_le_mul_of_nonneg_left quad S,sq]
  · nlinarith only [mul_le_mul_of_nonneg_left linear S,sq,mul_nonneg S lp.le]
  · nlinarith only [mul_le_mul_of_nonneg_left quad S,sq,mul_nonneg S (sq_nonneg (Real.log n)),xp]

private theorem harmonic_floor_margin {s : ℝ} (hs : 1 ≤ s) :
    Real.log s+1/4 ≤ ∑ r ∈ Finset.Icc 1 ⌊s⌋₊, 1/(r:ℝ) := by
  have lo : 1 ≤ ⌊s⌋₊ := (Nat.le_floor_iff (by linarith)).mpr (by simpa)
  have h := Real.strictMono_eulerMascheroniSeq.monotone lo
  unfold Real.eulerMascheroniSeq at h
  norm_num [harmonic_eq_sum_Icc] at h
  have upper := Real.log_le_log (by linarith : 0<s) (Nat.lt_floor_add_one s).le
  simp only [one_div] at *
  linarith [Real.log_two_lt_d9]

/-- A cutoff from the fourth root of D. A smaller root can also be used
when the cofactor range n/G is exhausted. -/
private theorem cofactor_cut {n p D : ℕ} {G s : ℝ}
    (big : 2220000000000 < n) (lo : 2*(n:ℝ)-2*G ≤ p) (width : 1000*G ≤ n)
    (hD : D ≤ n) (hs : 1.1 ≤ s) (four : s^4 ≤ D) :
    let B := ⌊((p:ℝ)-n)/s⌋₊
    0 < B ∧ n ≤ B^2 ∧ (n+G)^3 ≤ (B:ℝ)^3*D ∧ Real.sqrt n ≤ B := by
  let B := ⌊((p:ℝ)-n)/s⌋₊
  change 0<B ∧ n≤B^2 ∧ _ ∧ Real.sqrt n ≤ B
  have N : (2220000000000:ℝ)<n := by exact_mod_cast big
  have sp : 0 < s := by linarith
  have dn : (D:ℝ) ≤ n := by exact_mod_cast hD
  have small : 1000*s ≤ n := by
    by_cases h : s < 10
    · linarith
    · have hq : (10:ℝ)^3 ≤ s^3 := by gcongr; linarith
      nlinarith only [mul_le_mul_of_nonneg_right hq sp.le,four,dn]
  have approx : (99/100:ℝ)*n ≤ B*s := by
    have rounded := (div_lt_iff₀ sp).mp (Nat.lt_floor_add_one (((p:ℝ)-n)/s))
    change (p:ℝ)-n < ((B:ℝ)+1)*s at rounded
    linarith
  have n0 : (0:ℝ) ≤ n := by positivity
  have spos := Real.sqrt_pos.mpr (show (0:ℝ)<n by linarith)
  have s2 : s^2 ≤ Real.sqrt n := (Real.le_sqrt (by positivity) n0).mpr (by nlinarith only [four,dn])
  have ssmall : s ≤ (99/100:ℝ)*Real.sqrt n := by
    nlinarith only [s2,mul_le_mul_of_nonneg_right hs sp.le,hs]
  have cap : Real.sqrt n ≤ B := by
    have le := mul_le_mul_of_nonneg_left ssmall (Nat.cast_nonneg B : (0:ℝ)≤B)
    apply le_of_mul_le_mul_right (a := (99/100:ℝ)*Real.sqrt n) _ (by positivity)
    nlinarith only [le,approx,Real.sq_sqrt n0]
  have c : ((99/100:ℝ)*n)^3 ≤ ((B:ℝ)*s)^3 := by gcongr
  have H : (((99/100:ℝ)*n)^3)*1.1 ≤ ((B:ℝ)*s)^3*s := mul_le_mul c hs (by norm_num) (by positivity)
  have upper : ((n:ℝ)+G)^3 ≤ ((1001/1000:ℝ)*n)^3 := by
    apply Odd.strictMono_pow (by decide : Odd 3) |>.monotone
    linarith
  refine ⟨by exact_mod_cast spos.trans_le cap,by exact_mod_cast (Real.sqrt_le_iff.mp cap).2,?_,cap⟩
  calc
    _ ≤ _ := upper
    _ ≤ (((99/100:ℝ)*n)^3)*1.1 := by nlinarith only [pow_nonneg n0 3]
    _ ≤ _ := H
    _ = (B:ℝ)^3*s^4 := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left four (by positivity)

/-- The cofactor contribution, after paying for both exceptional primes.
The only prime-distribution input is the density in the paper's windows. -/
theorem log_cofactor_lower_of_counts :
    let BoundedFamily (A : Finset ℕ) (n : ℕ) : Prop :=
      A.card = n ∧ 0 ∉ A ∧ A.gcd id = 1 ∧
      (∀ x ∈ A, ∀ q : ℕ, q.Prime → q ∣ x → 2*q ≤ n) ∧
      (∀ x ∈ A, ∀ y ∈ A, x ≤ x.gcd y * n)
    let slotMultipliers (A : Finset ℕ) (p a : ℕ) : Finset ℕ :=
      (A.image (· / a)).filter (fun d => a*d ∈ A ∧ (p-a)*d ∈ A)
    let slotExcess (A : Finset ℕ) (n p : ℕ) : ℕ :=
      ∑ a ∈ Finset.Ioc (p/2) n, ((slotMultipliers A p a).card-1)
    let primeWindow (n : ℕ) (G : ℝ) : Finset ℕ :=
      (Finset.Ioc n (2*n)).filter (fun p : ℕ =>
        p.Prime ∧ 2*(n:ℝ)-2*G ≤ p ∧ (p:ℝ) ≤ 2*n-G)
    let SlotRepeat (A : Finset ℕ) (n : ℕ) (G : ℝ) :=
      {z : ℕ × ℕ × ℕ × ℕ // z.1 ∈ primeWindow n G ∧ z.2.1 ∈ Finset.Ioc (z.1/2) n ∧
        z.2.2.1 ∈ slotMultipliers A z.1 z.2.1 ∧ z.2.2.2 ∈ slotMultipliers A z.1 z.2.1 ∧
        z.2.2.1 < z.2.2.2}
    let repeatHeight (z : ℕ × ℕ × ℕ × ℕ) := z.2.2.2 / z.2.2.1.gcd z.2.2.2
    let primesBetween (x y : ℝ) := Nat.primesLE ⌊y⌋₊ \ Nat.primesLE ⌊x⌋₊
    let SlotPrimeCounts (n p : ℕ) (θ K : ℝ) : Prop :=
      ∀ r : ℕ, 0 < r → (r:ℝ) ≤ K →
        θ*(2*(n:ℝ)-p)/((r:ℝ)*Real.log n) ≤ (primesBetween (((p:ℝ)-n)/r) ((n:ℝ)/r)).card
    ∀ {A n} {G θ s K : ℝ},
      BoundedFamily A n →
      2220000000000 < n →
      0<G →
      1000*G ≤ n →
      Real.sqrt n ≤ G →
      1/4 ≤ θ →
      ∀ (w : SlotRepeat A n G) {p : ℕ},
      p ∈ primeWindow n G →
      1.1 ≤ s →
      s^4 ≤ (repeatHeight w.val) →
      s ≤ K →
      SlotPrimeCounts n p θ K →
      θ * (2*(n:ℝ)-p) / Real.log n * Real.log s ≤ 2*(slotExcess A n p:ℝ) := by
  intro BoundedFamily slotMultipliers slotExcess primeWindow SlotRepeat repeatHeight primesBetween SlotPrimeCounts A n G θ s K F big hG width wide theta w p hp hs four range counts
  obtain ⟨hw,_,pl,pu⟩ := Finset.mem_filter.mp hp
  obtain ⟨np,pn⟩ := Finset.mem_Ioc.mp hw
  have sp : 0<s := by linarith
  have L : 0 < Real.log n := by linarith [log_gt_28_of_large big]
  have W : Real.sqrt n ≤ 2*(n:ℝ)-p := by linarith
  have Wp : 0 ≤ 2*(n:ℝ)-p := by linarith [Real.sqrt_nonneg (n:ℝ)]
  let B := ⌊((p:ℝ)-n)/s⌋₊
  obtain ⟨bp,sq,cut,large⟩ := cofactor_cut big pl width (repeat_height_bounds F w).2 hs four
  change 0<B at bp
  change Real.sqrt n ≤ B at large
  let R := Finset.Icc 1 ⌊s⌋₊
  have rdata (r : ℕ) (hr : r ∈ R) : 0<r ∧ (r:ℝ)≤ s := by
    obtain ⟨r1,le⟩ := Finset.mem_Icc.mp hr
    exact ⟨r1,(Nat.cast_le.mpr le).trans (Nat.floor_le sp.le)⟩
  have above (r) (hr : r ∈ R) : (B:ℝ) ≤ ((p:ℝ)-n)/r := by
    have rp : (0:ℝ)<r := by exact_mod_cast (rdata r hr).1
    apply (le_div_iff₀ rp).mpr
    have fl : (B:ℝ) ≤ ((p:ℝ)-n)/s := Nat.floor_le (div_nonneg (sub_nonneg.mpr (by exact_mod_cast np.le)) sp.le)
    exact (mul_le_mul_of_nonneg_left (rdata r hr).2 (Nat.cast_nonneg B)).trans ((le_div_iff₀ sp).mp fl)
  have count := harmonic_lower_of_counts F (by omega) hG (by linarith) w hp bp sq cut R
    (fun r hr => ⟨(rdata r hr).1,(rdata r hr).2.trans range⟩) above counts
  let M := (n-p/2)/B
  have leNat : M*B ≤ 2*n-p :=
    (Nat.div_mul_le_self (n-p/2) B).trans (by omega)
  have leW : (M:ℝ)*B ≤ 2*(n:ℝ)-p := by
    have h : ((M*B:ℕ):ℝ) ≤ ((2*n-p:ℕ):ℝ) := by exact_mod_cast leNat
    simpa only [Nat.cast_mul,Nat.cast_sub pn,Nat.cast_ofNat] using h
  have err₁ : ((M:ℝ)+1)*Real.sqrt n ≤ 2*(2*(n:ℝ)-p) := by
    nlinarith only [mul_le_mul_of_nonneg_left large (Nat.cast_nonneg M),leW,W]
  have err : 4*((M:ℝ)+1) ≤ (θ*(2*(n:ℝ)-p)/Real.log n)/4 := by
    rw [le_div_iff₀ (by norm_num : (0:ℝ)<4), le_div_iff₀ L]
    nlinarith only [mul_le_mul_of_nonneg_left (sqrt_log_margins big).1 (by positivity : 0≤(M:ℝ)+1),
      err₁,mul_le_mul_of_nonneg_right theta Wp]
  have factor : 0 ≤ θ*(2*(n:ℝ)-p)/Real.log n := div_nonneg (mul_nonneg (by linarith) Wp) L.le
  have sum := mul_le_mul_of_nonneg_left (harmonic_floor_margin (show 1≤ s by linarith)) factor
  change _ ≤ 2*(slotExcess A n p:ℝ)+4*((M+1:ℕ):ℝ) at count
  push_cast at count
  nlinarith only [sum.trans count,err]

/-- The original cofactor contribution at radius n/G. -/
theorem log_cofactor_lower :
    let BoundedFamily (A : Finset ℕ) (n : ℕ) : Prop :=
      A.card = n ∧ 0 ∉ A ∧ A.gcd id = 1 ∧
      (∀ x ∈ A, ∀ q : ℕ, q.Prime → q ∣ x → 2*q ≤ n) ∧
      (∀ x ∈ A, ∀ y ∈ A, x ≤ x.gcd y * n)
    let slotMultipliers (A : Finset ℕ) (p a : ℕ) : Finset ℕ :=
      (A.image (· / a)).filter (fun d => a*d ∈ A ∧ (p-a)*d ∈ A)
    let slotExcess (A : Finset ℕ) (n p : ℕ) : ℕ :=
      ∑ a ∈ Finset.Ioc (p/2) n, ((slotMultipliers A p a).card-1)
    let primeWindow (n : ℕ) (G : ℝ) : Finset ℕ :=
      (Finset.Ioc n (2*n)).filter (fun p : ℕ =>
        p.Prime ∧ 2*(n:ℝ)-2*G ≤ p ∧ (p:ℝ) ≤ 2*n-G)
    let SlotRepeat (A : Finset ℕ) (n : ℕ) (G : ℝ) :=
      {z : ℕ × ℕ × ℕ × ℕ // z.1 ∈ primeWindow n G ∧ z.2.1 ∈ Finset.Ioc (z.1/2) n ∧
        z.2.2.1 ∈ slotMultipliers A z.1 z.2.1 ∧ z.2.2.2 ∈ slotMultipliers A z.1 z.2.1 ∧
        z.2.2.1 < z.2.2.2}
    let repeatHeight (z : ℕ × ℕ × ℕ × ℕ) := z.2.2.2 / z.2.2.1.gcd z.2.2.2
    let primesBetween (x y : ℝ) := Nat.primesLE ⌊y⌋₊ \ Nat.primesLE ⌊x⌋₊
    let PrimeDensity (n : ℕ) (G θ : ℝ) : Prop :=
      (θ*G / Real.log n ≤ (primesBetween (2*n-2*G) (2*n-G)).card) ∧
      (∀ y r : ℝ, G ≤ y → y ≤ n → 1 ≤ r → r ≤ n/G →
        θ*y / (r*Real.log n) ≤ (primesBetween ((n-y)/r) (n/r)).card)
    ∀ {A n} {G θ s : ℝ},
      BoundedFamily A n →
      2220000000000 < n →
      0<G →
      1000*G ≤ n →
      Real.sqrt n ≤ G →
      1/4 ≤ θ →
      PrimeDensity n G θ →
      ∀ (w : SlotRepeat A n G) {p : ℕ},
      p ∈ primeWindow n G →
      1.1 ≤ s →
      s^4 ≤ (repeatHeight w.val) →
      s ≤ n/G →
      θ * (2*(n:ℝ)-p) / Real.log n * Real.log s ≤ 2*(slotExcess A n p:ℝ) := by
  intro BoundedFamily slotMultipliers slotExcess primeWindow SlotRepeat repeatHeight primesBetween PrimeDensity A n G θ s F big hG width wide theta density w p hp hs four range
  exact log_cofactor_lower_of_counts F big hG width wide theta w hp hs four range (density_slot_counts density hp)

/-- Aggregate the slot bounds using prime counts up to the fourth root of D. -/
theorem lower_of_cofactor_counts :
    let BoundedFamily (A : Finset ℕ) (n : ℕ) : Prop :=
      A.card = n ∧ 0 ∉ A ∧ A.gcd id = 1 ∧
      (∀ x ∈ A, ∀ q : ℕ, q.Prime → q ∣ x → 2*q ≤ n) ∧
      (∀ x ∈ A, ∀ y ∈ A, x ≤ x.gcd y * n)
    let slotMultipliers (A : Finset ℕ) (p a : ℕ) : Finset ℕ :=
      (A.image (· / a)).filter (fun d => a*d ∈ A ∧ (p-a)*d ∈ A)
    let slotExcess (A : Finset ℕ) (n p : ℕ) : ℕ :=
      ∑ a ∈ Finset.Ioc (p/2) n, ((slotMultipliers A p a).card-1)
    let primeWindow (n : ℕ) (G : ℝ) : Finset ℕ :=
      (Finset.Ioc n (2*n)).filter (fun p : ℕ =>
        p.Prime ∧ 2*(n:ℝ)-2*G ≤ p ∧ (p:ℝ) ≤ 2*n-G)
    let SlotRepeat (A : Finset ℕ) (n : ℕ) (G : ℝ) :=
      {z : ℕ × ℕ × ℕ × ℕ // z.1 ∈ primeWindow n G ∧ z.2.1 ∈ Finset.Ioc (z.1/2) n ∧
        z.2.2.1 ∈ slotMultipliers A z.1 z.2.1 ∧ z.2.2.2 ∈ slotMultipliers A z.1 z.2.1 ∧
        z.2.2.1 < z.2.2.2}
    let repeatHeight (z : ℕ × ℕ × ℕ × ℕ) := z.2.2.2 / z.2.2.1.gcd z.2.2.2
    let primesBetween (x y : ℝ) := Nat.primesLE ⌊y⌋₊ \ Nat.primesLE ⌊x⌋₊
    let SlotPrimeCounts (n p : ℕ) (θ K : ℝ) : Prop :=
      ∀ r : ℕ, 0 < r → (r:ℝ) ≤ K →
        θ*(2*(n:ℝ)-p)/((r:ℝ)*Real.log n) ≤ (primesBetween (((p:ℝ)-n)/r) ((n:ℝ)/r)).card
    let windowMass (n : ℕ) (G : ℝ) : ℕ :=
      ∑ p ∈ primeWindow n G, (2*n-p)
    let totalExcess (A : Finset ℕ) (n : ℕ) (G : ℝ) : ℕ :=
      ∑ p ∈ primeWindow n G, slotExcess A n p
    ∀ {A n} {G θ K : ℝ},
      BoundedFamily A n →
      2220000000000 < n →
      0<G →
      1000*G ≤ n →
      Real.sqrt n ≤ G →
      1/4 ≤ θ →
      0 ≤ K →
      ∀ (w : SlotRepeat A n G),
      ((repeatHeight w.val):ℝ) ≤ K^4 →
      (∀ p ∈ primeWindow n G, SlotPrimeCounts n p θ K) →
      θ/(8*Real.log n) * ((windowMass n G:ℝ)*Real.log (repeatHeight w.val)) ≤ totalExcess A n G := by
  intro BoundedFamily slotMultipliers slotExcess primeWindow SlotRepeat repeatHeight primesBetween SlotPrimeCounts windowMass totalExcess A n G θ K F big hG width wide theta K0 w size counts
  let s := ((repeatHeight w.val):ℝ)^((4:ℝ)⁻¹)
  have sp : 0<s := Real.rpow_pos_of_pos (by exact_mod_cast (show 0<(repeatHeight w.val) from (by decide : 0 < 2).trans_le (repeat_height_bounds F w).1)) _
  have four : s^4 = (repeatHeight w.val) := Real.rpow_inv_natCast_pow (Nat.cast_nonneg _) (by decide : 4 ≠ 0)
  have sd : 1.1 ≤ s := by
    by_contra! h
    have c : s^4 < (1.1:ℝ)^4 := by gcongr
    have two : (2:ℝ)≤(repeatHeight w.val) := by exact_mod_cast (repeat_height_bounds F w).1
    linarith
  have range : s ≤ K := by
    by_contra! h
    have c : K^4 < s^4 := by gcongr
    linarith
  have logD : Real.log (repeatHeight w.val) = 4*Real.log s := by rw [← four,Real.log_pow]; norm_num
  have term (p : ℕ) (hp : p ∈ primeWindow n G) :
      θ/(8*Real.log n)*Real.log (repeatHeight w.val)*((2*n-p:ℕ):ℝ) ≤ slotExcess A n p := by
    have count := log_cofactor_lower_of_counts F big hG width wide theta w hp sd four.le range (counts p hp)
    rw [Nat.cast_sub (Finset.mem_Ioc.mp (Finset.mem_filter.mp hp).1).2,logD]
    push_cast
    linarith only [show θ/(8*Real.log n)*(4*Real.log s)*(2*n-p) =
      (θ*(2*n-p)/Real.log n*Real.log s)/2 by ring,count]
  have summed := Finset.sum_le_sum term
  rw [← Finset.mul_sum] at summed
  simpa only [windowMass,totalExcess,Nat.cast_sum,mul_assoc,mul_left_comm,mul_comm] using summed

/-- The original fourth-root result at the radius provided by Lemma 6.1. -/
theorem lower_of_fourth_root :
    let BoundedFamily (A : Finset ℕ) (n : ℕ) : Prop :=
      A.card = n ∧ 0 ∉ A ∧ A.gcd id = 1 ∧
      (∀ x ∈ A, ∀ q : ℕ, q.Prime → q ∣ x → 2*q ≤ n) ∧
      (∀ x ∈ A, ∀ y ∈ A, x ≤ x.gcd y * n)
    let slotMultipliers (A : Finset ℕ) (p a : ℕ) : Finset ℕ :=
      (A.image (· / a)).filter (fun d => a*d ∈ A ∧ (p-a)*d ∈ A)
    let slotExcess (A : Finset ℕ) (n p : ℕ) : ℕ :=
      ∑ a ∈ Finset.Ioc (p/2) n, ((slotMultipliers A p a).card-1)
    let primeWindow (n : ℕ) (G : ℝ) : Finset ℕ :=
      (Finset.Ioc n (2*n)).filter (fun p : ℕ =>
        p.Prime ∧ 2*(n:ℝ)-2*G ≤ p ∧ (p:ℝ) ≤ 2*n-G)
    let SlotRepeat (A : Finset ℕ) (n : ℕ) (G : ℝ) :=
      {z : ℕ × ℕ × ℕ × ℕ // z.1 ∈ primeWindow n G ∧ z.2.1 ∈ Finset.Ioc (z.1/2) n ∧
        z.2.2.1 ∈ slotMultipliers A z.1 z.2.1 ∧ z.2.2.2 ∈ slotMultipliers A z.1 z.2.1 ∧
        z.2.2.1 < z.2.2.2}
    let repeatHeight (z : ℕ × ℕ × ℕ × ℕ) := z.2.2.2 / z.2.2.1.gcd z.2.2.2
    let primesBetween (x y : ℝ) := Nat.primesLE ⌊y⌋₊ \ Nat.primesLE ⌊x⌋₊
    let PrimeDensity (n : ℕ) (G θ : ℝ) : Prop :=
      (θ*G / Real.log n ≤ (primesBetween (2*n-2*G) (2*n-G)).card) ∧
      (∀ y r : ℝ, G ≤ y → y ≤ n → 1 ≤ r → r ≤ n/G →
        θ*y / (r*Real.log n) ≤ (primesBetween ((n-y)/r) (n/r)).card)
    let windowMass (n : ℕ) (G : ℝ) : ℕ :=
      ∑ p ∈ primeWindow n G, (2*n-p)
    let totalExcess (A : Finset ℕ) (n : ℕ) (G : ℝ) : ℕ :=
      ∑ p ∈ primeWindow n G, slotExcess A n p
    ∀ {A n} {G θ : ℝ},
      BoundedFamily A n →
      2220000000000 < n →
      0<G →
      1000*G ≤ n →
      Real.sqrt n ≤ G →
      1/4 ≤ θ →
      PrimeDensity n G θ →
      ∀ (w : SlotRepeat A n G),
      ((repeatHeight w.val):ℝ) ≤ ((n:ℝ)/G)^4 →
      θ/(8*Real.log n) * ((windowMass n G:ℝ)*Real.log (repeatHeight w.val)) ≤ totalExcess A n G := by
  intro BoundedFamily slotMultipliers slotExcess primeWindow SlotRepeat repeatHeight primesBetween PrimeDensity windowMass totalExcess A n G θ F big hG width wide theta density w size
  exact lower_of_cofactor_counts F big hG width wide theta (by positivity) w size (fun _ hp => density_slot_counts density hp)

end OMA.R_Erdos402_erdos_402_variants_equality_R1_H2_R1.Analytic

namespace OMA.R_Erdos402_erdos_402_variants_equality_R1_H2_R1.Analytic

/-- Below 2·10¹⁴ the fourth-root condition follows just from D ≤ n.
Thus the whole §4 lower estimate there needs only §6.1. -/
theorem lower_in_initial_range :
    let BoundedFamily (A : Finset ℕ) (n : ℕ) : Prop :=
      A.card = n ∧ 0 ∉ A ∧ A.gcd id = 1 ∧
      (∀ x ∈ A, ∀ q : ℕ, q.Prime → q ∣ x → 2*q ≤ n) ∧
      (∀ x ∈ A, ∀ y ∈ A, x ≤ x.gcd y * n)
    let slotMultipliers (A : Finset ℕ) (p a : ℕ) : Finset ℕ :=
      (A.image (· / a)).filter (fun d => a*d ∈ A ∧ (p-a)*d ∈ A)
    let slotExcess (A : Finset ℕ) (n p : ℕ) : ℕ :=
      ∑ a ∈ Finset.Ioc (p/2) n, ((slotMultipliers A p a).card-1)
    let primeWindow (n : ℕ) (G : ℝ) : Finset ℕ :=
      (Finset.Ioc n (2*n)).filter (fun p : ℕ =>
        p.Prime ∧ 2*(n:ℝ)-2*G ≤ p ∧ (p:ℝ) ≤ 2*n-G)
    let SlotRepeat (A : Finset ℕ) (n : ℕ) (G : ℝ) :=
      {z : ℕ × ℕ × ℕ × ℕ // z.1 ∈ primeWindow n G ∧ z.2.1 ∈ Finset.Ioc (z.1/2) n ∧
        z.2.2.1 ∈ slotMultipliers A z.1 z.2.1 ∧ z.2.2.2 ∈ slotMultipliers A z.1 z.2.1 ∧
        z.2.2.1 < z.2.2.2}
    let repeatHeight (z : ℕ × ℕ × ℕ × ℕ) := z.2.2.2 / z.2.2.1.gcd z.2.2.2
    let primesBetween (x y : ℝ) := Nat.primesLE ⌊y⌋₊ \ Nat.primesLE ⌊x⌋₊
    let PrimeDensity (n : ℕ) (G θ : ℝ) : Prop :=
      (θ*G / Real.log n ≤ (primesBetween (2*n-2*G) (2*n-G)).card) ∧
      (∀ y r : ℝ, G ≤ y → y ≤ n → 1 ≤ r → r ≤ n/G →
        θ*y / (r*Real.log n) ≤ (primesBetween ((n-y)/r) (n/r)).card)
    let windowMass (n : ℕ) (G : ℝ) : ℕ :=
      ∑ p ∈ primeWindow n G, (2*n-p)
    let totalExcess (A : Finset ℕ) (n : ℕ) (G : ℝ) : ℕ :=
      ∑ p ∈ primeWindow n G, slotExcess A n p
    let paperWidth (n : ℕ) : ℝ :=
      if Real.log n < 50 then n/(5*Real.log n^2)
      else if Real.log n < 2000 then n/(30*Real.log n) else 40*n/Real.log n^2
    let paperDensity (n : ℕ) : ℝ := if Real.log n < 50 then 1/3 else 1/2
    ∀ {A n},
      BoundedFamily A n →
      2220000000000 < n →
      n ≤ 200000000000000 →
      PrimeDensity n (paperWidth n) (paperDensity n) →
      ∀ (w : SlotRepeat A n (paperWidth n)),
      paperDensity n/(8*Real.log n)*((windowMass n (paperWidth n):ℝ)*Real.log (repeatHeight w.val))
            ≤ totalExcess A n (paperWidth n) := by
  intro BoundedFamily slotMultipliers slotExcess primeWindow SlotRepeat repeatHeight primesBetween PrimeDensity windowMass totalExcess paperWidth paperDensity A n F big upper density w
  obtain ⟨g,width,theta⟩ := paperWidth_bounds big
  have N : 0<(n:ℝ) := by exact_mod_cast (show 0<n by omega)
  have L := log_gt_28_of_large big
  have U : (n:ℝ) ≤ 200000000000000 := by exact_mod_cast upper
  have regime : Real.log n < 50 := by
    apply (Real.log_lt_iff_lt_exp N).mpr
    calc
      (n:ℝ) ≤ _ := U
      _ < (2:ℝ)^50 := by norm_num
      _ ≤ Real.exp 1 ^ (50:ℕ) := by gcongr; exact Real.exp_one_gt_two.le
      _ = Real.exp 50 := by simp [← Real.exp_nat_mul]
  have eq : (n:ℝ)/paperWidth n = 5*Real.log n^2 := by
    simp only [paperWidth,if_pos regime,div_div_eq_mul_div]; field_simp
  apply lower_of_fourth_root F big g width (sqrt_le_paperWidth big)
    (by norm_num [paperDensity,if_pos regime]) density w
  rw [eq]
  calc
    ((repeatHeight w.val):ℝ) ≤ n := by exact_mod_cast (repeat_height_bounds F w).2
    _ ≤ _ := U
    _ ≤ (5*(28:ℝ)^2)^4 := by norm_num
    _ ≤ _ := by gcongr

end OMA.R_Erdos402_erdos_402_variants_equality_R1_H2_R1.Analytic

/- Reduction of the platform target to the outstanding analytic estimates -/

namespace OMA.R_Erdos402_erdos_402_variants_equality_R1_H2_R1.Analytic

/-- The remaining mathematical inputs expressed on the actual platform
family and the exact finite counts. This theorem connects them to H2. -/
theorem H2_of_remaining_estimates :
    let BoundedFamily (A : Finset ℕ) (n : ℕ) : Prop :=
      A.card = n ∧ 0 ∉ A ∧ A.gcd id = 1 ∧
      (∀ x ∈ A, ∀ q : ℕ, q.Prime → q ∣ x → 2*q ≤ n) ∧
      (∀ x ∈ A, ∀ y ∈ A, x ≤ x.gcd y * n)
    let slotMultipliers (A : Finset ℕ) (p a : ℕ) : Finset ℕ :=
      (A.image (· / a)).filter (fun d => a*d ∈ A ∧ (p-a)*d ∈ A)
    let slotExcess (A : Finset ℕ) (n p : ℕ) : ℕ :=
      ∑ a ∈ Finset.Ioc (p/2) n, ((slotMultipliers A p a).card-1)
    let primeWindow (n : ℕ) (G : ℝ) : Finset ℕ :=
      (Finset.Ioc n (2*n)).filter (fun p : ℕ =>
        p.Prime ∧ 2*(n:ℝ)-2*G ≤ p ∧ (p:ℝ) ≤ 2*n-G)
    let SlotRepeat (A : Finset ℕ) (n : ℕ) (G : ℝ) :=
      {z : ℕ × ℕ × ℕ × ℕ // z.1 ∈ primeWindow n G ∧ z.2.1 ∈ Finset.Ioc (z.1/2) n ∧
        z.2.2.1 ∈ slotMultipliers A z.1 z.2.1 ∧ z.2.2.2 ∈ slotMultipliers A z.1 z.2.1 ∧
        z.2.2.1 < z.2.2.2}
    let repeatHeight (z : ℕ × ℕ × ℕ × ℕ) := z.2.2.2 / z.2.2.1.gcd z.2.2.2
    let primesBetween (x y : ℝ) := Nat.primesLE ⌊y⌋₊ \ Nat.primesLE ⌊x⌋₊
    let PrimeDensity (n : ℕ) (G θ : ℝ) : Prop :=
      (θ*G / Real.log n ≤ (primesBetween (2*n-2*G) (2*n-G)).card) ∧
      (∀ y r : ℝ, G ≤ y → y ≤ n → 1 ≤ r → r ≤ n/G →
        θ*y / (r*Real.log n) ≤ (primesBetween ((n-y)/r) (n/r)).card)
    let divisorPairs (n D m : ℕ) : Finset (ℕ × ℕ) :=
      ((Finset.Icc 2 D) ×ˢ (Finset.Icc 2 D)).filter
        (fun z => z.1 < z.2 ∧ z.1*z.2 ∣ m ∧ m*z.2 ≤ n*z.1)
    let windowMass (n : ℕ) (G : ℝ) : ℕ :=
      ∑ p ∈ primeWindow n G, (2*n-p)
    let totalExcess (A : Finset ℕ) (n : ℕ) (G : ℝ) : ℕ :=
      ∑ p ∈ primeWindow n G, slotExcess A n p
    let divisorMajorant (n D : ℕ) (G : ℝ) : ℕ :=
      ∑ p ∈ primeWindow n G, ∑ a ∈ Finset.Ioc (p/2) n,
        let u := (divisorPairs n D a).card
        let v := (divisorPairs n D (p-a)).card
        u + v + u*v
    let paperWidth (n : ℕ) : ℝ :=
      if Real.log n < 50 then n/(5*Real.log n^2)
      else if Real.log n < 2000 then n/(30*Real.log n) else 40*n/Real.log n^2
    let paperDensity (n : ℕ) : ℝ := if Real.log n < 50 then 1/3 else 1/2
    let paperUpperCoefficient (n : ℕ) : ℝ :=
      if Real.log n < 50 then (3.6/10)/Real.log n^2
      else if Real.log n < 2000 then (3.72/60)/Real.log n
      else (20*2.9)/Real.log n^2
    (∀ n : ℕ, 2220000600000 < n → PrimeDensity n (paperWidth n) (paperDensity n)) →
      (∀ {n A}, 200000000000000 < n → BoundedFamily A n →
      ∀ w : SlotRepeat A n (paperWidth n), (∀ z : SlotRepeat A n (paperWidth n), (repeatHeight z.val) ≤ (repeatHeight w.val)) →
        ((n:ℝ)/paperWidth n)^4 < (repeatHeight w.val) →
        paperDensity n/(8*Real.log n) * ((windowMass n (paperWidth n):ℝ) * Real.log (repeatHeight w.val))
          ≤ totalExcess A n (paperWidth n)) →
      (∀ {n A}, 2220000600000 < n → BoundedFamily A n →
      ∀ w : SlotRepeat A n (paperWidth n), (∀ z : SlotRepeat A n (paperWidth n), (repeatHeight z.val) ≤ (repeatHeight w.val)) →
        (divisorMajorant n (repeatHeight w.val) (paperWidth n):ℝ) ≤
          paperUpperCoefficient n * ((windowMass n (paperWidth n):ℝ)*Real.log (repeatHeight w.val))) →
      OMA.R_Erdos402_erdos_402_variants_equality_R1.H2 := by
  intro BoundedFamily slotMultipliers slotExcess primeWindow SlotRepeat repeatHeight primesBetween PrimeDensity
    divisorPairs windowMass totalExcess divisorMajorant paperWidth paperDensity paperUpperCoefficient density
    lower upper n A hn size zero primitive smooth
  by_cases initial : n ≤ 2220000600000
  · exact H2_initial_corridor hn initial A size zero primitive smooth
  have beyond := lt_of_not_ge initial
  by_contra! no
  have F : BoundedFamily A n := ⟨size,zero,primitive,smooth,no⟩
  obtain ⟨gp,width,theta⟩ := paperWidth_bounds hn
  have thin : 10*paperWidth n ≤ n := by linarith
  obtain ⟨w,hw,hm⟩ := maximal_repeat_of_density F (by omega) gp thin theta (density n beyond)
  have P : (0:ℝ) < windowMass n (paperWidth n) := Nat.cast_pos.mpr (windowMass_pos w gp)
  have D : 0 < Real.log (repeatHeight w.val) := Real.log_pos (by exact_mod_cast (show 1<(repeatHeight w.val) from hw.1))
  have cap : (totalExcess A n (paperWidth n):ℝ) ≤ divisorMajorant n (repeatHeight w.val) (paperWidth n) :=
    Nat.cast_le.mpr (totalExcess_le_divisorMajorant F w hm thin)
  have thetaBound : (1/4:ℝ) ≤ paperDensity n := by unfold paperDensity; split <;> norm_num
  have low : paperDensity n/(8*Real.log n)*((windowMass n (paperWidth n):ℝ)*Real.log (repeatHeight w.val))
      ≤ totalExcess A n (paperWidth n) := by
    by_cases h : ((repeatHeight w.val):ℝ) ≤ ((n:ℝ)/paperWidth n)^4
    · exact lower_of_fourth_root F hn gp width (sqrt_le_paperWidth hn) thetaBound (density n beyond) w h
    · by_cases below : n ≤ 200000000000000
      · exact lower_in_initial_range F hn below (density n beyond) w
      · exact lower (lt_of_not_ge below) F w hm (lt_of_not_ge h)
  exact (mul_lt_mul_of_pos_right (paper_upper_lt_lower hn) (mul_pos P D)).not_ge
    ((low.trans cap).trans (upper beyond F w hm))

end OMA.R_Erdos402_erdos_402_variants_equality_R1_H2_R1.Analytic

namespace OMA.R_Erdos402_erdos_402_variants_equality_R1_H2_R1.Analytic

/-- Uniform lower bound on the three choices of G, including their endpoints. -/
theorem paperWidth_log_floor :
    let paperWidth (n : ℕ) : ℝ :=
      if Real.log n < 50 then n/(5*Real.log n^2)
      else if Real.log n < 2000 then n/(30*Real.log n) else 40*n/Real.log n^2
    ∀ {n : ℕ},
      2220000000000 < n →
      (n:ℝ)/(5*Real.log n^2) ≤ paperWidth n := by
  intro paperWidth n hn
  have L := log_gt_28_of_large hn
  have lp : 0 < Real.log n := by linarith
  unfold paperWidth
  split_ifs
  · rfl
  · apply div_le_div_of_nonneg_left (by positivity) (by positivity)
    nlinarith [mul_nonneg lp.le (show 0≤Real.log n-6 by linarith)]
  · rw [div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith only [mul_nonneg (Nat.cast_nonneg n : 0≤(n:ℝ)) (sq_nonneg (Real.log n))]

/-- A sixth-power exponential comparison valid at the actual lower cutoff. -/
theorem log_sixth_bound {n : ℕ} (hn : 2220000000000 < n) : 3125*(Real.log n)^6 ≤ n := by
  let L := Real.log n
  by_cases small : L ≤ 29
  · have p := pow_le_pow_left₀ (Real.log_nonneg (by exact_mod_cast (show 1≤n by omega))) small 6
    have N : (2220000000000:ℝ)<n := by exact_mod_cast hn
    change 3125*L^6 ≤ n
    linarith
  have hL : 29 ≤ L := (lt_of_not_ge small).le
  have N : 0 < (n:ℝ) := by exact_mod_cast (show 0<n by omega)
  have e : (2.7:ℝ) ≤ Real.exp 1 := le_trans (by norm_num) Real.exp_one_gt_d9.le
  have initial : 3125*(29:ℝ)^6 ≤ Real.exp 29 := calc
    _ ≤ (2.7:ℝ)^29 := by norm_num
    _ ≤ Real.exp 1 ^ (29:ℕ) := by gcongr
    _ = _ := by simp [← Real.exp_nat_mul]
  have linear : L/29 ≤ Real.exp ((L-29)/6) := by linarith [Real.add_one_le_exp ((L-29)/6)]
  have pow6 : (L/29)^6 ≤ Real.exp (L-29) := calc
    _ ≤ Real.exp ((L-29)/6)^6 := by gcongr
    _ = _ := by rw [← Real.exp_nat_mul]; norm_num; ring_nf
  have h := mul_le_mul initial pow6 (by positivity : 0 ≤ (L/29)^6) (Real.exp_pos _).le
  rw [← Real.exp_add,show 29+(L-29)=L by ring,Real.exp_log N] at h
  change 3125*L^6 ≤ _
  linarith

/-- The geometric requirement (5n)^(2/3) ≤ G from the end of Lemma 6.1. -/
theorem paperWidth_five_sqrt :
    let paperWidth (n : ℕ) : ℝ :=
      if Real.log n < 50 then n/(5*Real.log n^2)
      else if Real.log n < 2000 then n/(30*Real.log n) else 40*n/Real.log n^2
    ∀ {n : ℕ},
      2220000000000 < n →
      5*(n:ℝ) ≤ paperWidth n * Real.sqrt (paperWidth n) := by
  intro paperWidth n hn
  let G := paperWidth n
  let L := Real.log n
  have gp : 0 < G := (paperWidth_bounds hn).1
  have lp : 0 < L := by have h := log_gt_28_of_large hn; dsimp [L]; linarith
  have np : (0:ℝ)<n := by exact_mod_cast (show 0<n by omega)
  have den : 0 < 5*L^2 := by positivity
  have width : (n:ℝ) ≤ G*(5*L^2) := (div_le_iff₀ den).mp (paperWidth_log_floor hn)
  have six : 3125*L^6 ≤ n := log_sixth_bound hn
  have cube : (n:ℝ)^3 ≤ (G*(5*L^2))^3 := by gcongr
  have cap : 25*(n:ℝ)^2 ≤ G^3 := by
    apply le_of_mul_le_mul_right (a := 125*L^6) _ (by positivity)
    nlinarith only [mul_le_mul_of_nonneg_left six (sq_nonneg (n:ℝ)),cube]
  change 5*(n:ℝ) ≤ G*Real.sqrt G
  apply (sq_le_sq₀ (by positivity) (by positivity)).mp
  rw [mul_pow G,Real.sq_sqrt gp.le]
  nlinarith only [cap]

theorem paperWidth_sqrt_margin :
    let paperWidth (n : ℕ) : ℝ :=
      if Real.log n < 50 then n/(5*Real.log n^2)
      else if Real.log n < 2000 then n/(30*Real.log n) else 40*n/Real.log n^2
    ∀ {n : ℕ},
      2220000000000 < n →
      4*(n:ℝ) ≤ paperWidth n * Real.sqrt (paperWidth n) := by
  intro paperWidth n hn
  linarith [paperWidth_five_sqrt hn,Nat.cast_nonneg (α := ℝ) n]

/-- x/log² x increases above exp 2. Scaling the upper endpoint controls the
theta error at *both* ends even when the lower endpoint is close to zero. -/
theorem error_slope {a x : ℝ} (a0 : 0 < a) (logA : 2 ≤ Real.log a) (ax : a ≤ x) :
    a/(Real.log a)^2 ≤ x/(Real.log x)^2 := by
  have x0 := a0.trans_le ax
  have L := Real.log_le_log a0 ax
  let d := (Real.log x - Real.log a)/2
  have h : Real.log x ≤ Real.log a*Real.exp d := by
    have inc := Real.add_one_le_exp d
    have pos : 0 ≤ d := by dsimp [d]; linarith
    have mul := mul_le_mul_of_nonneg_left inc (show 0≤Real.log a by linarith)
    dsimp [d] at *
    nlinarith only [mul,mul_le_mul_of_nonneg_right logA pos]
  have squared : Real.log x ^ 2 ≤ (Real.log a*Real.exp d)^2 :=
    pow_le_pow_left₀ (by linarith) h 2
  have exp : Real.exp d ^ 2 = x/a := by
    rw [sq,← Real.exp_add,show d+d=Real.log x-Real.log a by dsimp [d]; ring,
      Real.exp_sub,Real.exp_log a0,Real.exp_log x0]
  rw [mul_pow,exp] at squared
  rw [div_le_div_iff₀ (sq_pos_of_pos (by linarith)) (sq_pos_of_pos (by linarith))]
  calc
    _ ≤ a*(Real.log a^2*(x/a)) := mul_le_mul_of_nonneg_left squared a0.le
    _ = _ := by field_simp

end OMA.R_Erdos402_erdos_402_variants_equality_R1_H2_R1.Analytic

namespace OMA.R_Erdos402_erdos_402_variants_equality_R1_H2_R1.Analytic

theorem paperDensity_le_half :
    let paperDensity (n : ℕ) : ℝ := if Real.log n < 50 then 1/3 else 1/2
    ∀ (n : ℕ),
      paperDensity n ≤ 1/2 := by
  intro paperDensity n
  unfold paperDensity
  split <;> norm_num

private theorem theta_finite_upper :
    let FiniteThetaBounds : Prop :=
      (∀ x : ℝ, 1427 ≤ x → x ≤ 7713133853 → x-Chebyshev.theta x ≤ 2*Real.sqrt x) ∧
      (∀ x : ℝ, 1 ≤ x → x ≤ 7713133853 → Chebyshev.theta x ≤ x)
    FiniteThetaBounds →
      ∀ {a : ℝ},
      0 ≤ a →
      a ≤ 7713133853 →
      Chebyshev.theta a ≤ a := by
  intro FiniteThetaBounds finite a a0 cap
  by_cases ha : 1 ≤ a
  · exact finite.2 a ha cap
  · rwa [Chebyshev.theta_eq_zero_of_lt_two (by linarith)]

/-- Error in a theta increment, allowing the left endpoint on either side of the switch. -/
theorem theta_increment_high :
    let DusartThetaRow : Prop := ∀ x : ℝ, 7713133853 < x →
      |Chebyshev.theta x - x| < (1/100 : ℝ)*x/(Real.log x)^2
    DusartThetaRow →
      ∀ {a x : ℝ},
      (a ≤ 7713133853 → Chebyshev.theta a ≤ a) →
      a ≤ x →
      7713133853 < x →
      x-a-2*((1/100:ℝ)*x/(Real.log x)^2) ≤ Chebyshev.theta x-Chebyshev.theta a := by
  intro DusartThetaRow tail a x finiteUpper ax switch
  have lo := (abs_lt.mp (tail x switch)).1
  have E : 0 ≤ (1/100:ℝ)*x/(Real.log x)^2 := by
    have xp : 0<x := by linarith
    positivity
  by_cases small : a ≤ 7713133853
  · linarith [finiteUpper small]
  · have aPos : 0<a := by linarith
    have logA : 2 ≤ Real.log a := by
      apply (Real.le_log_iff_exp_le aPos).mpr
      have e : Real.exp 2 ≤ (3:ℝ)^2 := calc
        _ = Real.exp 1 ^ (2:ℕ) := by simp [← Real.exp_nat_mul]
        _ ≤ _ := by gcongr; exact Real.exp_one_lt_three.le
      linarith
    have H := mul_le_mul_of_nonneg_left (error_slope aPos logA ax) (by norm_num : (0:ℝ) ≤ 1/100)
    simp only [← mul_div_assoc] at H
    linarith only [lo,(abs_lt.mp (tail a (lt_of_not_ge small))).2,H]

/-- Geometry for the original cofactors r≤n/G and the additional cofactors
r⁴≤n needed when D>(n/G)^4. In the finite theta range both satisfy x≥G. -/
theorem cofactor_geometry :
    let paperWidth (n : ℕ) : ℝ :=
      if Real.log n < 50 then n/(5*Real.log n^2)
      else if Real.log n < 2000 then n/(30*Real.log n) else 40*n/Real.log n^2
    ∀ {n : ℕ},
      2220000000000 < n →
      ∀ {r x : ℝ},
      1 ≤ r →
      x*r=n →
      (r ≤ n/paperWidth n ∨ r^4 ≤ n) →
      Real.sqrt n ≤ x ∧ (x ≤ 7713133853 → paperWidth n ≤ x) := by
  intro paperWidth n hn r x r1 product eligible
  have gp := (paperWidth_bounds hn).1
  have rp : 0<r := by linarith
  have n0 : 0<(n:ℝ) := by exact_mod_cast (show 0<n by omega)
  have x0 : 0<x := pos_of_mul_pos_left (product ▸ n0 : 0<x*r) rp.le
  have gBound (h : r ≤ n/paperWidth n) : paperWidth n ≤ x := by
    apply le_of_mul_le_mul_right (a := r) _ rp
    simpa only [product,mul_comm (paperWidth n) r] using (le_div_iff₀ gp).mp h
  rcases eligible with h | h
  · exact ⟨(sqrt_le_paperWidth hn).trans (gBound h),fun _ => gBound h⟩
  · have r3 : r^3 ≤ x := by
      apply le_of_mul_le_mul_right (a := r) _ rp
      nlinarith only [h,product]
    have rx : r ≤ x := by
      have sq : (1:ℝ)^2 ≤ r^2 := by gcongr
      nlinarith only [mul_le_mul_of_nonneg_right sq rp.le,r3]
    refine ⟨Real.sqrt_le_iff.mpr ⟨x0.le,by nlinarith only [mul_le_mul_of_nonneg_left rx x0.le,product]⟩,?_⟩
    intro small
    have rSmall : r ≤ 2000 := by
      by_contra! bad
      have : (2000:ℝ)^3 < r^3 := by gcongr
      linarith
    have nSmall : (n:ℝ) ≤ 7713133853*2000 := product ▸ mul_le_mul small rSmall rp.le (by norm_num)
    have logSmall : Real.log n < 50 := by
      apply (Real.log_lt_iff_lt_exp n0).mpr
      calc
        _ ≤ _ := nSmall
        _ < (2:ℝ)^50 := by norm_num
        _ ≤ Real.exp 1 ^ (50:ℕ) := by gcongr; exact Real.exp_one_gt_two.le
        _ = _ := by simp [← Real.exp_nat_mul]
    apply gBound
    simp only [paperWidth,if_pos logSmall,div_div_eq_mul_div]
    have eq : (n:ℝ)*(5*Real.log n^2)/n = 5*Real.log n^2 := by field_simp
    rw [eq]
    nlinarith [log_gt_28_of_large hn,sq_nonneg (Real.log n-28)]

/-- All scaled inner windows of Lemma 6.1, with the additional range r⁴≤n.
The two explicit one-variable theta bounds are the only analytic inputs. -/
theorem inner_density_of_local_theta :
    let primesBetween (x y : ℝ) := Nat.primesLE ⌊y⌋₊ \ Nat.primesLE ⌊x⌋₊
    let paperWidth (n : ℕ) : ℝ :=
      if Real.log n < 50 then n/(5*Real.log n^2)
      else if Real.log n < 2000 then n/(30*Real.log n) else 40*n/Real.log n^2
    let paperDensity (n : ℕ) : ℝ := if Real.log n < 50 then 1/3 else 1/2
    let DusartThetaRow : Prop := ∀ x : ℝ, 7713133853 < x →
      |Chebyshev.theta x - x| < (1/100 : ℝ)*x/(Real.log x)^2
    DusartThetaRow →
      ∀ {n : ℕ},
      2220000000000 < n →
      ∀ {y r : ℝ},
      paperWidth n ≤ y →
      y ≤ n →
      1 ≤ r →
      (r ≤ n/paperWidth n ∨ r^4 ≤ n) →
      ((n:ℝ)/r ≤ 7713133853 → (n:ℝ)/r-Chebyshev.theta (n/r) ≤ 2*Real.sqrt (n/r)) →
      (((n:ℝ)-y)/r ≤ 7713133853 → Chebyshev.theta (((n:ℝ)-y)/r) ≤ ((n:ℝ)-y)/r) →
      paperDensity n*y/(r*Real.log n) ≤ (primesBetween (((n:ℝ)-y)/r) (n/r)).card := by
  intro primesBetween paperWidth paperDensity DusartThetaRow tail n hn y r gy yn r1 range finiteLower finiteUpper
  let G := paperWidth n
  let x := (n:ℝ)/r
  let a := ((n:ℝ)-y)/r
  have N : 0<(n:ℝ) := by exact_mod_cast (show 0<n by omega)
  have rp : 0<r := by linarith
  have gp : 0<G := (paperWidth_bounds hn).1
  have yp : 0<y := gp.trans_le gy
  have L := log_gt_28_of_large hn
  have lp : 0<Real.log n := by linarith
  have px : x*r=n := div_mul_cancel₀ _ rp.ne'
  obtain ⟨sx,smallG⟩ := cofactor_geometry hn r1 px range
  have xp : 0<x := (Real.sqrt_pos.mpr N).trans_le sx
  have xlog : Real.log n / 2 ≤ Real.log x := by
    simpa only [Real.log_sqrt N.le] using Real.log_le_log (Real.sqrt_pos.mpr N) sx
  have lx : 0<Real.log x := by linarith
  have a0 : 0≤a := div_nonneg (sub_nonneg.mpr yn) rp.le
  have gap : x-a=y/r := by dsimp [x,a]; ring
  have ax : a≤x := by have h := div_pos yp rp; linarith
  have lower : y/r/2 ≤ Chebyshev.theta x-Chebyshev.theta a := by
    by_cases small : x ≤ 7713133853
    · have sq := Real.sq_sqrt xp.le
      have ge := Real.sqrt_le_sqrt (smallG small)
      have bound := (paperWidth_sqrt_margin hn).trans (mul_le_mul_of_nonneg_left ge gp.le)
      have budget : 4*Real.sqrt x*r ≤ G := by
        apply le_of_mul_le_mul_right (a := Real.sqrt x) _ (Real.sqrt_pos.mpr xp)
        calc
          _ = 4*(Real.sqrt x)^2*r := by ring
          _ = 4*(n:ℝ) := by rw [sq,← px]; ring
          _ ≤ _ := bound
      have pay : 4*Real.sqrt x ≤ y/r := (le_div_iff₀ rp).mpr (budget.trans gy)
      linarith [finiteLower small,finiteUpper (ax.trans small)]
    · have cap := theta_increment_high tail finiteUpper ax (lt_of_not_ge small)
      have den : 0 < 5*Real.log n^2 := by positivity
      have base := (div_le_iff₀ den).mp (paperWidth_log_floor hn)
      have logSq := (sq_le_sq₀ (by positivity) lx.le).mpr xlog
      have price : 2*((1/100:ℝ)*x/(Real.log x)^2) ≤ y/r/2 := by
        rw [le_div_iff₀ (by norm_num : (0:ℝ)<2),le_div_iff₀ rp]
        field_simp [lx.ne']
        nlinarith only [px,base,mul_le_mul_of_nonneg_left logSq yp.le,
          mul_le_mul_of_nonneg_right gy (sq_nonneg (Real.log n))]
      linarith
  have count := theta_increment_le a0 ax
  have logle : Real.log x ≤ Real.log n := Real.log_le_log xp (div_le_self N.le r1)
  apply (div_le_iff₀ (mul_pos rp lp)).mpr
  change paperDensity n*y ≤ ((primesBetween a x).card:ℝ)*(r*Real.log n)
  have c := lower.trans count
  have c' := c.trans (mul_le_mul_of_nonneg_left logle (Nat.cast_nonneg _))
  have H := mul_le_mul_of_nonneg_right c' rp.le
  have recover : y/r/2*r=y/2 := by field_simp
  nlinarith only [H,recover,mul_le_mul_of_nonneg_right (paperDensity_le_half n) yp.le]

theorem inner_density_at_endpoints :
    let primesBetween (x y : ℝ) := Nat.primesLE ⌊y⌋₊ \ Nat.primesLE ⌊x⌋₊
    let paperWidth (n : ℕ) : ℝ :=
      if Real.log n < 50 then n/(5*Real.log n^2)
      else if Real.log n < 2000 then n/(30*Real.log n) else 40*n/Real.log n^2
    let paperDensity (n : ℕ) : ℝ := if Real.log n < 50 then 1/3 else 1/2
    let DusartThetaRow : Prop := ∀ x : ℝ, 7713133853 < x →
      |Chebyshev.theta x - x| < (1/100 : ℝ)*x/(Real.log x)^2
    let FiniteThetaBounds : Prop :=
      (∀ x : ℝ, 1427 ≤ x → x ≤ 7713133853 → x-Chebyshev.theta x ≤ 2*Real.sqrt x) ∧
      (∀ x : ℝ, 1 ≤ x → x ≤ 7713133853 → Chebyshev.theta x ≤ x)
    DusartThetaRow →
      ∀ {n : ℕ},
      2220000000000 < n →
      ∀ {y r : ℝ},
      paperWidth n ≤ y →
      y ≤ n →
      1 ≤ r →
      (r ≤ n/paperWidth n ∨ r^4 ≤ n) →
      (FiniteThetaBounds ∨ 7713133853 < ((n:ℝ)-y)/r) →
          paperDensity n*y/(r*Real.log n) ≤ (primesBetween (((n:ℝ)-y)/r) (n/r)).card := by
  intro primesBetween paperWidth paperDensity DusartThetaRow FiniteThetaBounds tail n hn y r gy yn r1 range
    endpoints
  have rp : 0<r := by linarith
  have gy0 := (paperWidth_bounds hn).1.trans_le gy
  have ax : ((n:ℝ)-y)/r ≤ n/r := by gcongr; linarith
  apply inner_density_of_local_theta tail hn gy yn r1 range
  · intro small
    have finite := endpoints.resolve_right (not_lt.mpr (ax.trans small))
    have sx := (cofactor_geometry hn r1 (div_mul_cancel₀ (n:ℝ) rp.ne') range).1
    apply finite.1 _ _ small
    apply le_trans _ sx
    apply (Real.le_sqrt (by norm_num) (Nat.cast_nonneg n)).mpr
    have : (2220000000000:ℝ)<n := by exact_mod_cast hn
    linarith
  · intro small
    exact theta_finite_upper (endpoints.resolve_right (not_lt.mpr small)) (div_nonneg (sub_nonneg.mpr yn) rp.le) small

end OMA.R_Erdos402_erdos_402_variants_equality_R1_H2_R1.Analytic

namespace OMA.R_Erdos402_erdos_402_variants_equality_R1_H2_R1.Analytic

/-- Both outer endpoints exceed the Dusart threshold in all three regimes. -/
theorem outer_density_from_dusart :
    let primesBetween (x y : ℝ) := Nat.primesLE ⌊y⌋₊ \ Nat.primesLE ⌊x⌋₊
    let paperWidth (n : ℕ) : ℝ :=
      if Real.log n < 50 then n/(5*Real.log n^2)
      else if Real.log n < 2000 then n/(30*Real.log n) else 40*n/Real.log n^2
    let paperDensity (n : ℕ) : ℝ := if Real.log n < 50 then 1/3 else 1/2
    let DusartThetaRow : Prop := ∀ x : ℝ, 7713133853 < x →
      |Chebyshev.theta x - x| < (1/100 : ℝ)*x/(Real.log x)^2
    DusartThetaRow →
      ∀ {n : ℕ},
      2220000000000 < n →
      paperDensity n*paperWidth n/Real.log n ≤
            (primesBetween (2*(n:ℝ)-2*paperWidth n) (2*n-paperWidth n)).card := by
  intro primesBetween paperWidth paperDensity DusartThetaRow tail n hn
  let G := paperWidth n
  let a := 2*(n:ℝ)-2*G
  let x := 2*(n:ℝ)-G
  have N : (2220000000000:ℝ)<n := by exact_mod_cast hn
  have L := log_gt_28_of_large hn
  have lp : 0<Real.log n := by linarith
  obtain ⟨g,thin,_⟩ := paperWidth_bounds hn
  change 0<G at g
  change 1000*G ≤ n at thin
  have na : (n:ℝ)≤a := by dsimp [a]; linarith
  have ax : a≤x := by dsimp [a,x]; linarith
  have a0 : 0<a := by linarith
  have A := Real.log_le_log (show 0<(n:ℝ) by linarith) na
  have X := Real.log_le_log a0 ax
  have XL : 0<Real.log x := by linarith
  have AL : 0<Real.log a := by linarith
  have width := (div_le_iff₀ (by positivity : 0<5*Real.log n^2)).mp (paperWidth_log_floor hn)
  change (n:ℝ) ≤ G*(5*Real.log n^2) at width
  have err (z : ℝ) (nz : (n:ℝ)≤z) (zu : z≤2*n) :
      (1/100:ℝ)*z/Real.log z^2 ≤ G/10 := by
    have Lz := Real.log_le_log (show 0<(n:ℝ) by linarith) nz
    have lz : 0<Real.log z := by linarith
    rw [div_le_div_iff₀ (sq_pos_of_pos lz) (by norm_num)]
    nlinarith only [zu,width,mul_le_mul_of_nonneg_left (pow_le_pow_left₀ lp.le Lz 2) g.le]
  have lo := (abs_lt.mp (tail x (by linarith))).1
  have hi := (abs_lt.mp (tail a (by linarith))).2
  have ea := err a na (by dsimp [a]; linarith)
  have ex := err x (na.trans ax) (by dsimp [x]; linarith)
  have gap : x-a=G := by dsimp [x,a]; ring
  have inc : 4/5*G ≤ Chebyshev.theta x-Chebyshev.theta a := by linarith
  have upperLog : Real.log x ≤ 3/2*Real.log n := calc
    _ ≤ Real.log (2*(n:ℝ)) := Real.log_le_log (a0.trans_le ax) (by dsimp [x]; linarith)
    _ = Real.log 2+Real.log n := Real.log_mul (by norm_num) (by linarith)
    _ ≤ _ := by linarith [Real.log_two_lt_d9]
  have c := inc.trans (theta_increment_le a0.le ax)
  have mass := c.trans (mul_le_mul_of_nonneg_left upperLog (Nat.cast_nonneg _))
  apply (div_le_iff₀ lp).mpr
  change paperDensity n*G ≤ ((primesBetween a x).card:ℝ)*Real.log n
  nlinarith only [mass,mul_le_mul_of_nonneg_right (paperDensity_le_half n) g.le,g]

/-- BaSo96 Lemma 6.1 for the three specified choices, conditional only
on the two stated classical one-variable estimates for theta. -/
theorem paper_prime_density_of_theta :
    let primesBetween (x y : ℝ) := Nat.primesLE ⌊y⌋₊ \ Nat.primesLE ⌊x⌋₊
    let PrimeDensity (n : ℕ) (G θ : ℝ) : Prop :=
      (θ*G / Real.log n ≤ (primesBetween (2*n-2*G) (2*n-G)).card) ∧
      (∀ y r : ℝ, G ≤ y → y ≤ n → 1 ≤ r → r ≤ n/G →
        θ*y / (r*Real.log n) ≤ (primesBetween ((n-y)/r) (n/r)).card)
    let paperWidth (n : ℕ) : ℝ :=
      if Real.log n < 50 then n/(5*Real.log n^2)
      else if Real.log n < 2000 then n/(30*Real.log n) else 40*n/Real.log n^2
    let paperDensity (n : ℕ) : ℝ := if Real.log n < 50 then 1/3 else 1/2
    let DusartThetaRow : Prop := ∀ x : ℝ, 7713133853 < x →
      |Chebyshev.theta x - x| < (1/100 : ℝ)*x/(Real.log x)^2
    let FiniteThetaBounds : Prop :=
      (∀ x : ℝ, 1427 ≤ x → x ≤ 7713133853 → x-Chebyshev.theta x ≤ 2*Real.sqrt x) ∧
      (∀ x : ℝ, 1 ≤ x → x ≤ 7713133853 → Chebyshev.theta x ≤ x)
    FiniteThetaBounds →
      DusartThetaRow →
      ∀ {n : ℕ},
      2220000000000 < n →
      PrimeDensity n (paperWidth n) (paperDensity n) := by
  intro primesBetween PrimeDensity paperWidth paperDensity DusartThetaRow FiniteThetaBounds finite tail n hn
  exact ⟨outer_density_from_dusart tail hn,fun _ _ gy yn r1 rr =>
    inner_density_at_endpoints tail hn gy yn r1 (Or.inl rr) (Or.inl finite)⟩

end OMA.R_Erdos402_erdos_402_variants_equality_R1_H2_R1.Analytic

namespace OMA.R_Erdos402_erdos_402_variants_equality_R1_H2_R1.Analytic

/-- A uniform numerical version of the elementary Chebyshev lower bound. -/
theorem theta_lower_million {x : ℝ} (big : 1000000 ≤ x) : 0.62*x ≤ Chebyshev.theta x := by
  have xp : 0<x := by linarith
  have root : (1000:ℝ) ≤ Real.sqrt x := (Real.le_sqrt (by norm_num) xp.le).mpr (by linarith)
  have rs := Real.sq_sqrt xp.le
  have rpos := Real.sqrt_pos.mpr xp
  have l1000 : Real.log 1000 ≤ 7 := by
    apply (Real.log_le_iff_le_exp (by norm_num)).mpr
    calc
      _ ≤ (2.7:ℝ)^7 := by norm_num
      _ ≤ Real.exp 1 ^ (7:ℕ) := by gcongr; linarith [Real.exp_one_gt_d9]
      _ = _ := by simp [← Real.exp_nat_mul]
  have logR := Real.log_le_sub_one_of_pos (div_pos rpos (by norm_num : (0:ℝ)<1000))
  rw [Real.log_div rpos.ne' (by norm_num),Real.log_sqrt xp.le] at logR
  have smallLog : 50*Real.log x ≤ Real.sqrt x := by linarith
  have cost := mul_le_mul_of_nonneg_left smallLog rpos.le
  have logPlus : Real.log (x+2) ≤ 1+Real.log x := calc
    _ ≤ Real.log (2*x) := Real.log_le_log (by linarith) (by linarith)
    _ = _ := Real.log_mul (by norm_num) xp.ne'
    _ ≤ _ := by linarith [Real.log_two_lt_d9]
  have main := mul_le_mul_of_nonneg_left (show (0.69:ℝ)≤Real.log 2 by linarith [Real.log_two_gt_d9])
    (show 0≤x-1 by linarith)
  have rx : Real.sqrt x ≤ x := by nlinarith only [rs,root,mul_nonneg (show 0≤Real.sqrt x-1 by linarith) rpos.le]
  linarith only [Chebyshev.theta_ge' (show 1≤x by linarith),cost,rs,smallLog,rx,logPlus,main,big]

/-- Long inner intervals require no external theta estimate. -/
theorem wide_inner_density :
    let primesBetween (x y : ℝ) := Nat.primesLE ⌊y⌋₊ \ Nat.primesLE ⌊x⌋₊
    let paperWidth (n : ℕ) : ℝ :=
      if Real.log n < 50 then n/(5*Real.log n^2)
      else if Real.log n < 2000 then n/(30*Real.log n) else 40*n/Real.log n^2
    let paperDensity (n : ℕ) : ℝ := if Real.log n < 50 then 1/3 else 1/2
    ∀ {n : ℕ},
      2220000000000 < n →
      ∀ {y r : ℝ},
      7*(n:ℝ) ≤ 8*y →
      y ≤ n →
      1 ≤ r →
      (r ≤ n/paperWidth n ∨ r^4 ≤ n) →
      paperDensity n*y/(r*Real.log n) ≤ (primesBetween (((n:ℝ)-y)/r) (n/r)).card := by
  intro primesBetween paperWidth paperDensity n hn y r wide yn r1 range
  let x := (n:ℝ)/r
  let a := ((n:ℝ)-y)/r
  have N : (2220000000000:ℝ) < n := by exact_mod_cast hn
  have rp : 0<r := by linarith
  have prod : x*r=n := div_mul_cancel₀ _ rp.ne'
  have sqrtN := (cofactor_geometry hn r1 prod range).1
  have big : 1000000 ≤ x := le_trans ((Real.le_sqrt (by norm_num) (Nat.cast_nonneg n)).mpr (by linarith)) sqrtN
  have a0 : 0≤a := div_nonneg (sub_nonneg.mpr yn) rp.le
  have eighth : 8*a ≤ x := by
    apply le_of_mul_le_mul_right (a := r) _ rp
    have prodA : a*r=(n:ℝ)-y := div_mul_cancel₀ _ rp.ne'
    nlinarith only [prod,prodA,wide]
  have ax : a≤x := by linarith
  have log4 : Real.log 4 ≤ 1.4 := by
    rw [show (4:ℝ)=2^2 by norm_num,Real.log_pow]
    linarith [Real.log_two_lt_d9]
  have high := theta_lower_million big
  have low := (Chebyshev.theta_le_log4_mul_x a0).trans (mul_le_mul_of_nonneg_right log4 a0)
  have inc : (x-a)/2 ≤ Chebyshev.theta x-Chebyshev.theta a := by linarith
  have count := inc.trans (theta_increment_le a0 ax)
  have ll : Real.log x ≤ Real.log n := Real.log_le_log (by linarith) (div_le_self (Nat.cast_nonneg _) r1)
  have h := mul_le_mul_of_nonneg_right (count.trans (mul_le_mul_of_nonneg_left ll (Nat.cast_nonneg _))) rp.le
  have recov : (x-a)/2*r=y/2 := by dsimp [x,a]; field_simp; ring
  have lp : 0<Real.log n := by linarith [log_gt_28_of_large hn]
  apply (div_le_iff₀ (mul_pos rp lp)).mpr
  change paperDensity n*y ≤ ((primesBetween a x).card:ℝ)*(r*Real.log n)
  nlinarith only [h,recov,mul_le_mul_of_nonneg_right (paperDensity_le_half n) (show 0≤y by linarith)]

/-- In the medium and high logarithmic regimes, a lower endpoint below
Dusart's threshold is covered by the elementary long-interval bound. -/
theorem prime_density_medium_and_high :
    let primesBetween (x y : ℝ) := Nat.primesLE ⌊y⌋₊ \ Nat.primesLE ⌊x⌋₊
    let PrimeDensity (n : ℕ) (G θ : ℝ) : Prop :=
      (θ*G / Real.log n ≤ (primesBetween (2*n-2*G) (2*n-G)).card) ∧
      (∀ y r : ℝ, G ≤ y → y ≤ n → 1 ≤ r → r ≤ n/G →
        θ*y / (r*Real.log n) ≤ (primesBetween ((n-y)/r) (n/r)).card)
    let paperWidth (n : ℕ) : ℝ :=
      if Real.log n < 50 then n/(5*Real.log n^2)
      else if Real.log n < 2000 then n/(30*Real.log n) else 40*n/Real.log n^2
    let paperDensity (n : ℕ) : ℝ := if Real.log n < 50 then 1/3 else 1/2
    let DusartThetaRow : Prop := ∀ x : ℝ, 7713133853 < x →
      |Chebyshev.theta x - x| < (1/100 : ℝ)*x/(Real.log x)^2
    DusartThetaRow →
      ∀ {n : ℕ},
      2220000000000 < n →
      50 ≤ Real.log n →
      PrimeDensity n (paperWidth n) (paperDensity n) := by
  intro primesBetween PrimeDensity paperWidth paperDensity DusartThetaRow tail n hn regime
  refine ⟨outer_density_from_dusart tail hn,?_⟩
  intro y r gy yn r1 rr
  by_cases high : 7713133853 < ((n:ℝ)-y)/r
  · exact inner_density_at_endpoints tail hn gy yn r1 (Or.inl rr) (Or.inr high)
  apply wide_inner_density hn _ yn r1 (Or.inl rr)
  have rp : 0<r := by linarith
  have N : (100000000000000000:ℝ) ≤ n := calc
    _ ≤ (2.7:ℝ)^50 := by norm_num
    _ ≤ Real.exp 1^(50:ℕ) := by gcongr; linarith [Real.exp_one_gt_d9]
    _ = Real.exp 50 := by simp [← Real.exp_nat_mul]
    _ ≤ _ := (Real.le_log_iff_exp_le (by exact_mod_cast (show 0<n by omega))).mp regime
  let G := paperWidth n
  have gp : 0<G := (paperWidth_bounds hn).1
  have huge : (8*7713133853:ℝ) ≤ G := by
    have margin := paperWidth_sqrt_margin hn
    change 4*(n:ℝ) ≤ G*Real.sqrt G at margin
    by_contra! small
    have sqr : Real.sqrt G ≤ 250000 := Real.sqrt_le_iff.mpr ⟨by norm_num,by linarith⟩
    have cap := mul_le_mul small.le sqr (Real.sqrt_nonneg _) (by norm_num)
    linarith
  have H := mul_le_mul_of_nonneg_left huge rp.le
  have R := (le_div_iff₀ gp).mp rr
  have A := (div_le_iff₀ rp).mp (le_of_not_gt high)
  nlinarith only [A,H,R]

end OMA.R_Erdos402_erdos_402_variants_equality_R1_H2_R1.Analytic

namespace OMA.R_Erdos402_erdos_402_variants_equality_R1_H2_R1.Analytic

theorem prime_density_of_integer_bounds :
    let primesBetween (x y : ℝ) := Nat.primesLE ⌊y⌋₊ \ Nat.primesLE ⌊x⌋₊
    let PrimeDensity (n : ℕ) (G θ : ℝ) : Prop :=
      (θ*G / Real.log n ≤ (primesBetween (2*n-2*G) (2*n-G)).card) ∧
      (∀ y r : ℝ, G ≤ y → y ≤ n → 1 ≤ r → r ≤ n/G →
        θ*y / (r*Real.log n) ≤ (primesBetween ((n-y)/r) (n/r)).card)
    let paperWidth (n : ℕ) : ℝ :=
      if Real.log n < 50 then n/(5*Real.log n^2)
      else if Real.log n < 2000 then n/(30*Real.log n) else 40*n/Real.log n^2
    let paperDensity (n : ℕ) : ℝ := if Real.log n < 50 then 1/3 else 1/2
    let DusartThetaRow : Prop := ∀ x : ℝ, 7713133853 < x →
      |Chebyshev.theta x - x| < (1/100 : ℝ)*x/(Real.log x)^2
    let FiniteThetaIntegers : Prop :=
      (∀ k : ℕ, k ∈ Finset.Icc 400000000 7713133853 → (k:ℝ)-Chebyshev.theta k ≤ 1.95*Real.sqrt k) ∧
      (∀ k : ℕ, k ∈ Finset.Icc 50000000 7713133853 → Chebyshev.theta k ≤ (k:ℝ))
    FiniteThetaIntegers →
      DusartThetaRow →
      ∀ {n : ℕ},
      2220000000000<n →
      PrimeDensity n (paperWidth n) (paperDensity n) := by
  intro primesBetween PrimeDensity paperWidth paperDensity DusartThetaRow FiniteThetaIntegers finite tail n hn
  refine ⟨outer_density_from_dusart tail hn,?_⟩
  intro y r gy yn r1 rr
  by_cases wide : 7*(n:ℝ) ≤ 8*y
  · exact wide_inner_density hn wide yn r1 (Or.inl rr)
  let x := (n:ℝ)/r
  let a := ((n:ℝ)-y)/r
  have rp : 0<r := by linarith
  have prod : x*r=n := div_mul_cancel₀ _ rp.ne'
  have prodA : a*r=(n:ℝ)-y := div_mul_cancel₀ _ rp.ne'
  have gp := (paperWidth_bounds hn).1
  have gx : paperWidth n ≤ x := by
    apply le_of_mul_le_mul_right (a := r) _ rp
    simpa only [prod,mul_comm (paperWidth n) r] using (le_div_iff₀ gp).mp rr
  have big : 400000000 ≤ x := by
    have N : (2220000000000:ℝ)<n := by exact_mod_cast hn
    by_contra! small
    have cap := gx.trans small.le
    have root : Real.sqrt (paperWidth n) ≤ 20000 := Real.sqrt_le_iff.mpr ⟨by norm_num,by linarith⟩
    have area := mul_le_mul cap root (Real.sqrt_nonneg _) (by norm_num)
    linarith [paperWidth_sqrt_margin hn]
  have aBig : 50000000 ≤ a := by
    have bound : x ≤ 8*a := by
      apply le_of_mul_le_mul_right (a := r) _ rp
      nlinarith only [prod,prodA,le_of_not_ge wide]
    linarith
  apply inner_density_of_local_theta tail hn gy yn r1 (Or.inl rr)
  · intro small
    change x≤7713133853 at small
    change x-Chebyshev.theta x ≤ 2*Real.sqrt x
    have xf := Nat.floor_le (show 0≤x by linarith)
    have mem : ⌊x⌋₊ ∈ Finset.Icc 400000000 7713133853 := Finset.mem_Icc.mpr
      ⟨Nat.le_floor (by exact_mod_cast big),by exact_mod_cast xf.trans small⟩
    have estimate := finite.1 _ mem
    have sr := Real.sqrt_le_sqrt xf
    have seed : 20 ≤ Real.sqrt x := (Real.le_sqrt (by norm_num) (by linarith)).mpr (by linarith)
    rw [Chebyshev.theta_eq_theta_coe_floor x]
    linarith [Nat.lt_floor_add_one x]
  · intro small
    change a≤7713133853 at small
    have af := Nat.floor_le (show 0≤a by linarith)
    have mem : ⌊a⌋₊ ∈ Finset.Icc 50000000 7713133853 := Finset.mem_Icc.mpr
      ⟨Nat.le_floor (by exact_mod_cast aBig),by exact_mod_cast af.trans small⟩
    change Chebyshev.theta a ≤ a
    rw [Chebyshev.theta_eq_theta_coe_floor a]
    exact (finite.2 _ mem).trans af

/-- Above 10^15 the two integer tables are unnecessary even in the first
logarithmic regime. -/
theorem prime_density_above_quadrillion :
    let primesBetween (x y : ℝ) := Nat.primesLE ⌊y⌋₊ \ Nat.primesLE ⌊x⌋₊
    let PrimeDensity (n : ℕ) (G θ : ℝ) : Prop :=
      (θ*G / Real.log n ≤ (primesBetween (2*n-2*G) (2*n-G)).card) ∧
      (∀ y r : ℝ, G ≤ y → y ≤ n → 1 ≤ r → r ≤ n/G →
        θ*y / (r*Real.log n) ≤ (primesBetween ((n-y)/r) (n/r)).card)
    let paperWidth (n : ℕ) : ℝ :=
      if Real.log n < 50 then n/(5*Real.log n^2)
      else if Real.log n < 2000 then n/(30*Real.log n) else 40*n/Real.log n^2
    let paperDensity (n : ℕ) : ℝ := if Real.log n < 50 then 1/3 else 1/2
    let DusartThetaRow : Prop := ∀ x : ℝ, 7713133853 < x →
      |Chebyshev.theta x - x| < (1/100 : ℝ)*x/(Real.log x)^2
    DusartThetaRow →
      ∀ {n : ℕ},
      10^15 ≤ n →
      PrimeDensity n (paperWidth n) (paperDensity n) := by
  intro primesBetween PrimeDensity paperWidth paperDensity DusartThetaRow tail n huge
  have hn : 2220000000000 < n := by norm_num at huge; omega
  by_cases high : 50 ≤ Real.log n
  · exact prime_density_medium_and_high tail hn high
  refine ⟨outer_density_from_dusart tail hn,?_⟩
  intro y r gy yn r1 rr
  have rp : 0<r := by linarith
  by_cases above : 7713133853 < ((n:ℝ)-y)/r
  · exact inner_density_at_endpoints tail hn gy yn r1 (Or.inl rr) (Or.inr above)
  apply wide_inner_density hn _ yn r1 (Or.inl rr)
  have large : (1000000000000000:ℝ) ≤ n := by exact_mod_cast huge
  have logn := log_gt_28_of_large hn
  have HH : Real.log n ≤ 50 := (lt_of_not_ge high).le
  have sq := pow_le_pow_left₀ (by linarith : 0≤Real.log n) HH 2
  have G : (8*7713133853:ℝ) ≤ paperWidth n := by
    simp only [paperWidth,if_pos (lt_of_not_ge high)]
    rw [le_div_iff₀ (by positivity)]
    linarith
  have h := (le_div_iff₀ (paperWidth_bounds hn).1).mp rr
  have b := (div_le_iff₀ rp).mp (le_of_not_gt above)
  nlinarith only [b,h,mul_le_mul_of_nonneg_left G rp.le]

end OMA.R_Erdos402_erdos_402_variants_equality_R1_H2_R1.Analytic

namespace OMA.R_Erdos402_erdos_402_variants_equality_R1_H2_R1.Analytic

/-- For n above the initial range, even the left endpoint of every slot used
up to the fourth root of D is above the threshold for Dusart's theta estimate. -/
theorem large_family_lower_from_dusart :
    let BoundedFamily (A : Finset ℕ) (n : ℕ) : Prop :=
      A.card = n ∧ 0 ∉ A ∧ A.gcd id = 1 ∧
      (∀ x ∈ A, ∀ q : ℕ, q.Prime → q ∣ x → 2*q ≤ n) ∧
      (∀ x ∈ A, ∀ y ∈ A, x ≤ x.gcd y * n)
    let slotMultipliers (A : Finset ℕ) (p a : ℕ) : Finset ℕ :=
      (A.image (· / a)).filter (fun d => a*d ∈ A ∧ (p-a)*d ∈ A)
    let slotExcess (A : Finset ℕ) (n p : ℕ) : ℕ :=
      ∑ a ∈ Finset.Ioc (p/2) n, ((slotMultipliers A p a).card-1)
    let primeWindow (n : ℕ) (G : ℝ) : Finset ℕ :=
      (Finset.Ioc n (2*n)).filter (fun p : ℕ =>
        p.Prime ∧ 2*(n:ℝ)-2*G ≤ p ∧ (p:ℝ) ≤ 2*n-G)
    let SlotRepeat (A : Finset ℕ) (n : ℕ) (G : ℝ) :=
      {z : ℕ × ℕ × ℕ × ℕ // z.1 ∈ primeWindow n G ∧ z.2.1 ∈ Finset.Ioc (z.1/2) n ∧
        z.2.2.1 ∈ slotMultipliers A z.1 z.2.1 ∧ z.2.2.2 ∈ slotMultipliers A z.1 z.2.1 ∧
        z.2.2.1 < z.2.2.2}
    let repeatHeight (z : ℕ × ℕ × ℕ × ℕ) := z.2.2.2 / z.2.2.1.gcd z.2.2.2
    let windowMass (n : ℕ) (G : ℝ) : ℕ :=
      ∑ p ∈ primeWindow n G, (2*n-p)
    let totalExcess (A : Finset ℕ) (n : ℕ) (G : ℝ) : ℕ :=
      ∑ p ∈ primeWindow n G, slotExcess A n p
    let paperWidth (n : ℕ) : ℝ :=
      if Real.log n < 50 then n/(5*Real.log n^2)
      else if Real.log n < 2000 then n/(30*Real.log n) else 40*n/Real.log n^2
    let paperDensity (n : ℕ) : ℝ := if Real.log n < 50 then 1/3 else 1/2
    let DusartThetaRow : Prop := ∀ x : ℝ, 7713133853 < x →
      |Chebyshev.theta x - x| < (1/100 : ℝ)*x/(Real.log x)^2
    ∀ {A n},
      BoundedFamily A n →
      200000000000000 < n →
      DusartThetaRow →
      ∀ (w : SlotRepeat A n (paperWidth n)),
      paperDensity n/(8*Real.log n)*((windowMass n (paperWidth n):ℝ)*Real.log (repeatHeight w.val))
            ≤ totalExcess A n (paperWidth n) := by
  intro BoundedFamily slotMultipliers slotExcess primeWindow SlotRepeat repeatHeight windowMass totalExcess paperWidth paperDensity DusartThetaRow A n F big tail w
  have hn : 2220000000000 < n := by omega
  let K := ((repeatHeight w.val):ℝ)^((4:ℝ)⁻¹)
  have K0 : 0 ≤ K := Real.rpow_nonneg (Nat.cast_nonneg _) _
  have K4 : K^4 = (repeatHeight w.val) := Real.rpow_inv_natCast_pow (Nat.cast_nonneg _) (by decide : 4 ≠ 0)
  obtain ⟨gp,width,_⟩ := paperWidth_bounds hn
  have theta : 1/4 ≤ paperDensity n := by unfold paperDensity; split <;> norm_num
  apply lower_of_cofactor_counts F hn gp width (sqrt_le_paperWidth hn) theta K0 w K4.ge
  intro p hp r hr rK
  obtain ⟨hw,_,pl,pu⟩ := Finset.mem_filter.mp hp
  have np : (n:ℝ) < p := by exact_mod_cast (Finset.mem_Ioc.mp hw).1
  have r1 : (1:ℝ) ≤ r := by exact_mod_cast hr
  have rp : 0 < (r:ℝ) := by positivity
  have r4 : (r:ℝ)^4 ≤ n := calc
    _ ≤ K^4 := pow_le_pow_left₀ (Nat.cast_nonneg _) rK 4
    _ = _ := K4
    _ ≤ _ := by exact_mod_cast (repeat_height_bounds F w).2
  let x := (n:ℝ)/r
  have prod : x*r = n := div_mul_cancel₀ _ rp.ne'
  have cube : (r:ℝ)^3 ≤ x := by
    apply le_of_mul_le_mul_right (a := (r:ℝ)) _ rp
    nlinarith only [r4,prod]
  have left : 7713133853 < ((p:ℝ)-n)/r := by
    by_contra! bad
    have bound := (div_le_iff₀ rp).mp bad
    have xSmall : x ≤ 2*7713133853 := by
      apply le_of_mul_le_mul_right (a := (r:ℝ)) _ rp
      nlinarith only [pl,width,bound,prod]
    have rSmall : (r:ℝ) ≤ 2500 := by
      by_contra! badR
      have : (2500:ℝ)^3 < (r:ℝ)^3 := by gcongr
      linarith
    have nSmall := mul_le_mul xSmall rSmall rp.le (by norm_num)
    rw [prod] at nSmall
    have huge : (200000000000000:ℝ) < n := by exact_mod_cast big
    linarith
  have eq : (n:ℝ)-(2*n-p)=p-n := by ring
  rw [← eq] at left
  have h := inner_density_at_endpoints tail hn (y := 2*(n:ℝ)-p)
    (by linarith) (by linarith) r1 (Or.inr r4) (Or.inr left)
  rwa [eq] at h

/-- After the explicit theta bounds, only the global Section 5 sieve estimate is needed. -/
theorem H2_of_theta_and_sieve :
    let BoundedFamily (A : Finset ℕ) (n : ℕ) : Prop :=
      A.card = n ∧ 0 ∉ A ∧ A.gcd id = 1 ∧
      (∀ x ∈ A, ∀ q : ℕ, q.Prime → q ∣ x → 2*q ≤ n) ∧
      (∀ x ∈ A, ∀ y ∈ A, x ≤ x.gcd y * n)
    let slotMultipliers (A : Finset ℕ) (p a : ℕ) : Finset ℕ :=
      (A.image (· / a)).filter (fun d => a*d ∈ A ∧ (p-a)*d ∈ A)
    let primeWindow (n : ℕ) (G : ℝ) : Finset ℕ :=
      (Finset.Ioc n (2*n)).filter (fun p : ℕ =>
        p.Prime ∧ 2*(n:ℝ)-2*G ≤ p ∧ (p:ℝ) ≤ 2*n-G)
    let SlotRepeat (A : Finset ℕ) (n : ℕ) (G : ℝ) :=
      {z : ℕ × ℕ × ℕ × ℕ // z.1 ∈ primeWindow n G ∧ z.2.1 ∈ Finset.Ioc (z.1/2) n ∧
        z.2.2.1 ∈ slotMultipliers A z.1 z.2.1 ∧ z.2.2.2 ∈ slotMultipliers A z.1 z.2.1 ∧
        z.2.2.1 < z.2.2.2}
    let repeatHeight (z : ℕ × ℕ × ℕ × ℕ) := z.2.2.2 / z.2.2.1.gcd z.2.2.2
    let divisorPairs (n D m : ℕ) : Finset (ℕ × ℕ) :=
      ((Finset.Icc 2 D) ×ˢ (Finset.Icc 2 D)).filter
        (fun z => z.1 < z.2 ∧ z.1*z.2 ∣ m ∧ m*z.2 ≤ n*z.1)
    let windowMass (n : ℕ) (G : ℝ) : ℕ :=
      ∑ p ∈ primeWindow n G, (2*n-p)
    let divisorMajorant (n D : ℕ) (G : ℝ) : ℕ :=
      ∑ p ∈ primeWindow n G, ∑ a ∈ Finset.Ioc (p/2) n,
        let u := (divisorPairs n D a).card
        let v := (divisorPairs n D (p-a)).card
        u + v + u*v
    let paperWidth (n : ℕ) : ℝ :=
      if Real.log n < 50 then n/(5*Real.log n^2)
      else if Real.log n < 2000 then n/(30*Real.log n) else 40*n/Real.log n^2
    let paperUpperCoefficient (n : ℕ) : ℝ :=
      if Real.log n < 50 then (3.6/10)/Real.log n^2
      else if Real.log n < 2000 then (3.72/60)/Real.log n
      else (20*2.9)/Real.log n^2
    let DusartThetaRow : Prop := ∀ x : ℝ, 7713133853 < x →
      |Chebyshev.theta x - x| < (1/100 : ℝ)*x/(Real.log x)^2
    let FiniteThetaBounds : Prop :=
      (∀ x : ℝ, 1427 ≤ x → x ≤ 7713133853 → x-Chebyshev.theta x ≤ 2*Real.sqrt x) ∧
      (∀ x : ℝ, 1 ≤ x → x ≤ 7713133853 → Chebyshev.theta x ≤ x)
    FiniteThetaBounds →
      DusartThetaRow →
      (∀ {n A}, 2220000600000 < n → BoundedFamily A n →
      ∀ w : SlotRepeat A n (paperWidth n), (∀ z : SlotRepeat A n (paperWidth n), (repeatHeight z.val) ≤ (repeatHeight w.val)) →
        (divisorMajorant n (repeatHeight w.val) (paperWidth n):ℝ) ≤
          paperUpperCoefficient n * ((windowMass n (paperWidth n):ℝ)*Real.log (repeatHeight w.val))) →
      OMA.R_Erdos402_erdos_402_variants_equality_R1.H2 := by
  intro BoundedFamily slotMultipliers primeWindow SlotRepeat repeatHeight divisorPairs windowMass divisorMajorant paperWidth paperUpperCoefficient DusartThetaRow FiniteThetaBounds finite tail upper
  apply H2_of_remaining_estimates (fun _ hn => paper_prime_density_of_theta finite tail (by omega)) _ upper
  exact fun big F w _ _ => large_family_lower_from_dusart F big tail w

end OMA.R_Erdos402_erdos_402_variants_equality_R1_H2_R1.Analytic

namespace OMA.R_Erdos402_erdos_402_variants_equality_R1_H2_R1.Analytic

/-- The terminal gap is limited by the sloping lower edge of the divisor strip. -/
theorem divisor_gap_le_triangle :
    let divisorPairs (n D m : ℕ) : Finset (ℕ × ℕ) :=
      ((Finset.Icc 2 D) ×ˢ (Finset.Icc 2 D)).filter
        (fun z => z.1 < z.2 ∧ z.1*z.2 ∣ m ∧ m*z.2 ≤ n*z.1)
    ∀ {n W D m x y l : ℕ},
      W<n →
      m ∈ Finset.Icc (n-W) n →
      (x,y) ∈ divisorPairs n D m →
      m=l*x*y →
      y-x ≤ (l*y^2-(n-W))/(l*y) := by
  intro divisorPairs n W D m x y l short hm hxy eq
  obtain ⟨lo,_⟩ := Finset.mem_Icc.mp hm
  obtain ⟨ij,lt,_,_⟩ := Finset.mem_filter.mp hxy
  change x<y at lt
  have yp : 0<y := by omega
  have lp : 0<l := by
    by_contra! h
    have z : l=0 := by omega
    simp [z] at eq
    omega
  have add : (y-x)*(l*y)+m=l*y^2 := by
    rw [eq]
    calc
      _ = (y-x+x)*(l*y) := by ring
      _ = _ := by rw [Nat.sub_add_cancel lt.le]; ring
  exact (Nat.le_div_iff_mul_le (by positivity : 0<l*y)).mpr (by omega)

/-- Keep the sloping edge m=λy(y−h)≥n−W when counting divisor gaps;
the available number of gaps decreases towards the lower cofactor endpoint. -/
theorem linear_divisor_triangle :
    let divisorPairs (n D m : ℕ) : Finset (ℕ × ℕ) :=
      ((Finset.Icc 2 D) ×ˢ (Finset.Icc 2 D)).filter
        (fun z => z.1 < z.2 ∧ z.1*z.2 ∣ m ∧ m*z.2 ≤ n*z.1)
    ∀ {n W D : ℕ},
      W<n →
      (∑ m ∈ Finset.Icc (n-W) n, (divisorPairs n D m).card) ≤
            ∑ y ∈ Finset.Icc 2 D, ∑ l ∈ Finset.Ioc ((n-W)/y^2) (n/y^2),
              (l*y^2-(n-W))/(l*y) := by
  intro divisorPairs n W D short
  let accept (y l h : ℕ) := h ≤ (l*y^2-(n-W))/(l*y)
  have survives (m x y l : ℕ) (hm : m ∈ Finset.Icc (n-W) n) (hxy : (x,y) ∈ divisorPairs n D m)
      (eq : m=l*x*y) : accept y l (y-x) := by
    exact divisor_gap_le_triangle short hm hxy eq
  apply (sum_divisorPairs_le_gap_counts short _ (by rfl) accept survives).trans
  apply Finset.sum_le_sum
  intro y hy
  apply Finset.sum_le_sum
  intro l hl
  have sub : ((Finset.Icc 1 (W*y/n)).filter (accept y l)) ⊆ Finset.Icc 1 ((l*y^2-(n-W))/(l*y)) := by
    intro h hh
    obtain ⟨ih,top⟩ := Finset.mem_filter.mp hh
    exact Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp ih).1,top⟩
  simpa [Nat.card_Icc] using Finset.card_le_card sub

/-- The sum of heights of a truncated arithmetic staircase is at most its
triangular area plus one boundary rectangle (in units of the stride). -/
theorem sampled_triangle_area {b t : ℕ} {B W d : ℝ} (dp : 0≤d) (wp : 0≤W)
    (bound : (t:ℝ)*d ≤ B+W) :
    2*d*(∑ l ∈ Finset.Ioc b t, ((l:ℝ)*d-B)) ≤ W^2 + 2*d*W := by
  let k := t-b
  have eq : (∑ l ∈ Finset.Ioc b t, ((l:ℝ)*d-B)) =
      ∑ j ∈ Finset.range k, (((t:ℝ)-j)*d-B) := by
    apply Finset.sum_bij (s := Finset.Ioc b t) (t := Finset.range k)
      (f := fun l => ((l:ℝ)*d-B)) (g := fun j => ((t:ℝ)-j)*d-B) (fun l _ => t-l)
    · intro l hl
      obtain ⟨bl,lt⟩ := Finset.mem_Ioc.mp hl
      exact Finset.mem_range.mpr (by dsimp [k]; omega)
    · intro l hl v hv h
      have := (Finset.mem_Ioc.mp hl).2
      have := (Finset.mem_Ioc.mp hv).2
      omega
    · intro j hj
      have J := Finset.mem_range.mp hj
      change j<t-b at J
      have jt := (Nat.lt_sub_iff_add_lt.mp J)
      have jt' : j ≤ t := j.le_add_right b |>.trans jt.le
      exact ⟨t-j, Finset.mem_Ioc.mpr ⟨Nat.lt_sub_iff_add_lt.mpr (by simpa [Nat.add_comm] using jt),
        Nat.sub_le _ _⟩, Nat.sub_sub_self jt'⟩
    · intro l hl
      rw [Nat.cast_sub (Finset.mem_Ioc.mp hl).2]
      ring
  rw [eq]
  have sub : (∑ j ∈ Finset.range k, (((t:ℝ)-j)*d-B)) ≤
      ∑ j ∈ Finset.range k, ((W:ℝ)-d*j) := by
    apply Finset.sum_le_sum
    intro j hj
    nlinarith only [bound]
  apply (mul_le_mul_of_nonneg_left sub (by positivity : (0:ℝ)≤2*d)).trans
  rw [Finset.sum_sub_distrib,← Finset.mul_sum]
  simp only [Finset.sum_const,Finset.card_range,nsmul_eq_mul]
  cases h : k with
  | zero => simp; positivity
  | succ u =>
    have series := Finset.sum_range_id_mul_two (u+1)
    have series' : (∑ j ∈ Finset.range (u+1), (j:ℝ))*2 = ((u:ℝ)+1)*u := by
      have S : (∑ j ∈ Finset.range (u+1), j)*2=(u+1)*u := by simpa using series
      simpa only [Nat.cast_mul,Nat.cast_sum,Nat.cast_ofNat,Nat.cast_add,Nat.cast_one] using
        congrArg (fun v : ℕ => (v:ℝ)) S
    push_cast
    nlinarith only [congrArg (fun z : ℝ => (d:ℝ)^2*z) series',
      sq_nonneg ((W:ℝ)-d*u),mul_nonneg (sq_nonneg (d:ℝ)) (Nat.cast_nonneg u)]

theorem cofactor_triangle_area {n W d : ℕ} (wn : W ≤ n) (_dp : 0<d) :
    2*(d:ℝ)*(∑ l ∈ Finset.Ioc ((n-W)/d) (n/d), (((l*d:ℕ):ℝ)-(n-W:ℕ))) ≤
      (W:ℝ)^2 + 2*d*W := by
  have bound : ((n/d:ℕ):ℝ)*d ≤ n := by exact_mod_cast Nat.div_mul_le_self n d
  have h := sampled_triangle_area (b := (n-W)/d) (t := n/d) (B := ((n-W:ℕ):ℝ))
    (Nat.cast_nonneg d) (Nat.cast_nonneg W) (by rw [Nat.cast_sub wn]; linarith)
  simpa only [Nat.cast_mul] using h

end OMA.R_Erdos402_erdos_402_variants_equality_R1_H2_R1.Analytic

namespace OMA.R_Erdos402_erdos_402_variants_equality_R1_H2_R1.Analytic

/-- Quantitative bound for all cofactors at a fixed larger divisor y. The
first summand gives the harmonic sum, the second is the endpoint error. -/
theorem linear_at_divisor {n W y : ℕ} (short : W<n) (yp : 0<y) :
    (∑ l ∈ Finset.Ioc ((n-W)/y^2) (n/y^2), (((l*y^2-(n-W))/(l*y):ℕ):ℝ)) ≤
      (W:ℝ)^2/(2*(n-W:ℕ)*y) + (W:ℝ)*y/(n-W:ℕ) := by
  let I := Finset.Ioc ((n-W)/y^2) (n/y^2)
  let b := ((n-W:ℕ):ℝ)
  have bp : 0<b := by dsimp [b]; exact_mod_cast Nat.sub_pos_of_lt short
  have Y : 0<(y:ℝ) := by exact_mod_cast yp
  have d0 : 0<y^2 := by positivity
  let f (l : ℕ) := (l:ℝ)*y^2-b
  have point (l : ℕ) (hl : l∈I) : (((l*y^2-(n-W))/(l*y):ℕ):ℝ) ≤ (y/b)*f l := by
    have low := (Nat.div_lt_iff_lt_mul d0).mp (Finset.mem_Ioc.mp hl).1
    have lp : 0<l := (Nat.zero_le _).trans_lt (Finset.mem_Ioc.mp hl).1
    have lo : b ≤ (l:ℝ)*y^2 := by dsimp [b]; exact_mod_cast low.le
    calc
      _ ≤ ((l*y^2-(n-W):ℕ):ℝ)/(l*y:ℕ) := Nat.cast_div_le
      _ = f l/((l:ℝ)*y) := by simp only [Nat.cast_sub low.le,Nat.cast_mul,Nat.cast_pow,f,b]
      _ ≤ _ := by
        rw [div_le_iff₀ (by positivity),div_mul_eq_mul_div,div_mul_eq_mul_div,le_div_iff₀ bp]
        have pos : 0≤f l := sub_nonneg.mpr lo
        nlinarith only [mul_le_mul_of_nonneg_left lo pos]
  have h := Finset.sum_le_sum point
  rw [← Finset.mul_sum] at h
  have area := cofactor_triangle_area (d := y^2) short.le d0
  simp only [Nat.cast_mul,Nat.cast_pow] at area
  change 2*(y:ℝ)^2*(∑ l ∈ I, f l) ≤ (W:ℝ)^2+2*y^2*W at area
  apply h.trans
  change (y:ℝ)/b*(∑ l ∈ I, f l) ≤ (W:ℝ)^2/(2*b*y)+W*y/b
  field_simp [bp.ne',Y.ne']
  linarith only [area]

/-- Explicit first-moment estimate, valid for every D≥1. The error term
is most effective below the square-root scale in the Section 5 split. -/
theorem linear_divisor_log_bound :
    let divisorPairs (n D m : ℕ) : Finset (ℕ × ℕ) :=
      ((Finset.Icc 2 D) ×ˢ (Finset.Icc 2 D)).filter
        (fun z => z.1 < z.2 ∧ z.1*z.2 ∣ m ∧ m*z.2 ≤ n*z.1)
    ∀ {n W D : ℕ},
      W<n →
      0<D →
      ((∑ m ∈ Finset.Icc (n-W) n, (divisorPairs n D m).card):ℝ) ≤
            ((W:ℝ)^2*Real.log D + W*D*(D+1))/(2*(n-W:ℕ)) := by
  intro divisorPairs n W D short dp
  let J := Finset.Icc 2 D
  let b := ((n-W:ℕ):ℝ)
  have bp : 0<b := by dsimp [b]; exact_mod_cast Nat.sub_pos_of_lt short
  have recip : (∑ y ∈ J, (y:ℝ)⁻¹) ≤ Real.log D := by
    have h := harmonic_le_one_add_log D
    rw [harmonic_eq_sum_Icc] at h
    push_cast at h
    rw [← Finset.sum_erase_add _ _ (Finset.left_mem_Icc.mpr dp),Finset.Icc_erase_left] at h
    have eq : Finset.Ioc 1 D = J := by ext a; simp [J]; omega
    rw [eq] at h
    norm_num at h
    linarith
  have sumY : 2*(∑ y ∈ J, (y:ℝ)) ≤ (D:ℝ)*(D+1) := by
    have sub : J ⊆ Finset.range (D+1) := fun y hy => Finset.mem_range.mpr (by have := (Finset.mem_Icc.mp hy).2; omega)
    have hs : (∑ y ∈ J, y) ≤ ∑ y ∈ Finset.range (D+1), y := Finset.sum_le_sum_of_subset sub
    have st := Finset.sum_range_id_mul_two (D+1)
    have nn : 2*(∑ y ∈ J, y) ≤ D*(D+1) := by
      rw [Nat.mul_comm 2,Nat.mul_comm D,← Nat.add_sub_cancel D 1]
      simpa using (Nat.mul_le_mul_right 2 hs).trans_eq st
    simpa only [Nat.cast_mul,Nat.cast_ofNat,Nat.cast_sum,Nat.cast_add,Nat.cast_one] using
      (Nat.cast_le (α := ℝ)).mpr nn
  have start := (Nat.cast_le (α := ℝ)).mpr (linear_divisor_triangle (D := D) short)
  push_cast at start
  apply start.trans
  calc
    _ ≤ ∑ y ∈ J, ((W:ℝ)^2/(2*b)*(y:ℝ)⁻¹ + W/b*y) := by
      apply Finset.sum_le_sum
      intro y hy
      have yp : 0<y := (by have := (Finset.mem_Icc.mp hy).1; omega)
      simpa only [b, div_mul_eq_div_div,div_eq_mul_inv, mul_assoc,mul_comm,mul_left_comm, mul_inv_rev] using
        linear_at_divisor (n := n) short yp
    _ ≤ _ := by
      rw [Finset.sum_add_distrib,← Finset.mul_sum,← Finset.mul_sum]
      change _ ≤ ((W:ℝ)^2*Real.log D+W*D*(D+1))/(2*b)
      field_simp [bp.ne']
      simp only [one_div] at *
      nlinarith only [mul_le_mul_of_nonneg_left recip (sq_nonneg (W:ℝ)),
        mul_le_mul_of_nonneg_left sumY (Nat.cast_nonneg W : (0:ℝ)≤W)]

end OMA.R_Erdos402_erdos_402_variants_equality_R1_H2_R1.Analytic

namespace OMA.R_Erdos402_erdos_402_variants_equality_R1_H2_R1.Analytic

/-- At any cofactor represented in the triangle sum, the first possible
nonzero gap forces y≥n/W. The strict inequality handles an integral endpoint. -/
theorem triangle_zero_below_cutoff {n W y l : ℕ} (short : W<n)
    (yp : 0<y) (cap : l*y^2 ≤ n) (small : W*y<n) : (l*y^2-(n-W))/(l*y)=0 := by
  by_cases zero : l=0
  · simp [zero]
  have lp : 0<l := Nat.pos_of_ne_zero zero
  apply Nat.div_eq_of_lt
  by_contra! bad
  have step : l*y ≤ W := by omega
  have add : (y-1)*W+W = y*W := by calc
    _ = (y-1+1)*W := by ring
    _ = _ := by rw [Nat.sub_add_cancel yp]
  have id : l*y^2 = l*y*(y-1)+l*y := by
    calc
      _ = l*y*(y-1+1) := by rw [Nat.sub_add_cancel yp]; ring
      _ = _ := by ring
  have rest : l*y*(y-1) ≤ W*(y-1) := Nat.mul_le_mul_right _ step
  have pos : 0<l*y := by positivity
  rw [Nat.mul_comm (y-1) W] at add
  rw [Nat.mul_comm y W] at add
  omega

/-- Integral comparison for the endpoint errors after reversing the cofactor
sum. Rationalizing consecutive square roots also covers the first term. -/
theorem inverse_sqrt_sum (t : ℕ) :
    (∑ l ∈ Finset.Icc 1 t, (Real.sqrt (l:ℝ))⁻¹) ≤ 2*Real.sqrt t := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [Finset.sum_Icc_succ_top (by omega)]
    have rt := Real.sqrt_nonneg (t:ℝ)
    have rp : 0<Real.sqrt ((t:ℝ)+1) := Real.sqrt_pos.mpr (by positivity)
    have up := Real.sqrt_le_sqrt (show (t:ℝ)≤t+1 by linarith)
    have t2 := Real.sq_sqrt (Nat.cast_nonneg t : 0≤(t:ℝ))
    have u2 := Real.sq_sqrt (by positivity : 0≤(t:ℝ)+1)
    have step : (Real.sqrt ((t:ℝ)+1))⁻¹ ≤ 2*(Real.sqrt ((t:ℝ)+1)-Real.sqrt t) := by
      rw [inv_eq_one_div,div_le_iff₀ rp]
      nlinarith only [u2,t2,sq_nonneg (Real.sqrt ((t:ℝ)+1)-Real.sqrt t)]
    push_cast
    linarith

end OMA.R_Erdos402_erdos_402_variants_equality_R1_H2_R1.Analytic

namespace OMA.R_Erdos402_erdos_402_variants_equality_R1_H2_R1.Analytic

/-- For fixed λ, count large divisors y by the thin square-root interval
instead of allowing an endpoint error for every y. -/
theorem linear_at_cofactor {n W l : ℕ} (short : W<n) (lp : 0<l) :
    let u := Real.sqrt ((n-W:ℕ)/ (l:ℝ))
    let v := Real.sqrt ((n:ℝ)/l)
    (∑ y ∈ Finset.Ioc ⌊u⌋₊ ⌊v⌋₊, (((l*y^2-(n-W))/(l*y):ℕ):ℝ)) ≤
      (W:ℝ)^2/(4*(n-W:ℕ)*l) + W/Real.sqrt ((n-W:ℕ)*(l:ℝ)) := by
  intro u v
  let b := ((n-W:ℕ):ℝ)
  have bp : 0<b := by dsimp [b]; exact_mod_cast Nat.sub_pos_of_lt short
  have L : 0<(l:ℝ) := by exact_mod_cast lp
  have N : 0<(n:ℝ) := by exact_mod_cast (show 0<n by omega)
  have up : 0<u := Real.sqrt_pos.mpr (div_pos bp L)
  have vp : 0<v := Real.sqrt_pos.mpr (div_pos N L)
  have us : u^2 = b/l := Real.sq_sqrt (div_nonneg bp.le L.le)
  have vs : v^2 = (n:ℝ)/l := Real.sq_sqrt (div_nonneg N.le L.le)
  have bu : u^2*l=b := (eq_div_iff L.ne').mp us
  have nv : v^2*l=n := (eq_div_iff L.ne').mp vs
  have uv : u≤v := Real.sqrt_le_sqrt (div_le_div_of_nonneg_right (by
    exact_mod_cast Nat.sub_le n W) L.le)
  have add : b+W=n := by dsimp [b]; rw [Nat.cast_sub short.le]; ring
  let I := Finset.Ioc ⌊u⌋₊ ⌊v⌋₊
  have point (y : ℕ) (hy : y∈I) : (((l*y^2-(n-W))/(l*y):ℕ):ℝ) ≤ 2*((y:ℝ)-u) := by
    have uy : u<(y:ℝ) := Nat.lt_of_floor_lt (Finset.mem_Ioc.mp hy).1
    have Y : 0<(y:ℝ) := up.trans uy
    have cut : b ≤ (l:ℝ)*y^2 := by nlinarith only [bu,mul_le_mul_of_nonneg_right (sq_le_sq₀ up.le Y.le |>.mpr uy.le) L.le]
    have ni : n-W ≤ l*y^2 := by dsimp [b] at cut; exact_mod_cast cut
    calc
      _ ≤ ((l*y^2-(n-W):ℕ):ℝ)/(l*y:ℕ) := Nat.cast_div_le
      _ ≤ _ := by
        rw [Nat.cast_sub ni,Nat.cast_mul,Nat.cast_pow,Nat.cast_mul,div_le_iff₀ (mul_pos L Y)]
        change (l:ℝ)*y^2-b ≤ _
        nlinarith only [bu,mul_nonneg L.le (sq_nonneg ((y:ℝ)-u))]
  have sum := Finset.sum_le_sum point
  rw [← Finset.mul_sum] at sum
  have area := sampled_triangle_area (b := ⌊u⌋₊) (t := ⌊v⌋₊) (B := u) (W := v-u)
    (d := 1) (by norm_num) (sub_nonneg.mpr uv) (by linarith [Nat.floor_le vp.le])
  simp only [mul_one] at area
  have mass := sum.trans area
  have root : Real.sqrt (b*l)=u*l := by
    apply (sq_eq_sq₀ (Real.sqrt_nonneg _) (mul_nonneg up.le L.le)).mp
    rw [Real.sq_sqrt (mul_nonneg bp.le L.le)]
    nlinarith only [congrArg (fun z : ℝ => z*l) bu]
  have gap : v-u ≤ (W:ℝ)/(2*(u*l)) := by
    apply (le_div_iff₀ (by positivity)).mpr
    nlinarith only [nv,bu,add,mul_nonneg L.le (sq_nonneg (v-u))]
  apply mass.trans
  change (v-u)^2 + 2*(v-u) ≤ (W:ℝ)^2/(4*b*l)+W/Real.sqrt (b*l)
  rw [root]
  have gs := pow_le_pow_left₀ (sub_nonneg.mpr uv) gap 2
  have eq : ((W:ℝ)/(2*(u*l)))^2 = (W:ℝ)^2/(4*b*l) := by
    rw [← bu]
    field_simp
    ring
  rw [eq] at gs
  have line : 2*((W:ℝ)/(2*(u*l)))=W/(u*l) := by ring
  linarith only [gs,gap,line]

end OMA.R_Erdos402_erdos_402_variants_equality_R1_H2_R1.Analytic

namespace OMA.R_Erdos402_erdos_402_variants_equality_R1_H2_R1.Analytic

/-- Split the linear divisor sum at y=U. Above U, reverse the summation
and count y in a thin square-root interval for each λ≤n/(U+1)². -/
theorem linear_divisor_split :
    let divisorPairs (n D m : ℕ) : Finset (ℕ × ℕ) :=
      ((Finset.Icc 2 D) ×ˢ (Finset.Icc 2 D)).filter
        (fun z => z.1 < z.2 ∧ z.1*z.2 ∣ m ∧ m*z.2 ≤ n*z.1)
    ∀ {n W D U A : ℕ},
      W<n →
      1≤A →
      W*A<n →
      (((∑ m ∈ Finset.Icc (n-W) n, (divisorPairs n D m).card : ℕ)):ℝ) ≤
            (∑ y ∈ Finset.Ioc A (min D U), ((W:ℝ)^2/(2*(n-W:ℕ)*y) + (W:ℝ)*y/(n-W:ℕ))) +
            ∑ l ∈ Finset.Icc 1 (n/(U+1)^2 : ℕ), ((W:ℝ)^2/(4*(n-W:ℕ)*l) + W/Real.sqrt ((n-W:ℕ)*(l:ℝ))) := by
  intro divisorPairs n W D U A short ap cut
  classical
  let J := Finset.Icc 2 D
  let C (y : ℕ) := Finset.Ioc ((n-W)/y^2) (n/y^2)
  let I (l : ℕ) := Finset.Ioc ⌊Real.sqrt ((n-W:ℕ)/(l:ℝ))⌋₊ ⌊Real.sqrt ((n:ℝ)/l)⌋₊
  let T := Finset.Icc 1 (n/(U+1)^2)
  let f (y l : ℕ) := (l*y^2-(n-W))/(l*y)
  let K := J.filter (U<·)
  have ge {y l : ℕ} (hy : y∈K) (hl : l∈C y) : l∈T ∧ y∈I l := by
    obtain ⟨iy,Y⟩ := Finset.mem_filter.mp hy
    have yp : 0<y := by have := (Finset.mem_Icc.mp iy).1; omega
    have y2 : 0<y^2 := by positivity
    obtain ⟨lo,hi⟩ := Finset.mem_Ioc.mp hl
    have ld := (Nat.div_lt_iff_lt_mul y2).mp lo
    have top := (Nat.le_div_iff_mul_le y2).mp hi
    have lp : 0<l := (Nat.zero_le _).trans_lt lo
    have L : 0<(l:ℝ) := by exact_mod_cast lp
    have rhs : l*(U+1)^2 ≤ n := (Nat.mul_le_mul_left l (Nat.pow_le_pow_left Y 2)).trans top
    refine ⟨Finset.mem_Icc.mpr ⟨lp,(Nat.le_div_iff_mul_le (by positivity)).mpr rhs⟩,Finset.mem_Ioc.mpr ⟨?_,?_⟩⟩
    · apply (Nat.floor_lt (Real.sqrt_nonneg _)).mpr
      apply (Real.sqrt_lt' (by positivity : 0<(y:ℝ))).mpr
      apply (div_lt_iff₀ L).mpr
      exact_mod_cast (by simpa only [Nat.mul_comm l] using ld)
    · apply Nat.le_floor
      apply (Real.le_sqrt (Nat.cast_nonneg _) (by positivity)).mpr
      apply (le_div_iff₀ L).mpr
      exact_mod_cast (by simpa only [Nat.mul_comm l] using top)
  have rearrange : (∑ y ∈ K, ∑ l ∈ C y, f y l) ≤ ∑ l ∈ T, ∑ y ∈ I l, f y l := by
    have row (y : ℕ) (hy : y∈K) : (∑ l ∈ C y, f y l) = ∑ l ∈ T, (if l ∈ C y then f y l else 0) := by
      have sub : C y ⊆ T := fun l hl => (ge hy hl).1
      simp only [Finset.sum_ite_mem,Finset.inter_eq_right.mpr sub]
    rw [Finset.sum_congr rfl row,Finset.sum_comm]
    apply Finset.sum_le_sum
    intro l hl
    rw [← Finset.sum_filter]
    exact Finset.sum_le_sum_of_subset (fun y hy => (ge (Finset.mem_filter.mp hy).1 (Finset.mem_filter.mp hy).2).2)
  have start := (Nat.cast_le (α := ℝ)).mpr (linear_divisor_triangle (D := D) short)
  change _ ≤ ((∑ y ∈ J, ∑ l ∈ C y, f y l : ℕ):ℝ) at start
  have split : (∑ y ∈ J, ∑ l ∈ C y, f y l) =
      (∑ y ∈ Finset.Icc 2 (min D U), ∑ l ∈ C y, f y l) + (∑ y ∈ K, ∑ l ∈ C y, f y l) := by
    have eq : J.filter (·≤U) = Finset.Icc 2 (min D U) := by ext; simp [J,and_assoc]
    rw [← eq]
    simpa only [K,not_le] using (Finset.sum_filter_add_sum_filter_not J (·≤U) (fun y => ∑ l ∈ C y, f y l)).symm
  rw [split,Nat.cast_add] at start
  apply start.trans
  apply add_le_add
  · let M := min D U
    have same : (∑ y ∈ Finset.Icc 2 M, ∑ l ∈ C y, f y l) = ∑ y ∈ Finset.Ioc A M, ∑ l ∈ C y, f y l := by
      have eq : (Finset.Icc 2 M).filter (A<·) = Finset.Ioc A M := by
        ext y
        simp only [Finset.mem_filter,Finset.mem_Icc,Finset.mem_Ioc]
        omega
      rw [← eq,Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro y hy
      split_ifs with good
      · rfl
      · apply Finset.sum_eq_zero
        intro l hl
        have yp : 0<y := by have := (Finset.mem_Icc.mp hy).1; omega
        exact triangle_zero_below_cutoff short yp
          ((Nat.le_div_iff_mul_le (by positivity : 0<y^2)).mp (Finset.mem_Ioc.mp hl).2)
          ((Nat.mul_le_mul_left W (le_of_not_gt good)).trans_lt cut)
    rw [same]
    push_cast
    apply Finset.sum_le_sum
    intro y hy
    exact linear_at_divisor short (by have := (Finset.mem_Ioc.mp hy).1; omega)
  · apply ((Nat.cast_le (α := ℝ)).mpr rearrange).trans
    push_cast
    apply Finset.sum_le_sum
    intro l hl
    exact linear_at_cofactor short (Finset.mem_Icc.mp hl).1

end OMA.R_Erdos402_erdos_402_variants_equality_R1_H2_R1.Analytic

namespace OMA.R_Erdos402_erdos_402_variants_equality_R1_H2_R1.Analytic

/-- Sum the reciprocal divisors starting at the first allowed gap. -/
theorem reciprocal_interval_log {a t : ℕ} (ap : 0<a) (atop : a≤t) :
    (∑ y ∈ Finset.Ioc a t, (y:ℝ)⁻¹) ≤ Real.log t-Real.log a := by
  induction t, atop using Nat.le_induction with
  | base => simp
  | succ t ht ih =>
    have T : 0<(t:ℝ) := by exact_mod_cast ap.trans_le ht
    have tp : 0<(t:ℝ)+1 := by linarith
    have h := Real.log_le_sub_one_of_pos (div_pos T tp)
    rw [Real.log_div T.ne' tp.ne'] at h
    have eq : (t:ℝ)/(t+1)-1 = -((t+1:ℝ)⁻¹) := by field_simp; ring
    rw [eq] at h
    rw [Finset.sum_Ioc_succ_top (by omega)]
    push_cast
    linarith

/-- Closed first-moment bound after splitting at U. The lower cutoff A
can be chosen just below n/W. Its logarithm is subtracted from the main
term. The cofactor part covers arbitrarily large D. -/
theorem linear_divisor_split_log :
    let divisorPairs (n D m : ℕ) : Finset (ℕ × ℕ) :=
      ((Finset.Icc 2 D) ×ˢ (Finset.Icc 2 D)).filter
        (fun z => z.1 < z.2 ∧ z.1*z.2 ∣ m ∧ m*z.2 ≤ n*z.1)
    ∀ {n W D U A : ℕ},
      W<n →
      1≤A →
      W*A<n →
      A ≤ min D U →
      let M := min D U
          let T : ℕ := n/(U+1)^2
          let b := ((n-W:ℕ):ℝ)
          ((∑ m ∈ Finset.Icc (n-W) n, (divisorPairs n D m).card : ℕ):ℝ) ≤
            (W:ℝ)^2/(2*b)*(Real.log M-Real.log A) + W/(2*b)*M*(M+1) +
            ((W:ℝ)^2/(4*b)*(1+Real.log T) + 2*W/Real.sqrt b*Real.sqrt T) := by
  intro divisorPairs n W D U A short ap cut nonempty M T b
  have bp : 0<b := by dsimp [b]; exact_mod_cast Nat.sub_pos_of_lt short
  let R := Finset.Ioc A M
  let S := Finset.Icc 1 T
  have sumY : 2*(∑ y ∈ R, (y:ℝ)) ≤ (M:ℝ)*(M+1) := by
    have sub : R ⊆ Finset.range (M+1) := fun y hy => Finset.mem_range.mpr (by have := (Finset.mem_Ioc.mp hy).2; omega)
    have nn : (∑ y ∈ R, y)*2 ≤ (M+1)*M := by
      simpa using (Nat.mul_le_mul_right 2 (Finset.sum_le_sum_of_subset (f := id) sub)).trans_eq (Finset.sum_range_id_mul_two (M+1))
    have h := (Nat.cast_le (α := ℝ)).mpr nn
    push_cast at h
    linarith only [h]
  have low := reciprocal_interval_log ap nonempty
  have upper : (∑ l ∈ S, (l:ℝ)⁻¹) ≤ 1+Real.log T := by
    simpa only [S,harmonic_eq_sum_Icc,Rat.cast_sum,Rat.cast_inv,Rat.cast_natCast] using harmonic_le_one_add_log T
  apply (linear_divisor_split (D := D) (U := U) short ap cut).trans
  apply add_le_add
  · change (∑ y ∈ R, ((W:ℝ)^2/(2*b*y)+W*y/b)) ≤ _
    have h (y : ℕ) : (W:ℝ)^2/(2*b*y)+W*y/b = (W:ℝ)^2/(2*b)*(y:ℝ)⁻¹+W/b*y := by ring
    simp only [h,Finset.sum_add_distrib,← Finset.mul_sum]
    have X := mul_le_mul_of_nonneg_left low (show (0:ℝ)≤W^2/(2*b) by positivity)
    have Y := mul_le_mul_of_nonneg_left sumY (show (0:ℝ)≤W/(2*b) by positivity)
    change (W:ℝ)^2/(2*b)*(∑ y ∈ R,(y:ℝ)⁻¹) ≤ _ at X
    have normalize : (W:ℝ)/b = 2*(W/(2*b)) := by ring
    rw [normalize]
    nlinarith only [X,Y]
  · change (∑ l ∈ S, ((W:ℝ)^2/(4*b*l)+W/Real.sqrt (b*l))) ≤ _
    have h (l : ℕ) : (W:ℝ)^2/(4*b*l)+W/Real.sqrt (b*l) =
        (W:ℝ)^2/(4*b)*(l:ℝ)⁻¹ + W/Real.sqrt b*(Real.sqrt l)⁻¹ := by
      rw [Real.sqrt_mul bp.le]
      ring
    simp only [h,Finset.sum_add_distrib,← Finset.mul_sum]
    apply add_le_add (mul_le_mul_of_nonneg_left upper (by positivity))
    have step := mul_le_mul_of_nonneg_left (inverse_sqrt_sum T) (show (0:ℝ)≤W/Real.sqrt b by positivity)
    convert step using 1
    ring

end OMA.R_Erdos402_erdos_402_variants_equality_R1_H2_R1.Analytic

namespace OMA.R_Erdos402_erdos_402_variants_equality_R1_H2_R1.Analytic

/-- Along an arithmetic progression, a complete block of q gap indices
has at most φ(q) survivors. The last partial block costs at most φ(q). -/
theorem progression_sieve_bound {a m y H q : ℕ} (hq : 0<q) (step : q.Coprime m)
    (short : H ≤ y) :
    ((Finset.Icc 1 H).filter (fun h => q.Coprime (a+m*(y-h)))).card ≤
      ((H+q-1)/q)*q.totient := by
  classical
  let num (h : ℕ) := a+m*(y-h)
  let f (h : ℕ) := ((h-1)/q,num h%q)
  let R := (Finset.range q).filter q.Coprime
  have card :
      ((Finset.Icc 1 H).filter (fun h => q.Coprime (num h))).card ≤
      ((Finset.range ((H+q-1)/q)) ×ˢ R).card := by
    apply Finset.card_le_card_of_injOn f
    · intro h hh
      obtain ⟨ih,c⟩ := Finset.mem_filter.mp hh
      obtain ⟨hp,hh⟩ := Finset.mem_Icc.mp ih
      apply Finset.mem_product.mpr
      refine ⟨Finset.mem_range.mpr ?_,Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.mod_lt _ hq),?_⟩⟩
      · change (h-1)/q < (H+q-1)/q
        have E : h-1+q ≤ H+q-1 := by omega
        have t := Nat.div_le_div_right (c := q) E
        rwa [Nat.add_div_right _ hq] at t
      · change Nat.gcd q (num h%q)=1
        rw [Nat.gcd_comm, ← Nat.gcd_rec q (num h)]
        exact c
    · intro h hh k hk same
      obtain ⟨lo,hi⟩ := Finset.mem_Icc.mp (Finset.mem_filter.mp hh).1
      obtain ⟨lo',hi'⟩ := Finset.mem_Icc.mp (Finset.mem_filter.mp hk).1
      have qeq := congrArg Prod.fst same
      change (h-1)/q=(k-1)/q at qeq
      have eqp : num h ≡ num k [MOD q] := congrArg Prod.snd same
      change a+m*(y-h) ≡ a+m*(y-k) [MOD q] at eqp
      have line := Nat.ModEq.add_left_cancel' a eqp
      have eqx := Nat.ModEq.cancel_left_of_coprime step line
      have eqh := Nat.ModEq.sub_left (Nat.sub_le y h) (Nat.sub_le y k) eqx
      rw [Nat.sub_sub_self (hi.trans short),Nat.sub_sub_self (hi'.trans short)] at eqh
      have eqmod := Nat.ModEq.sub_right (by omega : 1 ≤ h) (by omega : 1 ≤ k) eqh
      change (h-1)%q=(k-1)%q at eqmod
      have eq : h-1=k-1 := by
        calc
          _ = _ := (Nat.mod_add_div (h-1) q).symm
          _ = _ := by rw [eqmod,qeq]
          _ = _ := Nat.mod_add_div (k-1) q
      omega
  simpa only [num,R,Finset.card_product,Finset.card_range,← Nat.totient_eq_card_coprime] using card

end OMA.R_Erdos402_erdos_402_variants_equality_R1_H2_R1.Analytic

namespace OMA.R_Erdos402_erdos_402_variants_equality_R1_H2_R1.Analytic

/-- BaSo96 §5.1 also sums k_D only over integers coprime to a divisor of 6.
Here q is any positive modulus. All three coprimality restrictions (on λ,
x and y) survive the change of variables, and the gap range retains its
sloping edge. -/
theorem coprime_linear_sieve :
    let divisorPairs (n D m : ℕ) : Finset (ℕ × ℕ) :=
      ((Finset.Icc 2 D) ×ˢ (Finset.Icc 2 D)).filter
        (fun z => z.1 < z.2 ∧ z.1*z.2 ∣ m ∧ m*z.2 ≤ n*z.1)
    ∀ {n W D q : ℕ},
      W<n →
      0<q →
      (∑ m ∈ (Finset.Icc (n-W) n).filter q.Coprime, (divisorPairs n D m).card) ≤
            ∑ y ∈ (Finset.Icc 2 D).filter q.Coprime,
              ∑ l ∈ (Finset.Ioc ((n-W)/y^2) (n/y^2)).filter q.Coprime,
                let H := min (W*y/n) ((l*y^2-(n-W))/(l*y))
                min H (((H+q-1)/q)*q.totient) := by
  intro divisorPairs n W D q short hq
  let M := (Finset.Icc (n-W) n).filter q.Coprime
  let H (y l : ℕ) := min (W*y/n) ((l*y^2-(n-W))/(l*y))
  let test (y l h : ℕ) := q.Coprime y ∧ q.Coprime l ∧ q.Coprime (y-h) ∧ h ≤ (l*y^2-(n-W))/(l*y)
  have survives (m x y l : ℕ) (hm : m ∈ M) (hxy : (x,y) ∈ divisorPairs n D m) (eq : m=l*x*y) :
      test y l (y-x) := by
    obtain ⟨iw,cp⟩ := Finset.mem_filter.mp hm
    rw [eq,Nat.coprime_mul_iff_right,Nat.coprime_mul_iff_right] at cp
    have xy : x<y := (Finset.mem_filter.mp hxy).2.1
    exact ⟨cp.2,cp.1.1,by simpa only [Nat.sub_sub_self xy.le] using cp.1.2,divisor_gap_le_triangle short iw hxy eq⟩
  apply (sum_divisorPairs_le_gap_counts short M (Finset.filter_subset _ _) test survives).trans
  rw [Finset.sum_filter]
  apply Finset.sum_le_sum
  intro y hy
  split_ifs with cy
  · rw [Finset.sum_filter]
    apply Finset.sum_le_sum
    intro l hl
    split_ifs with cl
    · have sub : ((Finset.Icc 1 (W*y/n)).filter (test y l)) ⊆
          (Finset.Icc 1 (H y l)).filter (fun h => q.Coprime (y-h)) := by
        intro h hh
        obtain ⟨hi,_,_,cp,cap⟩ := Finset.mem_filter.mp hh
        obtain ⟨lo,top⟩ := Finset.mem_Icc.mp hi
        exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨lo,le_min top cap⟩,cp⟩
      apply (Finset.card_le_card sub).trans
      apply le_min
      · exact (Finset.card_filter_le _ _).trans (by simp [Nat.card_Icc,H])
      · have lim : H y l ≤ y := (min_le_left _ _).trans (Nat.div_le_of_le_mul (by
          simpa [Nat.mul_comm] using Nat.mul_le_mul_right y short.le))
        simpa using progression_sieve_bound (a := 0) (m := 1) hq (Nat.coprime_one_right _) lim
    · simp [test,cl]
  · simp [test,cy]

end OMA.R_Erdos402_erdos_402_variants_equality_R1_H2_R1.Analytic

namespace OMA.R_Erdos402_erdos_402_variants_equality_R1_H2_R1.Analytic

/-- Retain primality while encoding complementary divisor pairs in the
fixed-coordinate slice as short arithmetic progressions. -/
theorem fixed_slot_le_prime_hits :
    let divisorPairs (n D m : ℕ) : Finset (ℕ × ℕ) :=
      ((Finset.Icc 2 D) ×ˢ (Finset.Icc 2 D)).filter
        (fun z => z.1 < z.2 ∧ z.1*z.2 ∣ m ∧ m*z.2 ≤ n*z.1)
    let gapPrimeHits (n a m y H : ℕ) : Finset ℕ :=
      (Finset.Icc 1 H).filter (fun h => n<a+m*(y-h) ∧ (a+m*(y-h)).Prime)
    ∀ {a n W D : ℕ},
      W<n →
      (∑ m ∈ (Finset.Icc (n-W) n).filter (fun m => n<a+m ∧ (a+m).Prime),
            (divisorPairs n D m).card) ≤
            ∑ y ∈ Finset.Icc 2 D, ∑ l ∈ Finset.Ioc ((n-W)/y^2) (n/y^2),
              (gapPrimeHits n a (l*y) y (W*y/n)).card := by
  intro divisorPairs gapPrimeHits a n W D short
  apply sum_divisorPairs_le_gap_counts short _ (Finset.filter_subset _ _)
    (fun y l h => n<a+(l*y)*(y-h) ∧ (a+(l*y)*(y-h)).Prime)
  intro m x y l hm hxy eq
  obtain ⟨_,big,pr⟩ := Finset.mem_filter.mp hm
  have xy : x<y := (Finset.mem_filter.mp hxy).2.1
  rw [Nat.sub_sub_self xy.le, Nat.mul_right_comm l y x, ← eq]
  exact ⟨big,pr⟩

/-- Upper bound for the complementary divisor pairs at fixed α. For each
step λy choose a positive modulus q≤n coprime to the step. A prime above n
survives the residue test. Use the better of the trivial and totient bounds. -/
theorem fixed_slot_sieve_upper :
    let divisorPairs (n D m : ℕ) : Finset (ℕ × ℕ) :=
      ((Finset.Icc 2 D) ×ˢ (Finset.Icc 2 D)).filter
        (fun z => z.1 < z.2 ∧ z.1*z.2 ∣ m ∧ m*z.2 ≤ n*z.1)
    ∀ {a n W D : ℕ},
      W<n →
      ∀ (q : ℕ → ℕ → ℕ),
      (∀ y ∈ Finset.Icc 2 D, ∀ l ∈ Finset.Ioc ((n-W)/y^2) (n/y^2),
      0<q y l ∧ q y l ≤ n ∧ (q y l).Coprime (l*y)) →
      (∑ m ∈ (Finset.Icc (n-W) n).filter (fun m => n<a+m ∧ (a+m).Prime),
            (divisorPairs n D m).card) ≤
            ∑ y ∈ Finset.Icc 2 D, ∑ l ∈ Finset.Ioc ((n-W)/y^2) (n/y^2),
              min (W*y/n) (((W*y/n+q y l-1)/q y l)*(q y l).totient) := by
  intro divisorPairs a n W D short q good
  apply (fixed_slot_le_prime_hits short).trans
  apply Finset.sum_le_sum
  intro y hy
  apply Finset.sum_le_sum
  intro l hl
  obtain ⟨pos,_,step⟩ := good y hy l hl
  apply le_min
  · exact (Finset.card_filter_le _ _).trans (by simp [Nat.card_Icc])
  · apply le_trans _ (progression_sieve_bound (a := a) (y := y) (H := W*y/n) pos step _)
    · apply Finset.card_le_card
      intro h hh
      obtain ⟨ih,big,pr⟩ := Finset.mem_filter.mp hh
      have bound := (good y hy l hl).2.1
      have cp := (pr.coprime_iff_not_dvd.mpr (fun d => (bound.trans_lt big).not_ge (Nat.le_of_dvd pos d))).symm
      exact Finset.mem_filter.mpr ⟨ih,cp⟩
    · exact Nat.div_le_of_le_mul (by simpa [Nat.mul_comm] using Nat.mul_le_mul_right y short.le)

end OMA.R_Erdos402_erdos_402_variants_equality_R1_H2_R1.Analytic

namespace OMA.R_Erdos402_erdos_402_variants_equality_R1_H2_R1.Analytic

/-- Interchanging the sums over p and a reduces the mixed term to independent
upper bounds for the complementary divisor sum at each a. -/
theorem mixed_term_le_fixed_slots :
    let primeWindow (n : ℕ) (G : ℝ) : Finset ℕ :=
      (Finset.Ioc n (2*n)).filter (fun p : ℕ =>
        p.Prime ∧ 2*(n:ℝ)-2*G ≤ p ∧ (p:ℝ) ≤ 2*n-G)
    let divisorPairs (n D m : ℕ) : Finset (ℕ × ℕ) :=
      ((Finset.Icc 2 D) ×ˢ (Finset.Icc 2 D)).filter
        (fun z => z.1 < z.2 ∧ z.1*z.2 ∣ m ∧ m*z.2 ≤ n*z.1)
    ∀ {n W D : ℕ} {G : ℝ},
      (∀ p ∈ primeWindow n G, 2*n-p ≤ W) →
      ∀ (V : ℕ → ℕ),
      (∀ a ∈ Finset.Icc (n-W) n,
      (∑ m ∈ (Finset.Icc (n-W) n).filter (fun m => n<a+m ∧ (a+m).Prime), (divisorPairs n D m).card) ≤ V a) →
      (∑ p ∈ primeWindow n G, ∑ a ∈ Finset.Ioc (p/2) n,
            (divisorPairs n D a).card*(divisorPairs n D (p-a)).card) ≤
            ∑ a ∈ Finset.Icc (n-W) n, (divisorPairs n D a).card*V a := by
  intro primeWindow divisorPairs n W D G covers V bound
  classical
  let P := primeWindow n G
  let J := Finset.Icc (n-W) n
  let k := fun a => (divisorPairs n D a).card
  let f (p a : ℕ) := if a ∈ Finset.Ioc (p/2) n then k a*k (p-a) else 0
  have rect : ∀ p ∈ P, (∑ a ∈ Finset.Ioc (p/2) n, k a*k (p-a)) = ∑ a ∈ J, f p a := by
    intro p hp
    have win := Finset.mem_Ioc.mp (Finset.mem_filter.mp hp).1
    have cover := covers p hp
    have sub : Finset.Ioc (p/2) n ⊆ J := by
      intro a ha
      obtain ⟨lo,hi⟩ := Finset.mem_Ioc.mp ha
      exact Finset.mem_Icc.mpr ⟨by omega,hi⟩
    simp only [f, Finset.sum_ite_mem, Finset.inter_eq_right.mpr sub]
  change (∑ p ∈ P, ∑ a ∈ Finset.Ioc (p/2) n, k a*k (p-a)) ≤ ∑ a ∈ J, k a*_
  rw [Finset.sum_congr rfl rect, Finset.sum_comm]
  apply Finset.sum_le_sum
  intro a ha
  let M := J.filter (fun m => n<a+m ∧ (a+m).Prime)
  let T := P.filter (fun p => a ∈ Finset.Ioc (p/2) n)
  have fibers : (∑ p ∈ P, f p a) = k a * ∑ p ∈ T, k (p-a) := by
    simp [T,f,Finset.sum_filter,Finset.mul_sum]
  rw [fibers]
  apply Nat.mul_le_mul_left
  have map : ∀ p ∈ T, p-a ∈ M := by
    intro p hp
    obtain ⟨ww,ap⟩ := Finset.mem_filter.mp hp
    obtain ⟨iw,prime,_,_⟩ := Finset.mem_filter.mp ww
    obtain ⟨np,pn⟩ := Finset.mem_Ioc.mp iw
    obtain ⟨al,au⟩ := Finset.mem_Ioc.mp ap
    have co := covers p ww
    have add : a+(p-a)=p := by omega
    exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega,by omega⟩,by rw [add]; exact ⟨np,prime⟩⟩
  have inj : (↑T : Set ℕ).InjOn (fun p => p-a) := by
    intro p hp b hb eq
    have h (z : ℕ) (hz : z ∈ T) : a ≤ z := by
      obtain ⟨hw,slot⟩ := Finset.mem_filter.mp hz
      exact (Finset.mem_Ioc.mp slot).2.trans (Finset.mem_Ioc.mp (Finset.mem_filter.mp hw).1).1.le
    have := h p hp
    have := h b hb
    change p-a=b-a at eq
    omega
  calc
    _ = ∑ m ∈ T.image (fun p => p-a), k m := (Finset.sum_image inj).symm
    _ ≤ ∑ m ∈ M, k m := Finset.sum_le_sum_of_subset (Finset.image_subset_iff.mpr map)
    _ ≤ _ := bound a ha

/-- The mixed term of the actual prime window is at most the independent
fixed-coordinate sieve sums, weighted by the first divisor-pair count. -/
theorem mixed_term_le_sieve_sums :
    let primeWindow (n : ℕ) (G : ℝ) : Finset ℕ :=
      (Finset.Ioc n (2*n)).filter (fun p : ℕ =>
        p.Prime ∧ 2*(n:ℝ)-2*G ≤ p ∧ (p:ℝ) ≤ 2*n-G)
    let divisorPairs (n D m : ℕ) : Finset (ℕ × ℕ) :=
      ((Finset.Icc 2 D) ×ˢ (Finset.Icc 2 D)).filter
        (fun z => z.1 < z.2 ∧ z.1*z.2 ∣ m ∧ m*z.2 ≤ n*z.1)
    let gapSieveSum (n W D : ℕ) (q : ℕ → ℕ → ℕ) : ℕ :=
      ∑ y ∈ Finset.Icc 2 D, ∑ l ∈ Finset.Ioc ((n-W)/y^2) (n/y^2),
        min (W*y/n) (((W*y/n+q y l-1)/q y l)*(q y l).totient)
    ∀ {n W D : ℕ} {G : ℝ},
      W<n →
      (∀ p ∈ primeWindow n G, 2*n-p ≤ W) →
      ∀ (q : ℕ → ℕ → ℕ → ℕ),
      (∀ a ∈ Finset.Icc (n-W) n, ∀ y ∈ Finset.Icc 2 D, ∀ l ∈ Finset.Ioc ((n-W)/y^2) (n/y^2),
      0<q a y l ∧ q a y l ≤ n ∧ (q a y l).Coprime (l*y)) →
      (∑ p ∈ primeWindow n G, ∑ a ∈ Finset.Ioc (p/2) n,
            (divisorPairs n D a).card*(divisorPairs n D (p-a)).card) ≤
            ∑ a ∈ Finset.Icc (n-W) n, (divisorPairs n D a).card*gapSieveSum n W D (q a) := by
  intro primeWindow divisorPairs gapSieveSum n W D G short covers q good
  apply mixed_term_le_fixed_slots covers
  exact fun a ha => fixed_slot_sieve_upper short (q a) (good a ha)

end OMA.R_Erdos402_erdos_402_variants_equality_R1_H2_R1.Analytic

namespace OMA.R_Erdos402_erdos_402_variants_equality_R1_H2_R1.Analytic

/-- Non-reduced residue classes have no hits because each prime exceeds n. -/
theorem gapPrimeHits_empty :
    let gapPrimeHits (n a m y H : ℕ) : Finset ℕ :=
      (Finset.Icc 1 H).filter (fun h => n<a+m*(y-h) ∧ (a+m*(y-h)).Prime)
    ∀ {n a m y H : ℕ},
      0 < m →
      m≤n →
      ¬a.Coprime m →
      gapPrimeHits n a m y H = ∅ := by
  intro gapPrimeHits n a m y H mp cap bad
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro h hh
  obtain ⟨_,big,pr⟩ := Finset.mem_filter.mp hh
  have cp := (pr.coprime_iff_not_dvd.mpr (fun d => (cap.trans_lt big).not_ge (Nat.le_of_dvd mp d))).symm
  exact bad ((Nat.coprime_add_mul_left_right m a (y-h)).mp cp).symm

/-- Gap indices inject into a single reduced residue class in (B,B+mH].
The logarithmic denominator of the Brun–Titchmarsh bound is exactly log H. -/
theorem gapPrimeHits_le_brun :
    let gapPrimeHits (n a m y H : ℕ) : Finset ℕ :=
      (Finset.Icc 1 H).filter (fun h => n<a+m*(y-h) ∧ (a+m*(y-h)).Prime)
    let BrunTitchmarshAP : Prop :=
      ∀ B Y k a : ℕ, 0<B → 0<k → k<Y → a.Coprime k →
        (((Finset.Ioc B (B+Y)).filter (fun p => p.Prime ∧ p ≡ a [MOD k])).card:ℝ) ≤
          2*Y/((k.totient:ℝ)*Real.log ((Y:ℝ)/k))
    BrunTitchmarshAP →
      ∀ {n a m y H : ℕ},
      0<a →
      0 < m →
      H<y →
      1<H →
      a.Coprime m →
      ((gapPrimeHits n a m y H).card:ℝ) ≤ 2*(m:ℝ)*H/((m.totient:ℝ)*Real.log H) := by
  intro gapPrimeHits BrunTitchmarshAP bt n a m y H ap mp short many cp
  let B := a+m*(y-H-1)
  let U := (Finset.Ioc B (B+m*H)).filter (fun p => p.Prime ∧ p ≡ a [MOD m])
  let f (h : ℕ) := a+m*(y-h)
  have count : (gapPrimeHits n a m y H).card ≤ U.card := by
    apply Finset.card_le_card_of_injOn f
    · intro h hh
      obtain ⟨hi,_,prime⟩ := Finset.mem_filter.mp hh
      obtain ⟨hl,hu⟩ := Finset.mem_Icc.mp hi
      have left := Nat.mul_lt_mul_of_pos_left (by omega : y-H-1 < y-h) mp
      have right := Nat.mul_le_mul_left m (by omega : y-h ≤ y-H-1+H)
      rw [Nat.mul_add] at right
      refine Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨by dsimp [B,f]; omega,by dsimp [B,f]; omega⟩,prime,?_⟩
      change (a+m*(y-h))%m=a%m
      simp
    · intro h hh k hk same
      have h1 := (Finset.mem_Icc.mp (Finset.mem_filter.mp hh).1).2
      have h2 := (Finset.mem_Icc.mp (Finset.mem_filter.mp hk).1).2
      have eq := Nat.eq_of_mul_eq_mul_left mp (Nat.add_left_cancel (show a+m*(y-h)=a+m*(y-k) from same))
      omega
  have Y : m < m*H := by simpa using Nat.mul_lt_mul_of_pos_left many mp
  have h := bt B (m*H) m a (by dsimp [B]; omega) mp Y cp
  have den : (m:ℝ) ≠ 0 := by positivity
  have eq : ((m*H:ℕ):ℝ)/m = H := by push_cast; field_simp
  rw [eq, Nat.cast_mul] at h
  exact (show ((gapPrimeHits n a m y H).card:ℝ) ≤ U.card by exact_mod_cast count).trans (by simpa only [mul_assoc] using h)

end OMA.R_Erdos402_erdos_402_variants_equality_R1_H2_R1.Analytic

namespace OMA.R_Erdos402_erdos_402_variants_equality_R1_H2_R1.Analytic

/-- Specialize the sharp interval sieve to all complementary divisor pairs,
including zero- and one-term intervals and non-reduced residue classes. -/
theorem fixed_slot_le_brun_sum :
    let divisorPairs (n D m : ℕ) : Finset (ℕ × ℕ) :=
      ((Finset.Icc 2 D) ×ˢ (Finset.Icc 2 D)).filter
        (fun z => z.1 < z.2 ∧ z.1*z.2 ∣ m ∧ m*z.2 ≤ n*z.1)
    let BrunTitchmarshAP : Prop :=
      ∀ B Y k a : ℕ, 0<B → 0<k → k<Y → a.Coprime k →
        (((Finset.Ioc B (B+Y)).filter (fun p => p.Prime ∧ p ≡ a [MOD k])).card:ℝ) ≤
          2*Y/((k.totient:ℝ)*Real.log ((Y:ℝ)/k))
    let brunGapBound (a m H : ℕ) : ℕ :=
      if a.Coprime m then
        if H ≤ 1 then H else min H ⌊2*(m:ℝ)*H/((m.totient:ℝ)*Real.log H)⌋₊
      else 0
    let brunSlotSum (n W D a : ℕ) : ℕ :=
      ∑ y ∈ Finset.Icc 2 D, ∑ l ∈ Finset.Ioc ((n-W)/y^2) (n/y^2),
        brunGapBound a (l*y) (W*y/n)
    BrunTitchmarshAP →
      ∀ {a n W D : ℕ},
      0<a →
      W<n →
      (∑ m ∈ (Finset.Icc (n-W) n).filter (fun m => n<a+m ∧ (a+m).Prime),
            (divisorPairs n D m).card) ≤ brunSlotSum n W D a := by
  intro divisorPairs BrunTitchmarshAP brunGapBound brunSlotSum bt a n W D ap short
  let gapPrimeHits (n a m y H : ℕ) : Finset ℕ :=
    (Finset.Icc 1 H).filter (fun h => n<a+m*(y-h) ∧ (a+m*(y-h)).Prime)
  apply (fixed_slot_le_prime_hits short).trans
  apply Finset.sum_le_sum
  intro y hy
  apply Finset.sum_le_sum
  intro l hl
  have yp : 0<y := by have := (Finset.mem_Icc.mp hy).1; omega
  have lp : 0<l := (Nat.zero_le _).trans_lt (Finset.mem_Ioc.mp hl).1
  have pos : 0<l*y := by positivity
  have cap := (Nat.le_div_iff_mul_le (by positivity : 0<y^2)).mp (Finset.mem_Ioc.mp hl).2
  have step : l*y≤n := (Nat.mul_le_mul_left l (by simpa [sq] using Nat.mul_le_mul_left y (show 1≤y by omega))).trans cap
  have shortGap : W*y/n < y := (Nat.div_lt_iff_lt_mul (by omega)).mpr (by
    simpa only [Nat.mul_comm y n] using Nat.mul_lt_mul_of_pos_right short yp)
  have trivialBound : (gapPrimeHits n a (l*y) y (W*y/n)).card ≤ W*y/n := by
    simpa only [gapPrimeHits,Nat.card_Icc,Nat.add_sub_cancel] using
      (Finset.card_filter_le (Finset.Icc 1 (W*y/n)) (fun h => n<a+l*y*(y-h) ∧ (a+l*y*(y-h)).Prime))
  unfold brunGapBound
  split_ifs with cop small
  · exact trivialBound
  · exact le_min trivialBound (Nat.le_floor (gapPrimeHits_le_brun bt ap pos shortGap (lt_of_not_ge small) cop))
  · simp [gapPrimeHits_empty pos step cop]

theorem mixed_term_le_brun :
    let primeWindow (n : ℕ) (G : ℝ) : Finset ℕ :=
      (Finset.Ioc n (2*n)).filter (fun p : ℕ =>
        p.Prime ∧ 2*(n:ℝ)-2*G ≤ p ∧ (p:ℝ) ≤ 2*n-G)
    let divisorPairs (n D m : ℕ) : Finset (ℕ × ℕ) :=
      ((Finset.Icc 2 D) ×ˢ (Finset.Icc 2 D)).filter
        (fun z => z.1 < z.2 ∧ z.1*z.2 ∣ m ∧ m*z.2 ≤ n*z.1)
    let BrunTitchmarshAP : Prop :=
      ∀ B Y k a : ℕ, 0<B → 0<k → k<Y → a.Coprime k →
        (((Finset.Ioc B (B+Y)).filter (fun p => p.Prime ∧ p ≡ a [MOD k])).card:ℝ) ≤
          2*Y/((k.totient:ℝ)*Real.log ((Y:ℝ)/k))
    let brunGapBound (a m H : ℕ) : ℕ :=
      if a.Coprime m then
        if H ≤ 1 then H else min H ⌊2*(m:ℝ)*H/((m.totient:ℝ)*Real.log H)⌋₊
      else 0
    let brunSlotSum (n W D a : ℕ) : ℕ :=
      ∑ y ∈ Finset.Icc 2 D, ∑ l ∈ Finset.Ioc ((n-W)/y^2) (n/y^2),
        brunGapBound a (l*y) (W*y/n)
    BrunTitchmarshAP →
      ∀ {n W D : ℕ} {G : ℝ},
      W<n →
      (∀ p ∈ primeWindow n G, 2*n-p ≤ W) →
      (∑ p ∈ primeWindow n G, ∑ a ∈ Finset.Ioc (p/2) n,
            (divisorPairs n D a).card*(divisorPairs n D (p-a)).card) ≤
          ∑ a ∈ Finset.Icc (n-W) n, (divisorPairs n D a).card*brunSlotSum n W D a := by
  intro primeWindow divisorPairs BrunTitchmarshAP brunGapBound brunSlotSum bt n W D G short covers
  apply mixed_term_le_fixed_slots covers
  intro a ha
  exact fixed_slot_le_brun_sum bt (by have := (Finset.mem_Icc.mp ha).1; omega) short

end OMA.R_Erdos402_erdos_402_variants_equality_R1_H2_R1.Analytic

namespace OMA.R_Erdos402_erdos_402_variants_equality_R1_H2_R1.Analytic

theorem divisorMajorant_le_sectionFiveSum :
    let primeWindow (n : ℕ) (G : ℝ) : Finset ℕ :=
      (Finset.Ioc n (2*n)).filter (fun p : ℕ =>
        p.Prime ∧ 2*(n:ℝ)-2*G ≤ p ∧ (p:ℝ) ≤ 2*n-G)
    let divisorPairs (n D m : ℕ) : Finset (ℕ × ℕ) :=
      ((Finset.Icc 2 D) ×ˢ (Finset.Icc 2 D)).filter
        (fun z => z.1 < z.2 ∧ z.1*z.2 ∣ m ∧ m*z.2 ≤ n*z.1)
    let divisorMajorant (n D : ℕ) (G : ℝ) : ℕ :=
      ∑ p ∈ primeWindow n G, ∑ a ∈ Finset.Ioc (p/2) n,
        let u := (divisorPairs n D a).card
        let v := (divisorPairs n D (p-a)).card
        u + v + u*v
    let BrunTitchmarshAP : Prop :=
      ∀ B Y k a : ℕ, 0<B → 0<k → k<Y → a.Coprime k →
        (((Finset.Ioc B (B+Y)).filter (fun p => p.Prime ∧ p ≡ a [MOD k])).card:ℝ) ≤
          2*Y/((k.totient:ℝ)*Real.log ((Y:ℝ)/k))
    let brunGapBound (a m H : ℕ) : ℕ :=
      if a.Coprime m then
        if H ≤ 1 then H else min H ⌊2*(m:ℝ)*H/((m.totient:ℝ)*Real.log H)⌋₊
      else 0
    let brunSlotSum (n W D a : ℕ) : ℕ :=
      ∑ y ∈ Finset.Icc 2 D, ∑ l ∈ Finset.Ioc ((n-W)/y^2) (n/y^2),
        brunGapBound a (l*y) (W*y/n)
    let triangleSum (n W D : ℕ) : ℕ :=
      ∑ y ∈ Finset.Icc 2 D, ∑ l ∈ Finset.Ioc ((n-W)/y^2) (n/y^2), (l*y^2-(n-W))/(l*y)
    let sectionFiveSum (n D : ℕ) (G : ℝ) : ℕ :=
      let W := ⌊2*G⌋₊
      (∑ p ∈ primeWindow n G, triangleSum n (2*n-p) D) +
        ∑ a ∈ Finset.Icc (n-W) n, (divisorPairs n D a).card*brunSlotSum n W D a
    BrunTitchmarshAP →
      ∀ {n D : ℕ} {G : ℝ},
      10≤n →
      0<G →
      1000*G≤n →
      divisorMajorant n D G ≤ sectionFiveSum n D G := by
  intro primeWindow divisorPairs divisorMajorant BrunTitchmarshAP brunGapBound brunSlotSum triangleSum sectionFiveSum bt n D G hn gp thin
  let W := ⌊2*G⌋₊
  have short : W<n := (Nat.floor_lt (by positivity)).mpr (by linarith)
  have covers (p : ℕ) (hp : p ∈ primeWindow n G) : 2*n-p ≤ W := by
    obtain ⟨iw,_,low,_⟩ := Finset.mem_filter.mp hp
    apply Nat.le_floor
    rw [Nat.cast_sub (Finset.mem_Ioc.mp iw).2,Nat.cast_mul,Nat.cast_ofNat]
    linarith
  let k := fun a => (divisorPairs n D a).card
  unfold divisorMajorant sectionFiveSum
  simp only [Finset.sum_add_distrib]
  apply Nat.add_le_add _ (mixed_term_le_brun bt short covers)
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro p hp
  obtain ⟨iw,prime,_,_⟩ := Finset.mem_filter.mp hp
  obtain ⟨np,pn⟩ := Finset.mem_Ioc.mp iw
  change (∑ a ∈ Finset.Ioc (p/2) n, k a) + (∑ a ∈ Finset.Ioc (p/2) n, k (p-a)) ≤ _
  rw [← Finset.sum_add_distrib,sum_both_sides hn np pn prime]
  have bound := linear_divisor_triangle (D := D) (by omega : 2*n-p<n)
  unfold triangleSum
  rw [show n-(2*n-p)=p-n by omega]
  simpa only [k,show n-(2*n-p)=p-n by omega] using bound

/-- Exact Section 5 obligation after the independent large-D lower bound has been discharged. -/
theorem H2_of_integer_theta_and_sieve :
    let BoundedFamily (A : Finset ℕ) (n : ℕ) : Prop :=
      A.card = n ∧ 0 ∉ A ∧ A.gcd id = 1 ∧
      (∀ x ∈ A, ∀ q : ℕ, q.Prime → q ∣ x → 2*q ≤ n) ∧
      (∀ x ∈ A, ∀ y ∈ A, x ≤ x.gcd y * n)
    let slotMultipliers (A : Finset ℕ) (p a : ℕ) : Finset ℕ :=
      (A.image (· / a)).filter (fun d => a*d ∈ A ∧ (p-a)*d ∈ A)
    let primeWindow (n : ℕ) (G : ℝ) : Finset ℕ :=
      (Finset.Ioc n (2*n)).filter (fun p : ℕ =>
        p.Prime ∧ 2*(n:ℝ)-2*G ≤ p ∧ (p:ℝ) ≤ 2*n-G)
    let SlotRepeat (A : Finset ℕ) (n : ℕ) (G : ℝ) :=
      {z : ℕ × ℕ × ℕ × ℕ // z.1 ∈ primeWindow n G ∧ z.2.1 ∈ Finset.Ioc (z.1/2) n ∧
        z.2.2.1 ∈ slotMultipliers A z.1 z.2.1 ∧ z.2.2.2 ∈ slotMultipliers A z.1 z.2.1 ∧
        z.2.2.1 < z.2.2.2}
    let repeatHeight (z : ℕ × ℕ × ℕ × ℕ) := z.2.2.2 / z.2.2.1.gcd z.2.2.2
    let divisorPairs (n D m : ℕ) : Finset (ℕ × ℕ) :=
      ((Finset.Icc 2 D) ×ˢ (Finset.Icc 2 D)).filter
        (fun z => z.1 < z.2 ∧ z.1*z.2 ∣ m ∧ m*z.2 ≤ n*z.1)
    let windowMass (n : ℕ) (G : ℝ) : ℕ :=
      ∑ p ∈ primeWindow n G, (2*n-p)
    let divisorMajorant (n D : ℕ) (G : ℝ) : ℕ :=
      ∑ p ∈ primeWindow n G, ∑ a ∈ Finset.Ioc (p/2) n,
        let u := (divisorPairs n D a).card
        let v := (divisorPairs n D (p-a)).card
        u + v + u*v
    let paperWidth (n : ℕ) : ℝ :=
      if Real.log n < 50 then n/(5*Real.log n^2)
      else if Real.log n < 2000 then n/(30*Real.log n) else 40*n/Real.log n^2
    let paperUpperCoefficient (n : ℕ) : ℝ :=
      if Real.log n < 50 then (3.6/10)/Real.log n^2
      else if Real.log n < 2000 then (3.72/60)/Real.log n
      else (20*2.9)/Real.log n^2
    let DusartThetaRow : Prop := ∀ x : ℝ, 7713133853 < x →
      |Chebyshev.theta x - x| < (1/100 : ℝ)*x/(Real.log x)^2
    let FiniteThetaIntegers : Prop :=
      (∀ k : ℕ, k ∈ Finset.Icc 400000000 7713133853 → (k:ℝ)-Chebyshev.theta k ≤ 1.95*Real.sqrt k) ∧
      (∀ k : ℕ, k ∈ Finset.Icc 50000000 7713133853 → Chebyshev.theta k ≤ (k:ℝ))
    FiniteThetaIntegers →
      DusartThetaRow →
      (∀ {n A}, 2220000600000 < n → BoundedFamily A n →
      ∀ w : SlotRepeat A n (paperWidth n), (∀ z : SlotRepeat A n (paperWidth n), (repeatHeight z.val) ≤ (repeatHeight w.val)) →
        (divisorMajorant n (repeatHeight w.val) (paperWidth n):ℝ) ≤
          paperUpperCoefficient n * ((windowMass n (paperWidth n):ℝ)*Real.log (repeatHeight w.val))) →
      OMA.R_Erdos402_erdos_402_variants_equality_R1.H2 := by
  intro BoundedFamily slotMultipliers primeWindow SlotRepeat repeatHeight divisorPairs windowMass divisorMajorant paperWidth paperUpperCoefficient DusartThetaRow FiniteThetaIntegers finite tail upper
  apply H2_of_remaining_estimates (fun _ hn => prime_density_of_integer_bounds finite tail (by omega)) _ upper
  exact fun big F w _ _ => large_family_lower_from_dusart F big tail w

/-- The remaining Section 5 numerical estimate contains no complementary
prime correlation. All three parameter ranges have their original constants. -/
theorem H2_of_explicit_inputs :
    let BoundedFamily (A : Finset ℕ) (n : ℕ) : Prop :=
      A.card = n ∧ 0 ∉ A ∧ A.gcd id = 1 ∧
      (∀ x ∈ A, ∀ q : ℕ, q.Prime → q ∣ x → 2*q ≤ n) ∧
      (∀ x ∈ A, ∀ y ∈ A, x ≤ x.gcd y * n)
    let slotMultipliers (A : Finset ℕ) (p a : ℕ) : Finset ℕ :=
      (A.image (· / a)).filter (fun d => a*d ∈ A ∧ (p-a)*d ∈ A)
    let primeWindow (n : ℕ) (G : ℝ) : Finset ℕ :=
      (Finset.Ioc n (2*n)).filter (fun p : ℕ =>
        p.Prime ∧ 2*(n:ℝ)-2*G ≤ p ∧ (p:ℝ) ≤ 2*n-G)
    let SlotRepeat (A : Finset ℕ) (n : ℕ) (G : ℝ) :=
      {z : ℕ × ℕ × ℕ × ℕ // z.1 ∈ primeWindow n G ∧ z.2.1 ∈ Finset.Ioc (z.1/2) n ∧
        z.2.2.1 ∈ slotMultipliers A z.1 z.2.1 ∧ z.2.2.2 ∈ slotMultipliers A z.1 z.2.1 ∧
        z.2.2.1 < z.2.2.2}
    let repeatHeight (z : ℕ × ℕ × ℕ × ℕ) := z.2.2.2 / z.2.2.1.gcd z.2.2.2
    let divisorPairs (n D m : ℕ) : Finset (ℕ × ℕ) :=
      ((Finset.Icc 2 D) ×ˢ (Finset.Icc 2 D)).filter
        (fun z => z.1 < z.2 ∧ z.1*z.2 ∣ m ∧ m*z.2 ≤ n*z.1)
    let windowMass (n : ℕ) (G : ℝ) : ℕ :=
      ∑ p ∈ primeWindow n G, (2*n-p)
    let paperWidth (n : ℕ) : ℝ :=
      if Real.log n < 50 then n/(5*Real.log n^2)
      else if Real.log n < 2000 then n/(30*Real.log n) else 40*n/Real.log n^2
    let paperUpperCoefficient (n : ℕ) : ℝ :=
      if Real.log n < 50 then (3.6/10)/Real.log n^2
      else if Real.log n < 2000 then (3.72/60)/Real.log n
      else (20*2.9)/Real.log n^2
    let DusartThetaRow : Prop := ∀ x : ℝ, 7713133853 < x →
      |Chebyshev.theta x - x| < (1/100 : ℝ)*x/(Real.log x)^2
    let FiniteThetaIntegers : Prop :=
      (∀ k : ℕ, k ∈ Finset.Icc 400000000 7713133853 → (k:ℝ)-Chebyshev.theta k ≤ 1.95*Real.sqrt k) ∧
      (∀ k : ℕ, k ∈ Finset.Icc 50000000 7713133853 → Chebyshev.theta k ≤ (k:ℝ))
    let BrunTitchmarshAP : Prop :=
      ∀ B Y k a : ℕ, 0<B → 0<k → k<Y → a.Coprime k →
        (((Finset.Ioc B (B+Y)).filter (fun p => p.Prime ∧ p ≡ a [MOD k])).card:ℝ) ≤
          2*Y/((k.totient:ℝ)*Real.log ((Y:ℝ)/k))
    let brunGapBound (a m H : ℕ) : ℕ :=
      if a.Coprime m then
        if H ≤ 1 then H else min H ⌊2*(m:ℝ)*H/((m.totient:ℝ)*Real.log H)⌋₊
      else 0
    let brunSlotSum (n W D a : ℕ) : ℕ :=
      ∑ y ∈ Finset.Icc 2 D, ∑ l ∈ Finset.Ioc ((n-W)/y^2) (n/y^2),
        brunGapBound a (l*y) (W*y/n)
    let triangleSum (n W D : ℕ) : ℕ :=
      ∑ y ∈ Finset.Icc 2 D, ∑ l ∈ Finset.Ioc ((n-W)/y^2) (n/y^2), (l*y^2-(n-W))/(l*y)
    let sectionFiveSum (n D : ℕ) (G : ℝ) : ℕ :=
      let W := ⌊2*G⌋₊
      (∑ p ∈ primeWindow n G, triangleSum n (2*n-p) D) +
        ∑ a ∈ Finset.Icc (n-W) n, (divisorPairs n D a).card*brunSlotSum n W D a
    FiniteThetaIntegers →
      DusartThetaRow →
      BrunTitchmarshAP →
      (∀ {n A}, 2220000600000 < n → BoundedFamily A n →
      ∀ w : SlotRepeat A n (paperWidth n), (∀ z : SlotRepeat A n (paperWidth n), (repeatHeight z.val) ≤ (repeatHeight w.val)) →
        (sectionFiveSum n (repeatHeight w.val) (paperWidth n):ℝ) ≤
          paperUpperCoefficient n * ((windowMass n (paperWidth n):ℝ)*Real.log (repeatHeight w.val))) →
      OMA.R_Erdos402_erdos_402_variants_equality_R1.H2 := by
  intro BoundedFamily slotMultipliers primeWindow SlotRepeat repeatHeight divisorPairs windowMass paperWidth paperUpperCoefficient DusartThetaRow FiniteThetaIntegers BrunTitchmarshAP brunGapBound brunSlotSum triangleSum sectionFiveSum finite tail bt upper
  let divisorMajorant (n D : ℕ) (G : ℝ) : ℕ :=
    ∑ p ∈ primeWindow n G, ∑ a ∈ Finset.Ioc (p/2) n,
      let u := (divisorPairs n D a).card
      let v := (divisorPairs n D (p-a)).card
      u + v + u*v
  apply H2_of_integer_theta_and_sieve finite tail
  intro n A beyond F w maximal
  have hn : 2220000000000<n := by omega
  obtain ⟨gp,thin,_⟩ := paperWidth_bounds hn
  exact (show (divisorMajorant n (repeatHeight w.val) (paperWidth n):ℝ) ≤ sectionFiveSum n (repeatHeight w.val) (paperWidth n) from
      Nat.cast_le.mpr (divisorMajorant_le_sectionFiveSum bt (by omega : 10≤n) gp thin)).trans (upper beyond F w maximal)

end OMA.R_Erdos402_erdos_402_variants_equality_R1_H2_R1.Analytic

namespace OMA.R_Erdos402_erdos_402_variants_equality_R1_H2_R1

/-- Dusart (2010), Theorem 5.2, the k=2, η=0.01 row. -/
def H1 : Prop :=
  ∀ x : ℝ, 7713133853 < x →
    |Chebyshev.theta x - x| < (1/100 : ℝ)*x/(Real.log x)^2

/-- The finite part of Büthe's Theorem 2(b,c), restricted to the integer
arguments needed by the scaled prime windows. -/
def H2 : Prop :=
  (∀ k : ℕ, k ∈ Finset.Icc 400000000 7713133853 →
    (k:ℝ)-Chebyshev.theta k ≤ 1.95*Real.sqrt k) ∧
  (∀ k : ℕ, k ∈ Finset.Icc 50000000 7713133853 → Chebyshev.theta k ≤ (k:ℝ))

/-- The Section 5 divisor-count upper bound for a maximum normalized repeat.
P is the prime window, k counts admissible divisor pairs, and the last
factor weights each prime by its deficit from 2n. -/
def H3 : Prop :=
  ∀ (n : ℕ) (A : Finset ℕ), 2220000600000 < n →
    A.card = n → 0 ∉ A → A.gcd id = 1 →
    (∀ x ∈ A, ∀ q : ℕ, q.Prime → q ∣ x → 2*q ≤ n) →
    (∀ x ∈ A, ∀ y ∈ A, x ≤ x.gcd y * n) →
    let L := Real.log n
    let G : ℝ := if L < 50 then n/(5*L^2) else if L < 2000 then n/(30*L) else 40*n/L^2
    let C : ℝ := if L < 50 then (3.6/10)/L^2 else if L < 2000 then (3.72/60)/L else (20*2.9)/L^2
    let P : Finset ℕ := (Finset.Ioc n (2*n)).filter (fun p : ℕ => p.Prime ∧ 2*(n:ℝ)-2*G ≤ p ∧ (p:ℝ) ≤ 2*n-G)
    let occurs (D : ℕ) := ∃ p ∈ P, ∃ a ∈ Finset.Ioc (p/2) n, ∃ d e : ℕ,
      d < e ∧ a*d ∈ A ∧ (p-a)*d ∈ A ∧ a*e ∈ A ∧ (p-a)*e ∈ A ∧ e/d.gcd e = D
    ∀ D : ℕ, occurs D → (∀ E : ℕ, occurs E → E ≤ D) →
      let k (m : ℕ) := (((Finset.Icc 2 D) ×ˢ (Finset.Icc 2 D)).filter
        (fun z => z.1 < z.2 ∧ z.1*z.2 ∣ m ∧ m*z.2 ≤ n*z.1)).card
      ((∑ p ∈ P, ∑ a ∈ Finset.Ioc (p/2) n, (k a + k (p-a) + k a*k (p-a)) : ℕ):ℝ) ≤
        C * (((∑ p ∈ P, (2*n-p) : ℕ):ℝ) * Real.log D)

theorem main : H1 → H2 → H3 → OMA.R_Erdos402_erdos_402_variants_equality_R1.H2 := by
  intro hd hf hu
  apply Analytic.H2_of_integer_theta_and_sieve hf hd
  intro n A hn F w maximal
  have U := hu n A hn F.1 F.2.1 F.2.2.1 F.2.2.2.1 F.2.2.2.2
  apply U (w.val.2.2.2 / w.val.2.2.1.gcd w.val.2.2.2)
  · obtain ⟨⟨p,a,d,e⟩,hp,ha,hD,hE,lt⟩ := w
    have pos : 0<a := (Nat.zero_le _).trans_lt (Finset.mem_Ioc.mp ha).1
    obtain ⟨ad,bd⟩ := (Analytic.mem_slotMultipliers pos).mp hD
    obtain ⟨ae,be⟩ := (Analytic.mem_slotMultipliers pos).mp hE
    exact ⟨p,hp,a,ha,d,e,lt,ad,bd,ae,be,rfl⟩
  · rintro E ⟨p,hp,a,ha,d,e,lt,ad,bd,ae,be,rfl⟩
    have pos : 0<a := (Nat.zero_le _).trans_lt (Finset.mem_Ioc.mp ha).1
    exact maximal ⟨(p,a,d,e),hp,ha,(Analytic.mem_slotMultipliers pos).mpr ⟨ad,bd⟩,
      (Analytic.mem_slotMultipliers pos).mpr ⟨ae,be⟩,lt⟩

end OMA.R_Erdos402_erdos_402_variants_equality_R1_H2_R1
