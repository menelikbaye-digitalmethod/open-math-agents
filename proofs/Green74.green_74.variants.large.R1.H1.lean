import OMAReductions.R_Green74_green_74_variants_large_R1

/-!
Take a large integer sphere layer in the grid. Evaluate each point as the coefficient
vector of a polynomial at three elements of the field of order p². A choice of the
three evaluation points separates a large subset of the layer. On this subset, fix
the value of x² - D y² - z, where x, y, z are the three evaluations and D is a
nonsquare.

Five coplanar points on the sphere would lie on a circle. In affine coordinates
based on the first three points, the sphere and the norm graph give proportional
binary quadratic forms. The sphere form has nonzero discriminant from the prime
field, hence a square discriminant in the quadratic extension. The norm form has
discriminant equal to D times a square. This forces the first two points to have
identical evaluations, contrary to the separation property.
-/

namespace GreenSeed

section
variable {K : Type*} [Field K]

lemma proportional
    {a b c d e f A B C X Y Z : K}
    (hm : a*e-d*b ≠ 0) (hC : C ≠ 0)
    (h₁ : a*A+b*B+c*C=0) (h₂ : d*A+e*B+f*C=0)
    (h₃ : a*X+b*Y+c*Z=0) (h₄ : d*X+e*Y+f*Z=0) :
    ∃ k, X=k*A ∧ Y=k*B ∧ Z=k*C := by
  refine ⟨Z/C, ?_, ?_, by field_simp⟩
  · field_simp
    apply (mul_right_cancel₀ hm)
    linear_combination e*C*h₃ - b*C*h₄ - e*Z*h₁ + b*Z*h₂
  · field_simp
    apply (mul_right_cancel₀ hm)
    linear_combination a*C*h₄ - d*C*h₃ - a*Z*h₂ + d*Z*h₁

lemma binary_zero {D x y : K} (hn : ¬ IsSquare D)
    (h : x^2 - D*y^2=0) : x=0 ∧ y=0 := by
  by_cases hy : y=0
  · subst y
    simpa using h
  · exfalso
    apply hn
    refine ⟨x/y, ?_⟩
    field_simp
    linear_combination -h

lemma collapse {D u v w z A B C X Y Z : K}
    (hn : ¬ IsSquare D) (hs : IsSquare (B^2-4*A*C))
    (hd : B^2-4*A*C ≠ 0)
    (hx : X=u^2-D*w^2) (hy : Y=2*(u*v-D*w*z)) (hz : Z=v^2-D*z^2)
    (hk : ∃ k, X=k*A ∧ Y=k*B ∧ Z=k*C) :
    u=0 ∧ w=0 ∧ v=0 ∧ z=0 := by
  obtain ⟨k,hr,ht,hq⟩ := hk
  have h : (2*(u*z-v*w))^2*D = k^2*(B^2-4*A*C) := by
    calc
      _ = Y^2-4*X*Z := by rw [hx,hy,hz]; ring
      _ = _ := by rw [hr,ht,hq]; ring
  have h0 : k=0 := by
    by_contra hk
    have hden : 2*(u*z-v*w) ≠ 0 := by
      intro he
      rw [he,zero_pow (by decide),zero_mul] at h
      exact (mul_ne_zero (pow_ne_zero _ hk) hd) h.symm
    obtain ⟨t,ht⟩ := hs
    apply hn
    refine ⟨k*t/(2*(u*z-v*w)), ?_⟩
    rw [ht] at h
    generalize 2*(u*z-v*w) = g at h hden ⊢
    field_simp
    linear_combination h
  have h1 := binary_zero hn (show u^2-D*w^2=0 by rw [← hx,hr,h0,zero_mul])
  have h2 := binary_zero hn (show v^2-D*z^2=0 by rw [← hz,hq,h0,zero_mul])
  exact ⟨h1.1,h1.2,h2⟩

def normGraph (D x y l : K) := x^2-D*y^2-l

lemma graph_eq {D x y l u v w z i j s t c : K}
    (h0 : normGraph D x y l = c)
    (h1 : normGraph D (x+u) (y+w) (l+i) = c)
    (h2 : normGraph D (x+v) (y+z) (l+j) = c)
    (hp : normGraph D (x+s*u+t*v) (y+s*w+t*z) (l+s*i+t*j) = c) :
    (s^2-s)*(u^2-D*w^2) + s*t*(2*(u*v-D*w*z)) + (t^2-t)*(v^2-D*z^2) = 0 := by
  unfold normGraph at *
  linear_combination hp - s*h1 - t*h2 + (s+t-1)*h0

lemma graph_collapse {D x y l u v w z i j s t a b c A B C : K}
    (hn : ¬IsSquare D) (hs : IsSquare (B^2-4*A*C)) (hd : B^2-4*A*C ≠ 0) (hC : C ≠ 0)
    (hm : (s^2-s)*(a*b)-(a^2-a)*(s*t) ≠ 0)
    (h₁ : (s^2-s)*A + s*t*B + (t^2-t)*C = 0)
    (h₂ : (a^2-a)*A + a*b*B + (b^2-b)*C = 0)
    (h0 : normGraph D x y l = c)
    (h1 : normGraph D (x+u) (y+w) (l+i) = c)
    (h2 : normGraph D (x+v) (y+z) (l+j) = c)
    (h3 : normGraph D (x+s*u+t*v) (y+s*w+t*z) (l+s*i+t*j) = c)
    (h4 : normGraph D (x+a*u+b*v) (y+a*w+b*z) (l+a*i+b*j) = c) :
    u=0 ∧ w=0 ∧ i=0 := by
  obtain ⟨hu,hw,hv,hz⟩ := collapse hn hs hd rfl rfl rfl
    (proportional hm hC h₁ h₂ (graph_eq h0 h1 h2 h3) (graph_eq h0 h1 h2 h4))
  refine ⟨hu,hw,?_⟩
  simp [hu,hw,normGraph] at h0 h1
  linear_combination h0-h1

end

lemma square_base {p : ℕ} [Fact p.Prime] (hp : 2 < p) (x : ZMod p) :
    IsSquare (algebraMap (ZMod p) (GaloisField p 2) x) := by
  classical
  let K := GaloisField p 2
  let : Fintype K := Fintype.ofFinite K
  have hc : Fintype.card K = p^2 := by
    rw [← Nat.card_eq_fintype_card]
    apply GaloisField.card
    decide
  by_cases hx : x=0
  · simp [hx]
  have hn : algebraMap (ZMod p) K x ≠ 0 := (map_ne_zero _).mpr hx
  apply (FiniteField.isSquare_iff (F := K) (by rw [ringChar.eq K p]; omega) hn).mpr
  rw [hc, ← map_pow]
  have he : p^2/2 = (p-1)*((p+1)/2) := by
    obtain ⟨q,hq⟩ := (Fact.out : p.Prime).odd_of_ne_two (by omega)
    subst p
    rw [show (2*q+1)^2 = 2*(2*q*(q+1))+1 by ring]
    rw [show (2*q+1-1) = 2*q by omega, show (2*q+1+1)/2 = q+1 by omega]
    omega
  rw [he,pow_mul,ZMod.pow_card_sub_one_eq_one hx,one_pow,map_one]

open Finset

/-- Discard points that share their value under a map chosen from a finite family. -/
lemma prune {I H V : Type*} [DecidableEq I] [DecidableEq H] [DecidableEq V]
    [Fintype H] [Nonempty H] (S : Finset I) (f : H → I → V) (b m : ℕ)
    (hcol : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → (univ.filter (fun a => f a x = f a y)).card ≤ b)
    (hsize : S.card=2*m) (hh : 2*S.card*b ≤ Fintype.card H) :
    ∃ a, ∃ T : Finset I, T ⊆ S ∧ m ≤ T.card ∧ Set.InjOn (f a) T := by
  classical
  let bad (x : I) := (S.erase x).biUnion fun y => univ.filter (fun a => f a x=f a y)
  have hb (x : I) (hx : x ∈ S) : (bad x).card ≤ S.card*b := by
    calc
      _ ≤ ∑ y ∈ S.erase x, (univ.filter (fun a => f a x=f a y)).card := card_biUnion_le
      _ ≤ ∑ _ ∈ S.erase x, b := sum_le_sum fun y hy =>
        hcol x hx y (mem_of_mem_erase hy) (ne_of_mem_erase hy).symm
      _ ≤ _ := by simpa using Nat.mul_le_mul_right b (card_le_card (erase_subset x S))
  let T (a : H) := S.filter (fun x => a ∉ bad x)
  have hsum : ∑ a : H, (T a).card = ∑ x ∈ S, (univ \ bad x).card := by
    simp only [T, Finset.card_filter]
    rw [sum_comm]
    apply sum_congr rfl
    intro x hx
    rw [← card_filter]
    congr 1
    ext a
    simp
  have hlow : Fintype.card H * m ≤ ∑ a : H, (T a).card := by
    rw [hsum]
    calc
      _ ≤ 2*m*(Fintype.card H - S.card*b) := by
        rw [mul_comm (Fintype.card H), mul_comm 2, mul_assoc]
        gcongr
        rw [mul_assoc] at hh
        omega
      _ = ∑ _ ∈ S, (Fintype.card H-S.card*b) := by simp [hsize]
      _ ≤ _ := sum_le_sum fun x hx => by
        rw [card_sdiff_of_subset (subset_univ _), card_univ]
        exact Nat.sub_le_sub_left (hb x hx) _
  obtain ⟨a,_,ha⟩ := exists_le_of_sum_le (s := (univ : Finset H)) (f := fun _ => m)
    (g := fun a => (T a).card) univ_nonempty (by simpa using hlow)
  refine ⟨a,T a,filter_subset _ _,ha,?_⟩
  intro x hx y hy hxy
  by_contra hne
  exact (mem_filter.mp hx).2 (mem_biUnion.mpr
    ⟨y,mem_erase.mpr ⟨Ne.symm hne,(mem_filter.mp hy).1⟩,by simp [hxy]⟩)

def hashAt {K : Type*} [Field K] [DecidableEq K] {d : ℕ} (a : Fin 3 → K)
    (v : Fin d → K) (j : Fin 3) : K := ∑ i, v i * a j ^ (i : ℕ)

lemma hash_poly {K : Type*} [Field K] [DecidableEq K] {d : ℕ} (a : Fin 3 → K)
    (v : Fin d → K) (j : Fin 3) : hashAt a v j = (Polynomial.ofFn d v).eval (a j) := by
  simp [hashAt, Polynomial.ofFn_eq_sum_monomial, Polynomial.eval_finsetSum, Polynomial.eval_monomial]

/-- Distinct coefficient vectors can agree at only a bounded number of evaluation triples. -/
lemma hash_count {K : Type*} [Field K] [Fintype K] [DecidableEq K] {d : ℕ}
    (hd : 0 < d) {x y : Fin d → K} (hne : x ≠ y) :
    (univ.filter (fun a => hashAt a x = hashAt a y)).card ≤ d^3 := by
  classical
  let e := Polynomial.ofFn d x - Polynomial.ofFn d y
  have h : e ≠ 0 := sub_ne_zero.mpr (fun he => hne (Polynomial.injective_ofFn _ he))
  let roots := e.roots.toFinset
  calc
    _ ≤ (Fintype.piFinset fun _ : Fin 3 => roots).card := by
      apply card_le_card
      intro a ha
      apply Fintype.mem_piFinset.mpr
      intro j
      have hj := congrFun (mem_filter.mp ha).2 j
      rw [hash_poly, hash_poly] at hj
      simpa [roots, Polynomial.mem_roots h, Polynomial.IsRoot, e, hashAt,sub_eq_zero] using (show (Polynomial.ofFn d x).eval (a j) = (Polynomial.ofFn d y).eval (a j) from hj)
    _ = roots.card^3 := by simp
    _ ≤ _ := by
      gcongr
      exact (Multiset.toFinset_card_le _).trans
        ((Polynomial.card_roots' _).trans ((Polynomial.natDegree_sub_le _ _).trans
        (max_le (Polynomial.ofFn_natDegree_lt hd _).le (Polynomial.ofFn_natDegree_lt hd _).le)))


abbrev Pt := Fin 295 → ℕ

def radiusSq (x : Pt) := ∑ i, (x i)^2

/-- A prime of order N^49 leaves room for both the collision bound and the final fiber. -/
lemma parameters (N : ℕ) (hN : 10^35 ≤ N) :
    ∃ p : ℕ, p.Prime ∧ 10^12*N^16 < p ∧
      (295*N^2+1)*(2*(p^2*N^195)) ≤ N^295 ∧
      2*(2*(p^2*N^195))*295^3 ≤ (p^2)^3 := by
  have hpos : 1 ≤ N := by omega
  have h49 : 1000 ≤ N^49 := by calc
    _ ≤ N := by omega
    _ ≤ _ := Nat.le_self_pow (by decide) _
  obtain ⟨p,hp,hlo,hhi⟩ := Nat.exists_prime_lt_and_le_two_mul (N^49/1000) (by omega)
  have h₁ : N^49 ≤ 1000*p := by omega
  have h₂ : 500*p ≤ N^49 := by omega
  refine ⟨p,hp,?_,?_,?_⟩
  · have h1 : 10^15 < N^33 := by
      calc
        _ < N := by omega
        _ ≤ _ := Nat.le_self_pow (by decide) _
    have := Nat.mul_lt_mul_of_pos_left h1 (pow_pos hpos 16)
    rw [← pow_add] at this
    norm_num1 at this
    omega
  · have h : 295*N^2+1 ≤ 296*N^2 := by nlinarith [pow_pos (show 0 < N by omega) 2]
    calc
      _ ≤ (296*N^2)*(2*(p^2*N^195)) := by gcongr
      _ ≤ N^2 * (500*p)^2 * N^195 := by ring_nf; gcongr; norm_num
      _ ≤ N^2 * (N^49)^2 * N^195 := by gcongr
      _ = _ := by ring
  · have h : (4*295^3*1000^4) ≤ N := by omega
    have hb : (4*295^3*N^195)*1000^4 ≤ (1000*p)^4 := by
      calc
        _ = (4*295^3*1000^4)*N^195 := by ring
        _ ≤ N*N^195 := by gcongr
        _ = (N^49)^4 := by ring
        _ ≤ _ := by gcongr
    rw [mul_pow] at hb
    have hh : 4*295^3*N^195 ≤ p^4 := by
      rw [mul_comm (1000^4)] at hb
      exact Nat.le_of_mul_le_mul_right hb (by norm_num)
    calc
      _ = p^2*(4*295^3*N^195) := by ring
      _ ≤ p^2*p^4 := by gcongr
      _ = _ := by ring

/-- Select a sphere layer, a separated subset, and a fiber of the norm graph. -/
lemma pack (N p : ℕ) [Fact p.Prime] (hp : N < p)
    (hs : (295*N^2+1)*(2*(p^2*N^195)) ≤ N^295)
    (hc : 2*(2*(p^2*N^195))*295^3 ≤ (p^2)^3)
    [Fintype (GaloisField p 2)] [DecidableEq (GaloisField p 2)]
    (D : GaloisField p 2) :
    ∃ (A : Finset Pt) (r : ℕ) (a : Fin 3 → GaloisField p 2) (c : GaloisField p 2),
      A ⊆ Fintype.piFinset (fun _ => Icc 1 N) ∧ N^195 ≤ A.card ∧
      Set.InjOn (fun x : Pt => hashAt a (fun i => (x i : GaloisField p 2))) A ∧
      ∀ x ∈ A, radiusSq x=r ∧
        let h := hashAt a (fun i => (x i : GaloisField p 2))
        normGraph D (h 0) (h 1) (h 2) = c := by
  classical
  let K := GaloisField p 2
  have hK : Fintype.card K = p^2 := by rw [← Nat.card_eq_fintype_card]; exact GaloisField.card _ _ (by decide)
  let G : Finset Pt := Fintype.piFinset fun _ => Icc 1 N
  have bound {x : Pt} (hx : x ∈ G) (i) : x i ≤ N := (mem_Icc.mp (Fintype.mem_piFinset.mp hx i)).2
  have hr (x) (hx : x ∈ G) : radiusSq x ∈ range (295*N^2+1) := by
    apply mem_range.mpr
    apply Nat.lt_succ_of_le
    calc
      _ ≤ ∑ _ : Fin 295, N^2 := sum_le_sum fun i _ => Nat.pow_le_pow_left (bound hx i) _
      _ = _ := by simp
  obtain ⟨r,_,hcard⟩ := exists_le_card_fiber_of_mul_le_card_of_maps_to hr
    (nonempty_range_iff.mpr (by omega)) (by simpa [G] using hs)
  obtain ⟨S,hS,hsize⟩ := exists_subset_card_eq hcard
  let key (a : Fin 3 → K) (x : Pt) := hashAt a (fun i => (x i : K))
  have hcol (x) (hx : x ∈ S) (y) (hy : y ∈ S) (hne : x ≠ y) :
      (univ.filter (fun a => key a x = key a y)).card ≤ 295^3 := by
    apply hash_count (by decide)
    intro he
    apply hne
    funext i
    have hp' : (x i : ZMod p) = (y i : ZMod p) := by
      apply (algebraMap (ZMod p) K).injective
      simpa using congrFun he i
    have hh := congrArg ZMod.val hp'
    simpa [ZMod.val_natCast, Nat.mod_eq_of_lt ((bound (mem_filter.mp (hS hx)).1 i).trans_lt hp),
      Nat.mod_eq_of_lt ((bound (mem_filter.mp (hS hy)).1 i).trans_lt hp)] using hh
  obtain ⟨a,T,hT,ht,hi⟩ := prune S key (295^3) (p^2*N^195) hcol hsize (by simpa [hsize,hK] using hc)
  change Fintype.card (GaloisField p 2) = p^2 at hK
  let col (x : Pt) := normGraph D (key a x 0) (key a x 1) (key a x 2)
  obtain ⟨c,_,hA⟩ := exists_le_card_fiber_of_mul_le_card_of_maps_to
    (n := N^195) (fun x (_ : x ∈ T) => mem_univ (col x)) univ_nonempty (by simpa [hK] using ht)
  refine ⟨T.filter (fun x => col x = c),r,a,c,?_,hA,hi.mono (filter_subset _ _),?_⟩
  · intro x hx
    exact (mem_filter.mp (hS (hT (mem_filter.mp hx).1))).1
  · intro x hx
    exact ⟨(mem_filter.mp (hS (hT (mem_filter.mp hx).1))).2,(mem_filter.mp hx).2⟩

open Matrix

lemma sphere_pair {d : ℕ} {o x y : Fin d → ℝ}
    (hx : x ⬝ᵥ x=o ⬝ᵥ o) (hy : y ⬝ᵥ y=o ⬝ᵥ o)
    (h1 : x ≠ o) (h2 : y ≠ o) (h3 : y ≠ x) :
    LinearIndependent ℝ ![x-o,y-o] := by
  let u := x-o
  have hu : u ≠ 0 := sub_ne_zero.mpr h1
  apply (LinearIndependent.pair_iff' hu).mpr
  intro t he
  have hxt : x = o+u := by simp [u]
  have hyt : y = o+t • u := by rw [he]; abel
  rw [hxt] at hx
  rw [hyt] at hy
  simp only [add_dotProduct,dotProduct_add,smul_dotProduct,dotProduct_smul,smul_eq_mul] at hx hy
  have h : t*(t-1)*(u ⬝ᵥ u)=0 := by linear_combination hy-t*hx
  rcases mul_eq_zero.mp h with h|h
  · rcases mul_eq_zero.mp h with h|h
    · exact h2 (by simpa [h] using hyt)
    · exact h3 (by simpa [sub_eq_zero.mp h,← hxt] using hyt)
  · exact hu (dotProduct_self_eq_zero.mp h)

lemma some_minor {d : ℕ} {u v : Fin d → ℝ} (hi : LinearIndependent ℝ ![u,v]) :
    ∃ i j, u i*v j-u j*v i ≠ 0 := by
  by_contra! h
  have hn : u ≠ 0 := hi.ne_zero 0
  obtain ⟨i,hi'⟩ : ∃ i, u i ≠ 0 := by simpa [funext_iff] using hn
  apply (LinearIndependent.pair_iff' hn).mp hi (v i/u i)
  funext j
  change v i/u i*u j=v j
  field_simp
  linear_combination -(h i j)

lemma plane_span {d : ℕ} (s : Set (Fin d → ℝ)) {o x y : Fin d → ℝ}
    (hc : Coplanar ℝ s) (ho : o ∈ s) (hx : x ∈ s) (hy : y ∈ s)
    (hp : LinearIndependent ℝ ![x-o,y-o]) {z : Fin d → ℝ} (hz : z ∈ s) :
    ∃ a b : ℝ, a • (x-o)+b • (y-o)=z-o := by
  apply Submodule.mem_span_pair.mp
  have he : Submodule.span ℝ {x-o,y-o} = vectorSpan ℝ s := by
    apply Submodule.eq_of_le_of_finrank_le
    · apply Submodule.span_le.mpr
      rw [Set.insert_subset_iff, Set.singleton_subset_iff]
      exact ⟨vsub_mem_vectorSpan ℝ hx ho, vsub_mem_vectorSpan ℝ hy ho⟩
    · have hr : Set.range (![x-o,y-o] : Fin 2 → Fin d → ℝ) = {x-o,y-o} := by
        ext a
        simp [or_comm]
      apply hc.finrank_le_two.trans
      rw [← hr,finrank_span_eq_card hp]
      simp
  rw [he]
  exact vsub_mem_vectorSpan ℝ hz ho

def ivec (x : Pt) (i : Fin 295) : ℤ := x i

def bracket {R : Type*} [Ring R] {d : ℕ} (i j : Fin d) (u v : Fin d → R) :=
  u i*v j-u j*v i

set_option maxRecDepth 2000 in
/-- Integral affine coordinates for a coplanar five-tuple on a sphere, with common denominator D. -/
lemma frame (f : Fin 5 → Pt) (hinj : Function.Injective f)
    (rad : ∀ j, radiusSq (f j)=radiusSq (f 0))
    (hc : Coplanar ℝ (Set.range (fun j => Green74.embed (f j)))) :
    ∃ i j : Fin 295,
      let w (k : Fin 5) := ivec (f k)-ivec (f 0)
      let D := bracket i j (w 1) (w 2)
      let S (k : Fin 5) := bracket i j (w k) (w 2)
      let T (k : Fin 5) := bracket i j (w 1) (w k)
      D ≠ 0 ∧ (∀ k l, D*w k l = S k*w 1 l + T k*w 2 l) ∧
      S 3*S 4*((S 3-D)*T 4-(S 4-D)*T 3) ≠ 0 := by
  let F (k : Fin 5) := Green74.embed (f k)
  have hi : Function.Injective F := by
    intro k l h
    apply hinj
    funext i
    have hh := congrFun h i
    change (f k i : ℝ)=(f l i : ℝ) at hh
    exact_mod_cast hh
  have hrad (k l : Fin 5) : F k ⬝ᵥ F k = F l ⬝ᵥ F l := by
    have h := (rad k).trans (rad l).symm
    simpa only [F,Green74.embed,dotProduct,radiusSq,pow_two,Nat.cast_sum,Nat.cast_mul] using (congrArg (Nat.cast : ℕ → ℝ) h)
  have hli {o x y : Fin 5} (hxo : x ≠ o) (hyo : y ≠ o) (hyx : y ≠ x) :=
    sphere_pair (hrad x o) (hrad y o) (hi.ne hxo) (hi.ne hyo) (hi.ne hyx)
  have h12 := hli (show (1 : Fin 5) ≠ 0 by decide) (show (2 : Fin 5) ≠ 0 by decide) (by decide)
  let W (k : Fin 5) := F k-F 0
  obtain ⟨i,j,hD⟩ := some_minor h12
  let d := bracket i j (W 1) (W 2)
  let s (k : Fin 5) := bracket i j (W k) (W 2)
  let t (k : Fin 5) := bracket i j (W 1) (W k)
  change d ≠ 0 at hD
  have rel (k : Fin 5) (l : Fin 295) : d*W k l=s k*W 1 l+t k*W 2 l := by
    obtain ⟨a,b,h⟩ := plane_span _ hc (Set.mem_range_self 0) (Set.mem_range_self 1)
      (Set.mem_range_self 2) h12 (Set.mem_range_self k)
    have e (n) : W k n = a*W 1 n+b*W 2 n := (congrFun h n).symm
    dsimp only [d,s,t,bracket]
    rw [e i,e j,e l]
    ring
  have ncol {o x y : Fin 5} (hxo : x ≠ o) (hyo : y ≠ o) (hyx : y ≠ x) :
      (s x-s o)*(t y-t o)-(s y-s o)*(t x-t o) ≠ 0 := by
    intro hh
    obtain ⟨l,m,hlm⟩ := some_minor (hli hxo hyo hyx)
    apply hlm
    have e (a b : Fin 5) (n) : d*(F a n-F b n) =
        (s a-s b)*W 1 n+(t a-t b)*W 2 n := by
      have eqn : F a n-F b n = W a n-W b n := by change _ = (F a n - F 0 n)-(F b n - F 0 n); ring
      rw [eqn]
      linear_combination rel a n - rel b n
    apply (mul_left_cancel₀ (mul_ne_zero hD hD))
    change d*d*((F x l-F o l)*(F y m-F o m)-(F x m-F o m)*(F y l-F o l))=d*d*0
    calc
      _ = (d*(F x l-F o l))*(d*(F y m-F o m))-(d*(F x m-F o m))*(d*(F y l-F o l)) := by ring
      _ = _ := by rw [e,e,e,e]; linear_combination (W 1 l*W 2 m-W 1 m*W 2 l)*hh
  have s0 : s 0=0 := by simp [s,W,bracket]
  have t0 : t 0=0 := by simp [t,W,bracket]
  have s1 : s 1=d := rfl
  have t1 : t 1=0 := by dsimp [t,bracket]; ring
  have s2 : s 2=0 := by dsimp [s,bracket]; ring
  have t2 : t 2=d := rfl
  have sn (k : Fin 5) (hk : k ≠ 0) (hk' : k ≠ 2) : s k ≠ 0 := by
    have h := ncol (show (2 : Fin 5) ≠ 0 by decide) hk hk'
    intro hz
    simp [s0,t0,s2,hz] at h
  have det := ncol (show (3 : Fin 5) ≠ 1 by decide) (show (4 : Fin 5) ≠ 1 by decide) (by decide)
  rw [s1,t1,sub_zero,sub_zero] at det
  have prod := mul_ne_zero (mul_ne_zero (sn 3 (by decide) (by decide)) (sn 4 (by decide) (by decide))) det
  refine ⟨i,j,?_,?_,?_⟩
  · dsimp [d,W,F,Green74.embed,bracket] at hD
    dsimp [ivec,bracket]
    exact_mod_cast hD
  · intro k l
    have h := rel k l
    dsimp [d,s,t,W,F,Green74.embed,bracket] at h
    dsimp [ivec,bracket]
    exact_mod_cast h
  · dsimp [d,s,t,W,F,Green74.embed,bracket] at prod
    dsimp [ivec,bracket]
    exact_mod_cast prod


/-- The quadratic equation of the sphere in the integral affine coordinates. -/
lemma circle_form {n : ℕ} (o u v w : Fin n → ℤ) {D s t : ℤ}
    (sphere : ∀ x ∈ ({u,v,w} : Finset (Fin n → ℤ)), (o+x) ⬝ᵥ (o+x)=o ⬝ᵥ o)
    (rel : D • w = s • u + t • v) :
    (s^2-D*s)*(u ⬝ᵥ u)+(s*t)*(2*(u ⬝ᵥ v))+(t^2-D*t)*(v ⬝ᵥ v)=0 := by
  have hu := sphere u (by simp)
  have hv := sphere v (by simp)
  have hw := sphere w (by simp)
  have h1 := congrArg (fun x => o ⬝ᵥ x) rel
  have h2 := congrArg (fun x => x ⬝ᵥ x) rel
  simp only [add_dotProduct,dotProduct_add,smul_dotProduct,dotProduct_smul,smul_eq_mul,
    dotProduct_comm u o,dotProduct_comm v o,dotProduct_comm w o,dotProduct_comm v u] at *
  linear_combination D^2*hw-D*s*hu-D*t*hv-h2-2*D*h1

lemma gram_regular {n : ℕ} (i j : Fin n) (u v : Fin n → ℤ)
    (hn : bracket i j u v ≠ 0) :
    (2*(u ⬝ᵥ v))^2-4*(u ⬝ᵥ u)*(v ⬝ᵥ v) ≠ 0 ∧ v ⬝ᵥ v ≠ 0 := by
  have hu : u ⬝ᵥ u ≠ 0 := by
    intro he
    rw [dotProduct_self_eq_zero] at he
    simp [bracket,he] at hn
  constructor
  · intro he
    let w := (u ⬝ᵥ u) • v - (u ⬝ᵥ v) • u
    have hw : w ⬝ᵥ w=0 := by
      dsimp only [w]
      simp only [sub_dotProduct,dotProduct_sub,smul_dotProduct,dotProduct_smul,smul_eq_mul,
        dotProduct_comm v u]
      nlinarith only [congrArg (fun x : ℤ => x*(u ⬝ᵥ u)) he]
    have hw' := dotProduct_self_eq_zero.mp hw
    have e (k) : (u ⬝ᵥ u)*v k-(u ⬝ᵥ v)*u k=0 := congrFun hw' k
    apply hn
    apply mul_left_cancel₀ hu
    dsimp [bracket]
    linear_combination u i*e j - u j*e i
  · intro he
    rw [dotProduct_self_eq_zero] at he
    simp [bracket,he] at hn

lemma abs_bracket {n : ℕ} {H : ℤ} (i j : Fin n) (u v : Fin n → ℤ)
    (hu : ∀ k, |u k| ≤ H) (hv : ∀ k, |v k| ≤ H) :
    |bracket i j u v| ≤ 2*H^2 := by
  have hH := (abs_nonneg (u i)).trans (hu i)
  calc
    _ ≤ |u i*v j|+|u j*v i| := abs_sub _ _
    _ ≤ H*H+H*H := by simp only [abs_mul]; gcongr <;> first | apply hu | apply hv
    _ = _ := by ring

lemma abs_dot {H : ℤ} (u v : Fin 295 → ℤ)
    (hu : ∀ k, |u k| ≤ H) (hv : ∀ k, |v k| ≤ H) : |u ⬝ᵥ v| ≤ 295*H^2 := by
  have hH := (abs_nonneg (u 0)).trans (hu 0)
  calc
    _ ≤ ∑ k, |u k*v k| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _ : Fin 295, H*H := by
      apply sum_le_sum
      intro k _
      rw [abs_mul]
      gcongr <;> first | apply hu | apply hv
    _ = _ := by simp; ring

lemma small_cast {p : ℕ} [Fact p.Prime] {z : ℤ} (hz : z ≠ 0) (hb : |z| < p) :
    (z : GaloisField p 2) ≠ 0 := by
  intro h
  have hh : (z : ZMod p)=0 := by
    apply (algebraMap (ZMod p) (GaloisField p 2)).injective
    simpa using h
  apply hz
  apply Int.eq_zero_of_dvd_of_natAbs_lt_natAbs ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp hh)
  exact_mod_cast (show (z.natAbs : ℤ)<p by simpa using hb)

lemma bound_prod {s a D t b H : ℤ} (hs : |s| ≤ H) (ha : |a| ≤ H)
    (hD : |D| ≤ H) (ht : |t| ≤ H) (hb : |b| ≤ H) :
    |s*a*((s-D)*b-(a-D)*t)| ≤ 4*H^4 := by
  have hp := (abs_nonneg s).trans hs
  have h (x : ℤ) (hx : |x| ≤ H) : |x-D| ≤ H+H := (abs_sub _ _).trans (add_le_add hx hD)
  calc
    _ = |s| * |a| * |(s-D)*b-(a-D)*t| := by simp [abs_mul]
    _ ≤ H*H*((H+H)*H+(H+H)*H) := by
      have h1 := abs_sub ((s-D)*b) ((a-D)*t)
      rw [abs_mul,abs_mul] at h1
      gcongr
      exact h1.trans (add_le_add (mul_le_mul (h _ hs) hb (abs_nonneg _) (by omega))
        (mul_le_mul (h _ ha) ht (abs_nonneg _) (by omega)))
    _ = _ := by ring

lemma bound_disc {A B C H : ℤ} (ha : |A| ≤ H) (hb : |B| ≤ H) (hc : |C| ≤ H) :
    |(2*B)^2-4*A*C| ≤ 8*H^2 := by
  have hp := (abs_nonneg _).trans ha
  calc
    _ ≤ |(2*B)^2|+|4*A*C| := abs_sub _ _
    _ ≤ (2*H)^2+4*H*H := by simp only [abs_pow,abs_mul]; norm_num; gcongr
    _ = _ := by ring

set_option maxRecDepth 2500 in
set_option maxHeartbeats 1600000 in
lemma exclude {N p : ℕ} [Fact p.Prime] [DecidableEq (GaloisField p 2)]
    (hN : 1 ≤ N) (hp : 10^12*N^16 < p) (hp' : 2 < p)
    (A : Finset Pt) (r : ℕ) (a : Fin 3 → GaloisField p 2) (c D : GaloisField p 2)
    (hn : ¬IsSquare D)
    (hgrid : A ⊆ Fintype.piFinset (fun _ => Icc 1 N))
    (hi : Set.InjOn (fun x : Pt => hashAt a (fun i => (x i : GaloisField p 2))) A)
    (ha : ∀ x ∈ A, radiusSq x=r ∧
        let h := hashAt a (fun i => (x i : GaloisField p 2))
        normGraph D (h 0) (h 1) (h 2) = c) : Green74.NoFiveCoplanar A := by
  classical
  intro B hB h5 hc
  let e := (B.equivFinOfCardEq h5).symm
  let f (k : Fin 5) : Pt := e k
  have hf (k) : f k ∈ A := hB (e k).property
  have hf' : Function.Injective f := Subtype.val_injective.comp e.injective
  obtain ⟨i,j,hframe⟩ := frame f hf' (fun k => (ha _ (hf k)).1.trans (ha _ (hf 0)).1.symm)
    (hc.subset (by rintro _ ⟨k,rfl⟩; exact ⟨_,(e k).property,rfl⟩))
  let w (k : Fin 5) := ivec (f k)-ivec (f 0)
  let L := bracket i j (w 1) (w 2)
  let S (k : Fin 5) := bracket i j (w k) (w 2)
  let T (k : Fin 5) := bracket i j (w 1) (w k)
  let q := w 1 ⬝ᵥ w 1
  let b := w 1 ⬝ᵥ w 2
  let v := w 2 ⬝ᵥ w 2
  change L ≠ 0 ∧ (∀ k l, L*w k l=S k*w 1 l+T k*w 2 l) ∧
    S 3*S 4*((S 3-L)*T 4-(S 4-L)*T 3) ≠ 0 at hframe
  obtain ⟨hL,rel,hminor⟩ := hframe
  have hg := gram_regular i j (w 1) (w 2) hL
  change (2*b)^2-4*q*v ≠ 0 ∧ v ≠ 0 at hg
  have hbnd (k n) : |w k n| ≤ N := by
    have g (t) := (mem_Icc.mp (Fintype.mem_piFinset.mp (hgrid (hf t)) n)).2
    change |(f k n : ℤ)-(f 0 n : ℤ)| ≤ N
    rw [abs_le]
    have := g k
    have := g 0
    omega
  have BL : |L| ≤ 2*(N:ℤ)^2 := abs_bracket _ _ _ _ (hbnd _) (hbnd _)
  have BS (k) : |S k| ≤ 2*(N:ℤ)^2 := abs_bracket _ _ _ _ (hbnd _) (hbnd _)
  have BT (k) : |T k| ≤ 2*(N:ℤ)^2 := abs_bracket _ _ _ _ (hbnd _) (hbnd _)
  have BV : |v| ≤ 295*(N:ℤ)^2 := abs_dot _ _ (hbnd _) (hbnd _)
  have BX := bound_disc (abs_dot _ _ (hbnd 1) (hbnd 1)) (abs_dot _ _ (hbnd 1) (hbnd 2)) BV
  have BM := bound_prod (BS 3) (BS 4) BL (BT 3) (BT 4)
  -- The chosen prime exceeds the sizes of all minors needed after reduction.
  have primebound : (10:ℤ)^12*(N:ℤ)^16 < p := by exact_mod_cast hp
  have large (k : ℕ) (hk : k ≤ 16) : (N:ℤ)^k ≤ (N:ℤ)^16 :=
    pow_le_pow_right₀ (by exact_mod_cast hN) hk
  have small {x : ℤ} {k : ℕ} (h : |x| ≤ 10^12*(N:ℤ)^k) (hk : k ≤ 16) (hx : x ≠ 0) :
      (x : GaloisField p 2) ≠ 0 := small_cast hx ((h.trans (mul_le_mul_of_nonneg_left (large k hk) (by norm_num))).trans_lt primebound)
  have nz : (L : (GaloisField p 2)) ≠ 0 := small (BL.trans (by gcongr; norm_num)) (by decide : 2 ≤ 16) hL
  have nv : (v : (GaloisField p 2)) ≠ 0 := small (BV.trans (by gcongr; norm_num)) (by decide : 2 ≤ 16) hg.2
  have nd : (((2*b)^2-4*q*v : ℤ) : (GaloisField p 2)) ≠ 0 := by
    apply small (k := 4) _ (by decide) hg.1
    apply BX.trans
    ring_nf
    gcongr; norm_num
  have nm : ((S 3*S 4*((S 3-L)*T 4-(S 4-L)*T 3) : ℤ) : (GaloisField p 2)) ≠ 0 := by
    apply small (k := 8) _ (by decide) hminor
    apply BM.trans
    ring_nf
    gcongr; norm_num
  let s (k : Fin 5) : (GaloisField p 2) := (S k : (GaloisField p 2)) / (L : (GaloisField p 2))
  let t (k : Fin 5) : (GaloisField p 2) := (T k : (GaloisField p 2)) / (L : (GaloisField p 2))
  have minor : (s 3^2-s 3)*(s 4*t 4)-(s 4^2-s 4)*(s 3*t 3) ≠ 0 := by
    intro he
    apply nm
    push_cast
    dsimp only [s,t] at he
    field_simp [nz] at he
    linear_combination he
  have conic (k : Fin 5) : (s k^2-s k)*(q : (GaloisField p 2))+s k*t k*(2*(b:(GaloisField p 2)))+(t k^2-t k)*(v:(GaloisField p 2))=0 := by
    have he (n : Fin 5) : (ivec (f 0)+w n) ⬝ᵥ (ivec (f 0)+w n)=ivec (f 0) ⬝ᵥ ivec (f 0) := by
      rw [show ivec (f 0)+w n=ivec (f n) by dsimp [w]; abel]
      have hh := (ha _ (hf n)).1.trans (ha _ (hf 0)).1.symm
      simpa only [radiusSq,ivec,dotProduct,pow_two,Nat.cast_sum,Nat.cast_mul] using
        (congrArg (Nat.cast : ℕ → ℤ) hh)
    have hz := circle_form (ivec (f 0)) (w 1) (w 2) (w k) (D:=L) (s:=S k) (t:=T k)
      (by intro x hx; simp only [mem_insert,mem_singleton] at hx; rcases hx with rfl|rfl|rfl <;> apply he)
      (funext (rel k))
    change (S k^2-L*S k)*q + S k*T k*(2*b) + (T k^2-L*T k)*v=0 at hz
    have hh := congrArg (Int.cast : ℤ → (GaloisField p 2)) hz
    push_cast at hh
    dsimp only [s,t]
    field_simp [nz]
    linear_combination hh
  let P (k : Fin 5) (n : Fin 295) : (GaloisField p 2) := f k n
  let h (k : Fin 5) := hashAt a (P k)
  have hh (k) : normGraph D (h k 0) (h k 1) (h k 2)=c := (ha _ (hf k)).2
  have hr (k : Fin 5) (n : Fin 3) : h k n =
      h 0 n+s k*(h 1 n-h 0 n)+t k*(h 2 n-h 0 n) := by
    have eqn : P k=P 0+s k • (P 1-P 0)+t k • (P 2-P 0) := by
      funext m
      change P k m=P 0 m+((S k : (GaloisField p 2))/L)*(P 1 m-P 0 m)+((T k:(GaloisField p 2))/L)*(P 2 m-P 0 m)
      field_simp [nz]
      have he := congrArg (Int.cast : ℤ → (GaloisField p 2)) (rel k m)
      change ((L*((f k m:ℤ)-f 0 m) : ℤ) : (GaloisField p 2))=((S k*((f 1 m:ℤ)-f 0 m)+T k*((f 2 m:ℤ)-f 0 m) : ℤ) : (GaloisField p 2)) at he
      push_cast at he
      dsimp [P]
      linear_combination he
    change hashAt a (P k) n=_
    rw [hash_poly]
    rw [eqn]
    simp [h,hash_poly, Polynomial.eval_add,Polynomial.eval_sub,Polynomial.eval_smul]
  -- The discriminant of the sphere form comes from the prime field.
  have hsquare : IsSquare (((2*b)^2-4*q*v : ℤ) : (GaloisField p 2)) := by
    simpa only [map_intCast] using square_base hp' (((2*b)^2-4*q*v : ℤ) : ZMod p)
  simp only [Int.cast_sub,Int.cast_pow,Int.cast_mul,Int.cast_ofNat] at nd hsquare
  have h1 := hh 1
  have h2 := hh 2
  obtain ⟨hx,hy,hz⟩ := graph_collapse hn hsquare nd nv minor (conic 3) (conic 4) (hh 0)
    (u:=h 1 0-h 0 0) (w:=h 1 1-h 0 1) (i:=h 1 2-h 0 2)
    (v:=h 2 0-h 0 0) (z:=h 2 1-h 0 1) (j:=h 2 2-h 0 2)
    (by simpa using h1) (by simpa using h2)
    (by simpa only [← hr] using hh 3) (by simpa only [← hr] using hh 4)
  have e1 : h 1=h 0 := by
    funext n
    fin_cases n
    · exact sub_eq_zero.mp hx
    · exact sub_eq_zero.mp hy
    · exact sub_eq_zero.mp hz
  exact (by decide : (1 : Fin 5) ≠ 0) (hf' (hi (hf 1) (hf 0) e1))

end GreenSeed

theorem OMA.solution : OMA.R_Green74_green_74_variants_large_R1.H1 := by
  classical
  filter_upwards [Filter.eventually_ge_atTop (10^35)] with N hN
  obtain ⟨p,hpr,hp,hs,hc⟩ := GreenSeed.parameters N hN
  let : Fact p.Prime := ⟨hpr⟩
  have hn : N ≤ N^16 := Nat.le_self_pow (by decide) _
  have hnp : N < p := by omega
  have h2 : 2 < p := by omega
  let : Fintype (GaloisField p 2) := Fintype.ofFinite _
  obtain ⟨D,hD⟩ := FiniteField.exists_nonsquare (F := GaloisField p 2) (by rw [ringChar.eq _ p]; omega)
  obtain ⟨A,r,a,c,hg,hn,hi,ha⟩ := GreenSeed.pack N p hnp hs hc D
  exact hn.trans (OMA.R_Green74_green_74_variants_large_R1.card_bound hg
    (GreenSeed.exclude (by omega) hp h2 A r a c D hD hg hi ha))
