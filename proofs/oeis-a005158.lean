import OMAStatements.S_oeis_a005158
namespace OMA.P_oeis_a005158
open OMA.S_oeis_a005158
open scoped BigOperators
structure QOmega where
  re : ℚ
  im : ℚ
namespace QOmega
lemma ext {x y : QOmega} (h1 : x.re = y.re) (h2 : x.im = y.im) : x = y := by
  cases x; cases y; congr
lemma G9 {x y : QOmega} : x = y ↔ x.re = y.re /\ x.im = y.im :=
  ⟨fun h => by subst h; exact ⟨rfl, rfl⟩, fun ⟨h1, h2⟩ => ext h1 h2⟩
instance : DecidableEq QOmega := fun x y =>
  decidable_of_iff (x.re = y.re /\ x.im = y.im) G9.symm
def ω : QOmega := ⟨0, 1⟩
def norm (x : QOmega) : ℚ := x.re ^ 2 - x.re * x.im + x.im ^ 2
lemma F4 (x : QOmega) : x.norm = 0 ↔ x = ⟨0, 0⟩ := by
  constructor
  . intro h
    have h4 : (2 * x.re - x.im) ^ 2 + 3 * x.im ^ 2 = 0 := by
      unfold norm at h; linarith
    have him : x.im = 0 := by nlinarith [sq_nonneg (2 * x.re - x.im), sq_nonneg x.im]
    have hre : x.re = 0 := by nlinarith [sq_nonneg (2 * x.re - x.im)]
    exact ext hre him
  . intro h; subst h; simp [norm]
instance : Zero QOmega := ⟨⟨0, 0⟩⟩
instance : One QOmega := ⟨⟨1, 0⟩⟩
instance : Add QOmega := ⟨fun x y => ⟨x.re + y.re, x.im + y.im⟩⟩
instance : Neg QOmega := ⟨fun x => ⟨-x.re, -x.im⟩⟩
instance : Sub QOmega := ⟨fun x y => ⟨x.re - y.re, x.im - y.im⟩⟩
instance : Mul QOmega := ⟨fun x y =>
  ⟨x.re * y.re - x.im * y.im, x.re * y.im + x.im * y.re - x.im * y.im⟩⟩
instance : Inv QOmega := ⟨fun x =>
  ⟨(x.re - x.im) / x.norm, -x.im / x.norm⟩⟩
instance : NatCast QOmega := ⟨fun n => ⟨n, 0⟩⟩
instance : IntCast QOmega := ⟨fun n => ⟨n, 0⟩⟩
instance : RatCast QOmega := ⟨fun q => ⟨q, 0⟩⟩
@[simp] private lemma zero_re : (0 : QOmega).re = 0 := rfl
@[simp] private lemma zero_im : (0 : QOmega).im = 0 := rfl
@[simp] private lemma Ga : (1 : QOmega).re = 1 := rfl
@[simp] private lemma Gb : (1 : QOmega).im = 0 := rfl
@[simp] private lemma Gh (x y : QOmega) : (x + y).re = x.re + y.re := rfl
@[simp] private lemma Gi (x y : QOmega) : (x + y).im = x.im + y.im := rfl
@[simp] private lemma Gf (x : QOmega) : (-x).re = -x.re := rfl
@[simp] private lemma Gg (x : QOmega) : (-x).im = -x.im := rfl
@[simp] private lemma sub_re (x y : QOmega) : (x - y).re = x.re - y.re := rfl
@[simp] private lemma Ge (x y : QOmega) : (x - y).im = x.im - y.im := rfl
@[simp] private lemma mul_re (x y : QOmega) : (x * y).re = x.re * y.re - x.im * y.im := rfl
@[simp] private lemma G2 (x y : QOmega) :
    (x * y).im = x.re * y.im + x.im * y.re - x.im * y.im := rfl
@[simp] private lemma F8 (x : QOmega) : x⁻¹.re = (x.re - x.im) / x.norm := rfl
@[simp] private lemma F9 (x : QOmega) : x⁻¹.im = -x.im / x.norm := rfl
@[simp] private lemma natCast_re (n : ℕ) : (n : QOmega).re = n := rfl
@[simp] private lemma natCast_im (n : ℕ) : (n : QOmega).im = 0 := rfl
@[simp] private lemma Fa (n : ℤ) : (n : QOmega).re = n := rfl
@[simp] private lemma Fb (n : ℤ) : (n : QOmega).im = 0 := rfl
@[simp] private lemma Fy (q : ℚ) : (q : QOmega).re = q := rfl
@[simp] private lemma Fz (q : ℚ) : (q : QOmega).im = 0 := rfl
@[simp] private lemma ω_re : ω.re = 0 := rfl
@[simp] private lemma ω_im : ω.im = 1 := rfl
instance : Field QOmega where
  add_assoc a b c := ext (by simp; ring) (by simp; ring)
  zero_add a := ext (by simp) (by simp)
  add_zero a := ext (by simp) (by simp)
  nsmul := nsmulRec
  zsmul := zsmulRec
  neg_add_cancel a := ext (by simp) (by simp)
  add_comm a b := ext (by simp; ring) (by simp; ring)
  sub_eq_add_neg a b := ext (by simp; ring) (by simp; ring)
  mul_assoc a b c := ext (by simp; ring) (by simp; ring)
  zero_mul a := ext (by simp) (by simp)
  mul_zero a := ext (by simp) (by simp)
  one_mul a := ext (by simp) (by simp)
  mul_one a := ext (by simp) (by simp)
  left_distrib a b c := ext (by simp; ring) (by simp; ring)
  right_distrib a b c := ext (by simp; ring) (by simp; ring)
  mul_comm a b := ext (by simp; ring) (by simp; ring)
  natCast_zero := ext (by simp) (by simp)
  natCast_succ n := ext (by simp) (by simp)
  intCast_ofNat n := ext (by simp) (by simp)
  intCast_negSucc n := ext (by simp) (by simp)
  exists_pair_ne := ⟨0, 1, fun h => by have := congrArg QOmega.re h; norm_num at this⟩
  mul_inv_cancel a ha := by
    have hn : a.norm ≠ 0 := fun h0 => ha ((F4 a).mp h0)
    have hn' : a.re ^ 2 - a.re * a.im + a.im ^ 2 ≠ 0 := hn
    apply ext
    . simp only [mul_re, F8, F9, Ga]
      change (a.re * ((a.re - a.im) / (a.re ^ 2 - a.re * a.im + a.im ^ 2)) - a.im * (-a.im / (a.re ^ 2 - a.re * a.im + a.im ^ 2))) = 1
      have hnum : a.re * (a.re - a.im) - a.im * (-a.im) = a.re ^ 2 - a.re * a.im + a.im ^ 2 := by
        ring
      rw [mul_div_assoc', mul_div_assoc', <- sub_div, hnum, div_self hn']
    . simp only [G2, F8, F9, Gb]
      rw [mul_div_assoc', mul_div_assoc', mul_div_assoc', <- add_div, <- sub_div]
      have hnum : a.re * -a.im + a.im * (a.re - a.im) - a.im * -a.im = 0 := by ring
      rw [hnum, zero_div]
  inv_zero := ext (by simp [norm]) (by simp [norm])
  nnqsmul := _
  qsmul := _
  ratCast_def q := by
    have hden : (q.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr q.den_nz
    have hnorm : ((q.den : QOmega)).norm = (q.den : ℚ) ^ 2 := by
      simp [norm]
    change (q : QOmega) = (q.num : QOmega) * ((q.den : QOmega))⁻¹
    apply ext
    . simp only [mul_re, Fa, Fb, F8, F9, natCast_re, natCast_im, hnorm, Fy, sub_zero, neg_zero, zero_div, mul_zero]
      rw [sq, <- div_div, div_self hden, one_div, <- div_eq_mul_inv, Rat.num_div_den]
    . simp only [G2, Fa, Fb, F8, F9, natCast_re, natCast_im, Fz, neg_zero, zero_div, mul_zero, zero_mul, add_zero, sub_zero]
@[simp] private lemma Gc (n : ℕ) [n.AtLeastTwo] : (OfNat.ofNat n : QOmega).re = n := rfl
@[simp] private lemma Gd (n : ℕ) [n.AtLeastTwo] : (OfNat.ofNat n : QOmega).im = 0 := rfl
instance : CharZero QOmega where
  cast_injective a b h := by
    have hre := congrArg QOmega.re h
    simp at hre
    exact_mod_cast hre
lemma ratCast_injective : Function.Injective (fun q : ℚ => (q : QOmega)) := by
  intro a b h
  have hre := congrArg QOmega.re h
  simpa using hre
lemma ω_sq : ω ^ 2 = -ω - 1 := by
  apply ext <;> simp [sq]
lemma ω_cube : ω ^ 3 = 1 := by
  apply ext <;> simp [pow_succ]
lemma ω_ne_zero : ω ≠ 0 := by
  intro h; have := congrArg QOmega.im h; simp at this
lemma ω_sq_ne_zero : ω ^ 2 ≠ 0 := pow_ne_zero 2 ω_ne_zero
lemma ω_sub_one_ne_zero : ω - 1 ≠ 0 := by
  intro h; have := congrArg QOmega.im h; simp at this
lemma ω_sq_sub_one_ne_zero : ω ^ 2 - 1 ≠ 0 := by
  intro h; have := congrArg QOmega.im h; simp [sq] at this
lemma ω_sub_ω_sq_ne_zero : ω - ω ^ 2 ≠ 0 := by
  intro h; have := congrArg QOmega.im h; simp [sq] at this
lemma ω_sub_one_sq : (ω - 1) ^ 2 = -(3 : QOmega) * ω := by
  have h3 : (3 : QOmega) = ⟨3, 0⟩ := rfl
  rw [h3]
  apply ext <;> simp [sq] <;> norm_num
lemma ω_mul_rat_ne_rat {q1 q2 : ℚ} (hq1 : q1 ≠ 0) :
    ω * (q1 : QOmega) ≠ (q2 : QOmega) := by
  intro h
  have him := congrArg QOmega.im h
  simp at him
  exact hq1 him
lemma ω_mul_rat_ne_ω_sq_mul_rat {q1 q2 : ℚ} (_hq1 : q1 ≠ 0) (hq2 : q2 ≠ 0) :
    ω * (q1 : QOmega) ≠ ω ^ 2 * (q2 : QOmega) := by
  intro h
  have hre := congrArg QOmega.re h
  simp [sq] at hre
  exact hq2 hre
lemma ω_pow_mul_rat_ne_zero {q : ℚ} (hq : q ≠ 0) :
    ω * (q : QOmega) ≠ 0 /\ ω ^ 2 * (q : QOmega) ≠ 0 := by
  have hq' : (q : QOmega) ≠ 0 := by
    intro h; exact hq (ratCast_injective (by simpa using h))
  exact ⟨mul_ne_zero ω_ne_zero hq', mul_ne_zero ω_sq_ne_zero hq'⟩
end QOmega
open QOmega
lemma Ca (p : Polynomial QOmega) (N : ℕ)
    (h : ∀ n : ℕ, N <= n -> p.eval ((n : ℕ) : QOmega) = 0) : p = 0 := by
  by_contra hp
  have hsub : ((Finset.range (p.natDegree + 1)).image (fun k => ((N + k : ℕ) : QOmega))) ⊆
      p.roots.toFinset := by
    intro x hx
    rcases Finset.mem_image.mp hx with ⟨k, _, rfl⟩
    rw [Multiset.mem_toFinset, Polynomial.mem_roots hp]
    exact h (N + k) (Nat.le_add_right N k)
  have hcard_img : ((Finset.range (p.natDegree + 1)).image
      (fun k => ((N + k : ℕ) : QOmega))).card = p.natDegree + 1 := by
    rw [Finset.card_image_of_injective]
    . exact Finset.card_range _
    . intro a b hab
      have hnat : N + a = N + b := Nat.cast_injective hab
      omega
  have hle1 : p.natDegree + 1 <= p.roots.toFinset.card := by
    rw [<- hcard_img]; exact Finset.card_le_card hsub
  have hle2 : p.roots.toFinset.card <= p.roots.card := Multiset.toFinset_card_le _
  have hle3 : p.roots.card <= p.natDegree := Polynomial.card_roots' p
  omega
lemma Aw {m : ℕ}
    (F : (Fin m -> QOmega) -> QOmega)
    (hpoly : ∀ (y : Fin m -> QOmega) (i : Fin m),
      ∃ p : Polynomial QOmega, ∀ t : QOmega, F (Function.update y i t) = p.eval t)
    (hzero : ∀ f : Fin m -> ℕ, Function.Injective f -> F (fun i => ((f i + 1 : ℕ) : QOmega)) = 0) :
    ∀ y : Fin m -> QOmega, F y = 0 := by
  have hind : ∀ k : ℕ, k <= m -> ∀ (y : Fin m -> QOmega) (f : Fin m -> ℕ),
        (∀ i j : Fin m, k <= i.1 -> k <= j.1 -> f i = f j -> i = j) -> (∀ i : Fin m, k <= i.1 -> y i = ((f i + 1 : ℕ) : QOmega)) -> F y = 0 := by
    intro k hk
    induction k with
    | zero =>
      intro y f hfinj hy
      have hy_eq : y = fun i => ((f i + 1 : ℕ) : QOmega) := by
        funext i; exact hy i (Nat.zero_le _)
      rw [hy_eq]
      exact hzero f (fun i j hij => hfinj i j (Nat.zero_le _) (Nat.zero_le _) hij)
    | succ k ih =>
      intro y f hfinj hy
      let idx : Fin m := ⟨k, hk⟩
      obtain ⟨p, hp⟩ := hpoly y idx
      let N : ℕ := (Finset.univ.sup f) + 1
      have hp0 : p = 0 := by
        apply Ca p (N + 1)
        intro n hn
        rw [<- hp]
        let f' : Fin m -> ℕ := Function.update f idx (n - 1)
        apply ih (Nat.le_of_succ_le hk) (Function.update y idx ((n : ℕ) : QOmega)) f'
        . intro i j hi hj heq
          by_cases hik : i = idx <;> by_cases hjk : j = idx
          . rw [hik, hjk]
          . exfalso
            have hj_gt : k + 1 <= j.1 := by
              have : j.1 ≠ k := fun h => hjk (Fin.ext h)
              omega
            have hfj : f j <= Finset.univ.sup f := Finset.le_sup (Finset.mem_univ j)
            simp [f', hik, hjk] at heq
            omega
          . exfalso
            have hi_gt : k + 1 <= i.1 := by
              have : i.1 ≠ k := fun h => hik (Fin.ext h)
              omega
            have hfi : f i <= Finset.univ.sup f := Finset.le_sup (Finset.mem_univ i)
            simp [f', hik, hjk] at heq
            omega
          . have hi_gt : k + 1 <= i.1 := by
              have : i.1 ≠ k := fun h => hik (Fin.ext h)
              omega
            have hj_gt : k + 1 <= j.1 := by
              have : j.1 ≠ k := fun h => hjk (Fin.ext h)
              omega
            simp [f', hik, hjk] at heq
            exact hfinj i j hi_gt hj_gt heq
        . intro i hi
          by_cases hik : i = idx
          . subst hik
            simp only [Function.update_self, f']
            have hn1 : n - 1 + 1 = n := by omega
            rw [hn1]
          . have hi_gt : k + 1 <= i.1 := by
              have : i.1 ≠ k := fun h => hik (Fin.ext h)
              omega
            simp only [Function.update_of_ne hik, f']
            exact hy i hi_gt
      have hupd : Function.update y idx (y idx) = y := Function.update_eq_self idx y
      rw [<- hupd, hp, hp0, Polynomial.eval_zero]
  intro y
  exact hind m (le_refl m) y (fun _ => 0) (fun i _ hi => by omega) (fun i hi => by omega)
lemma D8 (p : Polynomial QOmega) (s : Finset QOmega)
    (hdeg : p.natDegree < s.card) (hroots : ∀ x ∈ s, p.eval x = 0) : p = 0 := by
  by_contra hp
  have hsub : s ⊆ p.roots.toFinset := by
    intro x hx
    rw [Multiset.mem_toFinset, Polynomial.mem_roots hp]
    exact hroots x hx
  have h1 : s.card <= p.roots.toFinset.card := Finset.card_le_card hsub
  have h2 : p.roots.toFinset.card <= p.roots.card := Multiset.toFinset_card_le _
  have h3 : p.roots.card <= p.natDegree := Polynomial.card_roots' p
  omega
lemma D3 (p : Polynomial QOmega) (s : Finset QOmega)
    (hdeg : p.natDegree <= s.card) (hroots : ∀ r ∈ s, p.eval r = 0) :
    ∃ c : QOmega, p = Polynomial.C c * ∏ r ∈ s, (Polynomial.X - Polynomial.C r) := by
  have hdvd : ∀ (t : Finset QOmega) (f : Polynomial QOmega),
      (∀ r ∈ t, f.eval r = 0) -> (∏ r ∈ t, (Polynomial.X - Polynomial.C r)) ∣ f := by
    intro t
    induction t using Finset.induction_on with
    | empty => intro f _; simp
    | @insert a t hat ih =>
      intro f hf
      have hroot_a : f.IsRoot a := hf a (Finset.mem_insert_self a t)
      obtain ⟨f1, hf1⟩ := Polynomial.dvd_iff_isRoot.mpr hroot_a
      have hf1_roots : ∀ r ∈ t, f1.eval r = 0 := by
        intro r hr
        have h0 := hf r (Finset.mem_insert_of_mem hr)
        rw [hf1, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C] at h0
        have hne : r - a ≠ 0 := sub_ne_zero.mpr (fun h => hat (h ▸ hr))
        exact (mul_eq_zero.mp h0).resolve_left hne
      obtain ⟨u, hu⟩ := ih f1 hf1_roots
      refine ⟨u, ?_⟩
      rw [hf1, hu, Finset.prod_insert hat, mul_assoc]
  let q : Polynomial QOmega := ∏ r ∈ s, (Polynomial.X - Polynomial.C r)
  have hq_monic : q.Monic :=
    Polynomial.monic_prod_of_monic _ _ (fun r _ => Polynomial.monic_X_sub_C r)
  have hq_deg : q.natDegree = s.card := by
    dsimp only [q]
    rw [Polynomial.natDegree_prod_of_monic s (fun r => Polynomial.X - Polynomial.C r)
      (fun r _ => Polynomial.monic_X_sub_C r)]
    simp
  obtain ⟨u, hu⟩ := hdvd s p hroots
  by_cases huz : u = 0
  . exact ⟨0, by rw [hu, huz, mul_zero, map_zero, zero_mul]⟩
  . have hudeg : u.natDegree = 0 := by
      have h1 : p.natDegree = q.natDegree + u.natDegree := by
        rw [hu, hq_monic.natDegree_mul' huz]
      omega
    refine ⟨u.coeff 0, ?_⟩
    rw [hu, mul_comm]
    have huC : u = Polynomial.C (u.coeff 0) := Polynomial.eq_C_of_natDegree_eq_zero hudeg
    rw [<- huC]
def A4 (N r : ℕ) (j : Fin N) : ℕ :=
  if j.1 % 2 = 0 then 3 * (j.1 / 2) else 3 * (j.1 / 2) + r
lemma Dn {N r : ℕ} (hr : r = 1 \/ r = 2) :
    StrictMono (A4 N r) := by
  intro i j hij
  have hlt : i.1 < j.1 := hij
  unfold A4
  split_ifs <;> omega
lemma F5 {N r : ℕ} (hr : r = 1 \/ r = 2) (j : Fin N) :
    A4 N r j % 3 = 0 \/ A4 N r j % 3 = r := by
  unfold A4
  split_ifs
  . left; omega
  . right; rcases hr with rfl | rfl <;> omega
lemma Ft (N r : ℕ) (j : Fin N) :
    A4 (N + 2) r ⟨j.1 + 2, by omega⟩ = A4 N r j + 3 := by
  unfold A4
  have hmod : (j.1 + 2) % 2 = j.1 % 2 := by omega
  have hdiv : (j.1 + 2) / 2 = j.1 / 2 + 1 := by omega
  rw [hmod, hdiv]
  split_ifs <;> omega
lemma Fx (N r : ℕ) : A4 (N + 2) r 0 = 0 := by
  simp [A4]
lemma G0 (N r : ℕ) : A4 (N + 2) r 1 = r := by
  simp [A4]
lemma G8 (m : ℕ) (j : Fin (2 * m)) :
    A4 (2 * m) 1 j <= 3 * m - 2 := by
  unfold A4; split_ifs <;> omega
lemma G7 (m : ℕ) (j : Fin (2 * m)) :
    A4 (2 * m) 2 j <= 3 * m - 1 := by
  unfold A4; split_ifs <;> omega
lemma Ej (m r : ℕ) (hr : r = 1 \/ r = 2) (j : Fin (2 * m + 1)) :
    A4 (2 * m + 1) r j <= 3 * m := by
  unfold A4; rcases hr with rfl | rfl <;> split_ifs <;> omega
def B4 {R : Type*} [CommRing R] {N : ℕ} (μ : Fin N -> ℕ) (v : Fin N -> R) :
    Matrix (Fin N) (Fin N) R :=
  Matrix.of fun i j => v i ^ μ j
noncomputable def By {N : ℕ} (μ : Fin N -> ℕ) : MvPolynomial (Fin N) QOmega :=
  (B4 μ (MvPolynomial.X : Fin N -> MvPolynomial (Fin N) QOmega)).det
noncomputable def Bk (N : ℕ) : MvPolynomial (Fin N) QOmega :=
  (Matrix.vandermonde (MvPolynomial.X : Fin N -> MvPolynomial (Fin N) QOmega)).det
lemma C3 (N : ℕ) :
    Bk N = ∏ i : Fin N, ∏ j ∈ Finset.Ioi i, (MvPolynomial.X j - MvPolynomial.X i) :=
  Matrix.det_vandermonde _
lemma D0 (N : ℕ) : Bk N ≠ 0 := by
  rw [C3]
  refine Finset.prod_ne_zero_iff.mpr fun i _ => Finset.prod_ne_zero_iff.mpr fun j hj => ?_
  have hne : i ≠ j := ne_of_lt (Finset.mem_Ioi.mp hj)
  intro h0
  have hev := congrArg (MvPolynomial.eval (fun k : Fin N => if k = j then (1 : QOmega) else 0)) h0
  simp [hne] at hev
lemma Dk {N : ℕ} (p : MvPolynomial (Fin N) QOmega)
    {i j : Fin N} (hij : i ≠ j)
    (h : MvPolynomial.aeval (Function.update (MvPolynomial.X : Fin N -> MvPolynomial (Fin N) QOmega)
      j (MvPolynomial.X i)) p = 0) :
    (MvPolynomial.X j - MvPolynomial.X i) ∣ p := by
  cases N with
  | zero => exact Fin.elim0 i
  | succ n =>
    let σ : Equiv.Perm (Fin (n + 1)) := Equiv.swap j 0
    have hσj : σ j = 0 := Equiv.swap_apply_left j 0
    have hσi_ne : σ i ≠ 0 := by
      intro h0
      exact hij (σ.injective (h0.trans hσj.symm))
    obtain ⟨i', hi'⟩ := Fin.eq_succ_of_ne_zero hσi_ne
    let e := MvPolynomial.finSuccEquiv QOmega n
    let q : Polynomial (MvPolynomial (Fin n) QOmega) := e (MvPolynomial.rename σ p)
    have hroot : q.IsRoot (MvPolynomial.X i') := by
      change Polynomial.eval (MvPolynomial.X i') (e (MvPolynomial.rename σ p)) = 0
      have hcomp : ∀ r : MvPolynomial (Fin (n + 1)) QOmega,
          Polynomial.eval (MvPolynomial.X i') (e (MvPolynomial.rename σ r)) =
            MvPolynomial.aeval (fun k : Fin (n + 1) =>
              if hkj : k = j then MvPolynomial.X i'
              else MvPolynomial.X ((σ k).pred (fun h0 => hkj (σ.injective (h0.trans hσj.symm))))) r := by
        intro r
        induction r using MvPolynomial.induction_on with
        | C c =>
          simp only [MvPolynomial.rename_C, MvPolynomial.aeval_C]
          have hC' : e (MvPolynomial.C c) = Polynomial.C (MvPolynomial.C c) := by
            change e (algebraMap QOmega (MvPolynomial (Fin (n + 1)) QOmega) c) =
              algebraMap QOmega (Polynomial (MvPolynomial (Fin n) QOmega)) c
            exact e.commutes c
          rw [hC', Polynomial.eval_C]
          rfl
        | add a b ha hb =>
          simp only [map_add, Polynomial.eval_add, ha, hb]
        | mul_X a k ha =>
          simp only [map_mul, Polynomial.eval_mul, ha, MvPolynomial.rename_X, MvPolynomial.aeval_X]
          congr 1
          by_cases hkj : k = j
          . subst hkj
            simp only [↓reduceDIte, hσj, e, MvPolynomial.finSuccEquiv_X_zero, Polynomial.eval_X]
          . have hσk_ne : σ k ≠ 0 := fun h0 => hkj (σ.injective (h0.trans hσj.symm))
            obtain ⟨k', hk'⟩ := Fin.eq_succ_of_ne_zero hσk_ne
            simp only [hkj, ↓reduceDIte, hk', e, MvPolynomial.finSuccEquiv_X_succ, Polynomial.eval_C, Fin.pred_succ]
      rw [hcomp p]
      let lift : MvPolynomial (Fin n) QOmega →ₐ[QOmega] MvPolynomial (Fin (n + 1)) QOmega :=
        MvPolynomial.aeval (fun k : Fin n => MvPolynomial.X (σ.symm k.succ))
      have hlift_inj : Function.Injective lift := by
        intro a b hab
        have hret : ∀ u : MvPolynomial (Fin n) QOmega,
            MvPolynomial.aeval (fun k : Fin (n + 1) =>
              if h : σ k = 0 then (0 : MvPolynomial (Fin n) QOmega)
              else MvPolynomial.X ((σ k).pred h)) (lift u) = u := by
          intro u
          induction u using MvPolynomial.induction_on with
          | C c => simp [lift]
          | add x y hx hy => simp only [map_add, hx, hy]
          | mul_X x k hx =>
            simp only [lift, map_mul, MvPolynomial.aeval_X, hx]
            simp
        have h1 := congrArg (MvPolynomial.aeval (fun k : Fin (n + 1) =>
          if h : σ k = 0 then (0 : MvPolynomial (Fin n) QOmega)
          else MvPolynomial.X ((σ k).pred h))) hab
        rw [hret a, hret b] at h1
        exact h1
      apply hlift_inj
      rw [map_zero, <- h]
      have hlift_eq : ∀ r : MvPolynomial (Fin (n + 1)) QOmega,
          lift (MvPolynomial.aeval (fun k : Fin (n + 1) =>
              if hkj : k = j then MvPolynomial.X i'
              else MvPolynomial.X ((σ k).pred (fun h0 => hkj (σ.injective (h0.trans hσj.symm))))) r) =
            MvPolynomial.aeval
              (Function.update (MvPolynomial.X : Fin (n + 1) -> MvPolynomial (Fin (n + 1)) QOmega)
                j (MvPolynomial.X i)) r := by
        intro r
        induction r using MvPolynomial.induction_on with
        | C c => simp [lift]
        | add a b ha hb => simp only [map_add, ha, hb]
        | mul_X a k ha =>
          simp only [map_mul, ha, MvPolynomial.aeval_X]
          by_cases hkj : k = j
          . subst hkj
            simp [lift, <- hi']
          . have hσk_ne : σ k ≠ 0 := fun h0 => hkj (σ.injective (h0.trans hσj.symm))
            simp [lift, hkj, Fin.succ_pred _ hσk_ne]
      exact hlift_eq p
    obtain ⟨u, hu⟩ := Polynomial.dvd_iff_isRoot.mpr hroot
    refine ⟨MvPolynomial.rename σ.symm (e.symm u), ?_⟩
    have h1 := congrArg (fun t => MvPolynomial.rename σ.symm (e.symm t)) hu
    simp only [q, AlgEquiv.symm_apply_apply, map_mul, map_sub, MvPolynomial.rename_rename] at h1
    have hX0 : e.symm Polynomial.X = MvPolynomial.X 0 := by
      apply e.injective; simp [e, MvPolynomial.finSuccEquiv_X_zero]
    have hXi : e.symm (Polynomial.C (MvPolynomial.X i')) = MvPolynomial.X i'.succ := by
      apply e.injective; simp [e, MvPolynomial.finSuccEquiv_X_succ]
    rw [hX0, hXi, MvPolynomial.rename_X, MvPolynomial.rename_X, <- hi'] at h1
    have hσ_inv : σ.symm ∘ σ = id := by ext k; simp
    have hσ0 : σ.symm 0 = j := by simp [σ]
    have hσi : σ.symm (σ i) = i := by simp
    rw [hσ_inv, MvPolynomial.rename_id, hσ0, hσi] at h1
    exact h1
lemma D5 {N : ℕ} (μ : Fin N -> ℕ) :
    Bk N ∣ By μ := by
  have haux : ∀ S : Finset (Fin N × Fin N),
      (∀ p ∈ S, p.1 < p.2) -> (∏ p ∈ S, (MvPolynomial.X p.2 - MvPolynomial.X p.1)) ∣ By μ := by
    intro S
    induction S using Finset.induction_on with
    | empty => intro _; simp
    | @insert ab T hab ih =>
      intro hlt
      have hab_lt : ab.1 < ab.2 := hlt ab (Finset.mem_insert_self ab T)
      have hT_lt : ∀ p ∈ T, p.1 < p.2 := fun p hp => hlt p (Finset.mem_insert_of_mem hp)
      obtain ⟨g, hg⟩ := ih hT_lt
      let φ : MvPolynomial (Fin N) QOmega →ₐ[QOmega] MvPolynomial (Fin N) QOmega :=
        MvPolynomial.aeval (Function.update MvPolynomial.X ab.2 (MvPolynomial.X ab.1))
      have hφ_alt : φ (By μ) = 0 := by
        unfold By
        rw [AlgHom.map_det]
        apply Matrix.det_zero_of_row_eq (ne_of_lt hab_lt)
        ext k
        simp [φ, B4, Function.update_of_ne (ne_of_lt hab_lt)]
      have hφ_prod_ne : φ (∏ p ∈ T, (MvPolynomial.X p.2 - MvPolynomial.X p.1)) ≠ 0 := by
        rw [map_prod]
        refine Finset.prod_ne_zero_iff.mpr fun p hp => ?_
        have hp_lt : p.1 < p.2 := hT_lt p hp
        have hp_ne_ab : p ≠ ab := fun h => hab (h ▸ hp)
        simp only [map_sub, φ, MvPolynomial.aeval_X]
        let u1 : Fin N := if p.1 = ab.2 then ab.1 else p.1
        let u2 : Fin N := if p.2 = ab.2 then ab.1 else p.2
        have hu : u2 ≠ u1 := by
          intro h
          dsimp only [u1, u2] at h
          split_ifs at h with h2 h1 h1
          . exact ne_of_lt hp_lt (h1.trans h2.symm)
          . exact hp_ne_ab (Prod.ext h.symm h2)
          . exact lt_asymm hab_lt (h ▸ h1 ▸ hp_lt)
          . exact ne_of_lt hp_lt h.symm
        have hupd : ∀ k : Fin N,
            Function.update (MvPolynomial.X : Fin N -> MvPolynomial (Fin N) QOmega) ab.2
              (MvPolynomial.X ab.1) k = MvPolynomial.X (if k = ab.2 then ab.1 else k) := by
          intro k
          by_cases hk : k = ab.2
          . subst hk; simp
          . simp [hk]
        rw [hupd p.2, hupd p.1]
        intro h0
        have hev := congrArg (MvPolynomial.eval (fun k : Fin N => if k = u2 then (1 : QOmega) else 0)) h0
        simp only [map_sub, MvPolynomial.eval_X, map_zero] at hev
        change (if u2 = u2 then (1 : QOmega) else 0) - (if u1 = u2 then 1 else 0) = 0 at hev
        simp [hu.symm] at hev
      have hφg : φ g = 0 := by
        have h1 := congrArg φ hg
        rw [hφ_alt, map_mul] at h1
        exact (mul_eq_zero.mp h1.symm).resolve_left hφ_prod_ne
      obtain ⟨g', hg'⟩ := Dk g (ne_of_lt hab_lt) hφg
      refine ⟨g', ?_⟩
      rw [hg, hg', Finset.prod_insert hab]
      ring
  let S : Finset (Fin N × Fin N) := Finset.univ.filter (fun p : Fin N × Fin N => p.1 < p.2)
  have hS : (∏ p ∈ S, (MvPolynomial.X p.2 - MvPolynomial.X p.1)) = Bk N := by
    rw [C3]
    have hsig : (∏ i : Fin N, ∏ j ∈ Finset.Ioi i, (MvPolynomial.X j - MvPolynomial.X i : MvPolynomial (Fin N) QOmega)) =
        ∏ x ∈ (Finset.univ : Finset (Fin N)).sigma (fun i => Finset.Ioi i),
          (MvPolynomial.X x.2 - MvPolynomial.X x.1) := by
      rw [Finset.prod_sigma]
    rw [hsig]
    refine Finset.prod_bij (fun p _ => ⟨p.1, p.2⟩) ?_ ?_ ?_ ?_
    . intro p hp
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hp
      simp [hp]
    . intro a _ b _ h
      cases a; cases b; simp at h; exact Prod.ext h.1 h.2
    . intro b hb
      simp only [Finset.mem_sigma, Finset.mem_univ, Finset.mem_Ioi, true_and] at hb
      exact ⟨(b.1, b.2), by simp [S, hb], rfl⟩
    . intro p _; rfl
  rw [<- hS]
  exact haux S (fun p hp => (Finset.mem_filter.mp hp).2)
noncomputable def B5 {N : ℕ} (μ : Fin N -> ℕ) : MvPolynomial (Fin N) QOmega :=
  Classical.choose (D5 μ)
lemma Bm {N : ℕ} (μ : Fin N -> ℕ) :
    Bk N * B5 μ = By μ :=
  (Classical.choose_spec (D5 μ)).symm
noncomputable def A6 {N : ℕ} (μ : Fin N -> ℕ) (v : Fin N -> QOmega) : QOmega :=
  MvPolynomial.eval v (B5 μ)
lemma B3 {N : ℕ} (μ : Fin N -> ℕ) (v : Fin N -> QOmega) :
    (Matrix.vandermonde v).det * A6 μ v = (B4 μ v).det := by
  have h := congrArg (MvPolynomial.eval v) (Bm μ)
  simp only [map_mul] at h
  have hv : MvPolynomial.eval v (Bk N) = (Matrix.vandermonde v).det := by
    unfold Bk
    rw [RingHom.map_det]
    congr 1; ext i j; simp
  have ha : MvPolynomial.eval v (By μ) = (B4 μ v).det := by
    unfold By
    rw [RingHom.map_det]
    congr 1; ext i j; simp [B4]
  rw [hv, ha] at h
  exact h
lemma F0 {N : ℕ} (μ : Fin N -> ℕ) (σ : Equiv.Perm (Fin N)) :
    MvPolynomial.rename σ (B5 μ) = B5 μ := by
  have h1 := congrArg (MvPolynomial.rename σ) (Bm μ)
  rw [map_mul] at h1
  have hv : MvPolynomial.rename σ (Bk N) = (σ.sign : MvPolynomial (Fin N) QOmega) * Bk N := by
    unfold Bk
    rw [AlgHom.map_det]
    have hm : (MvPolynomial.rename σ).mapMatrix
        (Matrix.vandermonde (MvPolynomial.X : Fin N -> MvPolynomial (Fin N) QOmega)) =
        (Matrix.vandermonde (MvPolynomial.X : Fin N -> MvPolynomial (Fin N) QOmega)).submatrix σ id := by
      ext i j; simp
    rw [hm, Matrix.det_permute]
  have ha : MvPolynomial.rename σ (By μ) = (σ.sign : MvPolynomial (Fin N) QOmega) * By μ := by
    unfold By
    rw [AlgHom.map_det]
    have hm : (MvPolynomial.rename σ).mapMatrix
        (B4 μ (MvPolynomial.X : Fin N -> MvPolynomial (Fin N) QOmega)) =
        (B4 μ (MvPolynomial.X : Fin N -> MvPolynomial (Fin N) QOmega)).submatrix σ id := by
      ext i j; simp [B4]
    rw [hm, Matrix.det_permute]
  rw [hv, ha, <- Bm μ] at h1
  have hsign_ne : (σ.sign : MvPolynomial (Fin N) QOmega) ≠ 0 := by
    rcases Int.units_eq_one_or σ.sign with h | h <;> simp [h]
  have hne : (σ.sign : MvPolynomial (Fin N) QOmega) * Bk N ≠ 0 :=
    mul_ne_zero hsign_ne (D0 N)
  rw [mul_assoc] at h1
  have h2 : ((σ.sign : MvPolynomial (Fin N) QOmega) * Bk N) * MvPolynomial.rename σ (B5 μ) =
      ((σ.sign : MvPolynomial (Fin N) QOmega) * Bk N) * B5 μ := by
    rw [mul_assoc, h1, <- mul_assoc]
  exact mul_left_cancel₀ hne h2
lemma Af {N : ℕ} (μ : Fin N -> ℕ) (v : Fin N -> QOmega)
    (σ : Equiv.Perm (Fin N)) :
    A6 μ (v ∘ σ) = A6 μ v := by
  unfold A6
  rw [<- MvPolynomial.eval_rename, F0]
lemma An {N : ℕ} (p : MvPolynomial (Fin N) QOmega)
    (v : Fin N -> QOmega) (i : Fin N) :
    ∃ q : Polynomial QOmega, ∀ t : QOmega, MvPolynomial.eval (Function.update v i t) p = q.eval t := by
  let φ : MvPolynomial (Fin N) QOmega →+* Polynomial QOmega :=
    MvPolynomial.eval₂Hom Polynomial.C (fun k => if k = i then Polynomial.X else Polynomial.C (v k))
  refine ⟨φ p, fun t => ?_⟩
  induction p using MvPolynomial.induction_on with
  | C c => simp [φ]
  | add a b ha hb => simp [φ, ha, hb]
  | mul_X a k ha =>
    simp only [map_mul, Polynomial.eval_mul, ha, φ, MvPolynomial.eval₂Hom_X', MvPolynomial.eval_X]
    by_cases hki : k = i
    . subst hki; simp
    . simp [hki]
lemma Bn {N : ℕ} (μ : Fin N -> ℕ) (M : ℕ)
    (hμ : ∀ j : Fin N, μ j <= M) (v : Fin N -> QOmega) (i : Fin N) :
    ∃ q : Polynomial QOmega,
      q.natDegree <= M - (N - 1) ∧
      ∀ t : QOmega, A6 μ (Function.update v i t) = q.eval t := by
  cases N with
  | zero => exact Fin.elim0 i
  | succ n =>
    let σ : Equiv.Perm (Fin (n + 1)) := Equiv.swap i 0
    let e := MvPolynomial.finSuccEquiv QOmega n
    let P_v : Polynomial (MvPolynomial (Fin n) QOmega) := e (Bk (n + 1))
    let P_s : Polynomial (MvPolynomial (Fin n) QOmega) := e (B5 μ)
    let P_a : Polynomial (MvPolynomial (Fin n) QOmega) := e (By μ)
    have hmul : P_v * P_s = P_a := by
      dsimp only [P_v, P_s, P_a]
      rw [<- map_mul, Bm]
    have hPv_ne : P_v ≠ 0 := by
      intro h0
      exact D0 (n + 1) (e.injective (by simpa [P_v] using h0))
    have hPv_deg : P_v.natDegree = n := by
      have hsplit : Bk (n + 1) =
          (∏ j : Fin n, (MvPolynomial.X j.succ - MvPolynomial.X 0)) * (∏ a : Fin n, ∏ b ∈ Finset.Ioi a, (MvPolynomial.X b.succ - MvPolynomial.X a.succ)) := by
        rw [C3, Fin.prod_univ_succ]
        congr 1
        . rw [Fin.Ioi_zero_eq_map, Finset.prod_map]; rfl
        . refine Finset.prod_congr rfl fun a _ => ?_
          rw [Fin.Ioi_succ, Finset.prod_map]; rfl
      have hev : P_v =
          (∏ j : Fin n, (Polynomial.C (MvPolynomial.X j) - Polynomial.X)) * Polynomial.C (∏ a : Fin n, ∏ b ∈ Finset.Ioi a, (MvPolynomial.X b - MvPolynomial.X a)) := by
        dsimp only [P_v]
        rw [hsplit, map_mul, map_prod]
        congr 1
        . refine Finset.prod_congr rfl fun j _ => by
            simp [e, MvPolynomial.finSuccEquiv_X_succ, MvPolynomial.finSuccEquiv_X_zero]
        . rw [map_prod, map_prod]
          refine Finset.prod_congr rfl fun a _ => ?_
          rw [map_prod, map_prod]
          refine Finset.prod_congr rfl fun b _ => by
            simp [e, MvPolynomial.finSuccEquiv_X_succ]
      rw [hev]
      have htail_ne : (∏ a : Fin n, ∏ b ∈ Finset.Ioi a,
          (MvPolynomial.X b - MvPolynomial.X a) : MvPolynomial (Fin n) QOmega) ≠ 0 := by
        simpa [C3] using D0 n
      let linProd : Polynomial (MvPolynomial (Fin n) QOmega) :=
        ∏ j : Fin n, (Polynomial.C (MvPolynomial.X j) - Polynomial.X)
      have hlin_eq : linProd =
          Polynomial.C ((-1 : MvPolynomial (Fin n) QOmega) ^ n) * ∏ j : Fin n, (Polynomial.X - Polynomial.C (MvPolynomial.X j)) := by
        have h1 : ∀ j : Fin n,
            Polynomial.C (MvPolynomial.X j) - Polynomial.X =
              Polynomial.C (-1 : MvPolynomial (Fin n) QOmega) * (Polynomial.X - Polynomial.C (MvPolynomial.X j)) := fun j => by
          simp; ring
        dsimp only [linProd]
        simp_rw [h1, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin, <- map_pow]
      have hmon : (∏ j : Fin n, (Polynomial.X - Polynomial.C (MvPolynomial.X j : MvPolynomial (Fin n) QOmega))).Monic :=
        Polynomial.monic_prod_of_monic (Finset.univ : Finset (Fin n))
          (fun j => Polynomial.X - Polynomial.C (MvPolynomial.X j))
          (fun j _ => Polynomial.monic_X_sub_C _)
      have hC_ne : Polynomial.C ((-1 : MvPolynomial (Fin n) QOmega) ^ n) ≠ 0 := by simp
      have hlin_deg : linProd.natDegree = n := by
        rw [hlin_eq, Polynomial.natDegree_mul hC_ne hmon.ne_zero, Polynomial.natDegree_C, zero_add]
        have hmp : (∏ j : Fin n,
            (Polynomial.X - Polynomial.C (MvPolynomial.X j : MvPolynomial (Fin n) QOmega))).natDegree =
            ∑ j : Fin n,
              (Polynomial.X - Polynomial.C (MvPolynomial.X j : MvPolynomial (Fin n) QOmega)).natDegree :=
          Polynomial.natDegree_prod_of_monic Finset.univ
            (fun j : Fin n => Polynomial.X - Polynomial.C (MvPolynomial.X j : MvPolynomial (Fin n) QOmega))
            (fun j _ => Polynomial.monic_X_sub_C _)
        rw [hmp]
        simp
      have hlin_ne : linProd ≠ 0 := by
        rw [hlin_eq]
        exact mul_ne_zero hC_ne hmon.ne_zero
      change (linProd * Polynomial.C _).natDegree = n
      rw [Polynomial.natDegree_mul hlin_ne (Polynomial.C_ne_zero.mpr htail_ne), Polynomial.natDegree_C, add_zero, hlin_deg]
    have hPa_deg : P_a.natDegree <= M := by
      dsimp only [P_a, By]
      rw [<- Matrix.det_transpose, Matrix.det_apply, map_sum]
      refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun τ _ => ?_
      rw [Units.smul_def, zsmul_eq_mul, map_mul, map_prod, Fin.prod_univ_succ]
      have hC1 : (e (τ.sign : MvPolynomial (Fin (n + 1)) QOmega)).natDegree = 0 := by
        rcases Int.units_eq_one_or τ.sign with h | h <;> simp [h]
      have hterm0 : (e (Matrix.transpose (B4 μ MvPolynomial.X) (τ 0) 0)).natDegree <= M := by
        simp only [Matrix.transpose_apply, B4, Matrix.of_apply, map_pow, e, MvPolynomial.finSuccEquiv_X_zero]
        rw [Polynomial.natDegree_X_pow]
        exact hμ (τ 0)
      have hrest :
          (∏ k : Fin n, e (Matrix.transpose (B4 μ MvPolynomial.X) (τ k.succ) k.succ)).natDegree = 0 := by
        have hC : ∀ k : Fin n, e (Matrix.transpose (B4 μ MvPolynomial.X) (τ k.succ) k.succ) =
            Polynomial.C ((MvPolynomial.X k) ^ μ (τ k.succ)) := fun k => by
          simp [B4, e, MvPolynomial.finSuccEquiv_X_succ]
        simp_rw [hC, <- map_prod, Polynomial.natDegree_C]
      refine le_trans Polynomial.natDegree_mul_le ?_
      rw [hC1, zero_add]
      refine le_trans Polynomial.natDegree_mul_le ?_
      rw [hrest, add_zero]
      exact hterm0
    have hPs_deg : P_s.natDegree <= M - n := by
      by_cases hPs0 : P_s = 0
      . simp [hPs0]
      . have hd : P_v.natDegree + P_s.natDegree = P_a.natDegree := by
          rw [<- hmul, Polynomial.natDegree_mul hPv_ne hPs0]
        omega
    let v' : Fin n -> QOmega := fun k => v (σ k.succ)
    let q : Polynomial QOmega := P_s.map (MvPolynomial.eval v')
    refine ⟨q, ?_, fun t => ?_⟩
    . exact le_trans Polynomial.natDegree_map_le (by simpa using hPs_deg)
    . have hswap : A6 μ (Function.update v i t) =
          A6 μ ((Function.update v i t) ∘ σ) :=
        (Af μ (Function.update v i t) σ).symm
      rw [hswap]
      unfold A6
      have hheval : ∀ r : MvPolynomial (Fin (n + 1)) QOmega,
          MvPolynomial.eval ((Function.update v i t) ∘ σ) r =
            Polynomial.eval t ((e r).map (MvPolynomial.eval v')) := by
        intro r
        induction r using MvPolynomial.induction_on with
        | C c =>
          have hC' : e (MvPolynomial.C c) = Polynomial.C (MvPolynomial.C c) := e.commutes c
          simp [hC']
        | add a b ha hb => simp only [map_add, Polynomial.map_add, Polynomial.eval_add, ha, hb]
        | mul_X a k ha =>
          simp only [map_mul, Polynomial.map_mul, Polynomial.eval_mul, ha, MvPolynomial.eval_X, Function.comp_apply]
          congr 1
          refine Fin.cases ?_ (fun k' => ?_) k
          . simp [e, σ, MvPolynomial.finSuccEquiv_X_zero]
          . have hne : σ k'.succ ≠ i := by
              intro h0
              have : σ (σ k'.succ) = σ i := congrArg σ h0
              simp [σ] at this
            simp [e, v', MvPolynomial.finSuccEquiv_X_succ, Function.update_of_ne hne]
      exact hheval (B5 μ)
def Ax {R : Type*} {N : ℕ} (a b : R) (u : Fin N -> R) : Fin (N + 2) -> R :=
  fun i =>
    if h0 : i.1 = 0 then a
    else if h1 : i.1 = 1 then b
    else u ⟨i.1 - 2, by omega⟩
lemma Fc {R : Type*} {N : ℕ} (a b : R) (u : Fin N -> R) :
    Ax a b u ⟨0, by omega⟩ = a := by simp [Ax]
lemma Eo {R : Type*} {N : ℕ} (a b : R) (u : Fin N -> R) :
    Ax a b u ⟨1, by omega⟩ = b := by simp [Ax]
lemma Cy {R : Type*} {N : ℕ} (a b : R) (u : Fin N -> R) (k : Fin N) :
    Ax a b u ⟨k.1 + 2, by omega⟩ = u k := by
  simp [Ax]
lemma Dx {N r a : ℕ} (ha : a = 1 \/ a = 2)
    (y : QOmega) (u : Fin N -> QOmega) :
    (B4 (A4 (N + 2) r) (Ax (ω ^ a * y) y u)).det =
      (1 - ω ^ (a * r)) * y ^ r * (∏ k : Fin N, (u k ^ 3 - y ^ 3)) * (B4 (A4 N r) u).det := by
  let v := Ax (ω ^ a * y) y u
  let M : Matrix (Fin (N + 2)) (Fin (N + 2)) QOmega := B4 (A4 (N + 2) r) v
  let U : Matrix (Fin (N + 2)) (Fin (N + 2)) QOmega := Matrix.of fun i j =>
    if i = j then 1
    else if i.1 + 2 = j.1 then -(y ^ 3)
    else 0
  have hU_tri : U.BlockTriangular id := by
    intro i j hij
    dsimp only [id] at hij
    have hlt : j.1 < i.1 := hij
    simp only [U, Matrix.of_apply]
    have hne : i ≠ j := fun h => by subst h; omega
    have hne2 : i.1 + 2 ≠ j.1 := by omega
    simp [hne, hne2]
  have hU_det : U.det = 1 := by
    rw [Matrix.det_of_isUpperTriangular hU_tri]
    refine Finset.prod_eq_one fun i _ => ?_
    simp [U]
  have hMU : M.det = (M * U).det := by
    rw [Matrix.det_mul, hU_det, mul_one]
  rw [hMU]
  have hMU_0 : ∀ i : Fin (N + 2), (M * U) i 0 = 1 := by
    intro i
    simp only [Matrix.mul_apply, U, Matrix.of_apply]
    rw [Finset.sum_eq_single (0 : Fin (N + 2))]
    . simp [M, B4, Fx]
    . intro k _ hk
      have h2 : ¬ (k.1 + 2 = (0 : Fin (N + 2)).1) := by simp
      simp [hk, h2]
    . intro h; exact absurd (Finset.mem_univ _) h
  have hMU_1 : ∀ i : Fin (N + 2), (M * U) i 1 = v i ^ r := by
    intro i
    simp only [Matrix.mul_apply, U, Matrix.of_apply]
    rw [Finset.sum_eq_single (1 : Fin (N + 2))]
    . simp [M, B4, G0]
    . intro k _ hk
      have h1v : (1 : Fin (N + 2)).1 = 1 := by simp
      have h2 : ¬ (k.1 + 2 = (1 : Fin (N + 2)).1) := by omega
      simp [hk, h2]
    . intro h; exact absurd (Finset.mem_univ _) h
  have hMU_succ2 : ∀ (i : Fin (N + 2)) (k : Fin N),
      (M * U) i ⟨k.1 + 2, by omega⟩ = (v i ^ 3 - y ^ 3) * v i ^ A4 N r k := by
    intro i k
    let j : Fin (N + 2) := ⟨k.1 + 2, by omega⟩
    let j0 : Fin (N + 2) := ⟨k.1, by omega⟩
    have hjne : j ≠ j0 := by intro h; have := congrArg Fin.val h; dsimp [j, j0] at this; omega
    change ∑ l : Fin (N + 2), M i l * U l j = _
    rw [Finset.sum_eq_add j j0 hjne]
    . have hUj : U j j = 1 := by simp [U]
      have hUj0 : U j0 j = -(y ^ 3) := by
        simp only [U, Matrix.of_apply, hjne.symm, ↓reduceIte]
        have hval : j0.1 + 2 = j.1 := rfl
        simp [hval]
      have hexp_j : A4 (N + 2) r j = A4 N r k + 3 := Ft N r k
      have hexp_j0 : A4 (N + 2) r j0 = A4 N r k := by
        unfold A4; rfl
      rw [hUj, hUj0]
      simp only [M, B4, Matrix.of_apply, hexp_j, hexp_j0, pow_add]
      ring
    . intro l _ ⟨hl1, hl2⟩
      have hne2 : l.1 + 2 ≠ j.1 := fun h => hl2 (Fin.ext (by dsimp [j, j0] at h ⊢; omega))
      simp [U, hl1, hne2]
    . intro h; exact absurd (Finset.mem_univ _) h
    . intro h; exact absurd (Finset.mem_univ _) h
  let e : Fin 2 ⊕ Fin N ≃ Fin (N + 2) :=
    { toFun := Sum.elim (fun i => ⟨i.1, by omega⟩) (fun k => ⟨k.1 + 2, by omega⟩)
      invFun := fun i => if h : i.1 < 2 then Sum.inl ⟨i.1, h⟩ else Sum.inr ⟨i.1 - 2, by omega⟩
      left_inv := fun x => by cases x with | inl i => simp [i.2] | inr k => simp
      right_inv := fun i => by
        by_cases h : i.1 < 2
        . simp [h]
        . ext; simp [h]; omega }
  rw [<- Matrix.det_reindex_self e.symm (M * U)]
  have hre : Matrix.reindex e.symm e.symm (M * U) =
      Matrix.fromBlocks
        (Matrix.of fun (i : Fin 2) (j : Fin 2) => (M * U) (e (Sum.inl i)) (e (Sum.inl j)))
        (0 : Matrix (Fin 2) (Fin N) QOmega)
        (Matrix.of fun (k : Fin N) (j : Fin 2) => (M * U) (e (Sum.inr k)) (e (Sum.inl j)))
        (Matrix.of fun (k : Fin N) (l : Fin N) => (u k ^ 3 - y ^ 3) * u k ^ A4 N r l) := by
    ext x y'
    cases x with
    | inl i =>
      cases y' with
      | inl j => simp [Matrix.reindex_apply, Matrix.submatrix_apply]
      | inr l =>
        simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_symm, Matrix.fromBlocks_apply₁₂, Matrix.zero_apply]
        change (M * U) ⟨i.1, by omega⟩ ⟨l.1 + 2, by omega⟩ = 0
        rw [hMU_succ2]
        have hcube : v ⟨i.1, by omega⟩ ^ 3 - y ^ 3 = 0 := by
          fin_cases i
          . change (Ax (ω ^ a * y) y u ⟨0, by omega⟩) ^ 3 - y ^ 3 = 0
            rw [Fc, mul_pow, <- pow_mul, mul_comm a 3, pow_mul, ω_cube, one_pow, one_mul, sub_self]
          . change (Ax (ω ^ a * y) y u ⟨1, by omega⟩) ^ 3 - y ^ 3 = 0
            rw [Eo, sub_self]
        rw [hcube, zero_mul]
    | inr k =>
      cases y' with
      | inl j => simp [Matrix.reindex_apply, Matrix.submatrix_apply]
      | inr l =>
        simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_symm, Matrix.fromBlocks_apply₂₂, Matrix.of_apply]
        change (M * U) ⟨k.1 + 2, by omega⟩ ⟨l.1 + 2, by omega⟩ = _
        rw [hMU_succ2]
        simp [v, Cy]
  rw [hre, Matrix.det_fromBlocks_zero₁₂]
  have h22 : (Matrix.of fun (i : Fin 2) (j : Fin 2) => (M * U) (e (Sum.inl i)) (e (Sum.inl j))).det =
      (1 - ω ^ (a * r)) * y ^ r := by
    rw [Matrix.det_fin_two]
    have h00 : (M * U) (e (Sum.inl 0)) (e (Sum.inl 0)) = 1 := hMU_0 _
    have h10 : (M * U) (e (Sum.inl 1)) (e (Sum.inl 0)) = 1 := hMU_0 _
    have h01 : (M * U) (e (Sum.inl 0)) (e (Sum.inl 1)) = (ω ^ a * y) ^ r := by
      change (M * U) 0 1 = (ω ^ a * y) ^ r
      rw [hMU_1 0]
      exact congrArg (· ^ r) (Fc _ _ _)
    have h11 : (M * U) (e (Sum.inl 1)) (e (Sum.inl 1)) = y ^ r := by
      change (M * U) 1 1 = y ^ r
      rw [hMU_1 1]
      exact congrArg (· ^ r) (Eo _ _ _)
    simp only [Matrix.of_apply, h00, h10, h01, h11, mul_pow, <- pow_mul]
    ring
  have hbr : (Matrix.of fun k l : Fin N => (u k ^ 3 - y ^ 3) * u k ^ A4 N r l).det =
      (∏ k : Fin N, (u k ^ 3 - y ^ 3)) * (B4 (A4 N r) u).det := by
    have hfac : (Matrix.of fun k l : Fin N => (u k ^ 3 - y ^ 3) * u k ^ A4 N r l) =
        Matrix.diagonal (fun k : Fin N => u k ^ 3 - y ^ 3) * B4 (A4 N r) u := by
      ext k l; simp [Matrix.diagonal_mul, B4]
    rw [hfac, Matrix.det_mul, Matrix.det_diagonal]
  rw [h22, hbr]
  ring
lemma E7 {N : ℕ} (a b : QOmega) (u : Fin N -> QOmega) :
    (Matrix.vandermonde (Ax a b u)).det =
      (b - a) * (∏ k : Fin N, (u k - a) * (u k - b)) * (Matrix.vandermonde u).det := by
  rw [Matrix.det_vandermonde, Matrix.det_vandermonde]
  rw [Fin.prod_univ_succ, Fin.prod_univ_succ]
  have h0 : ∏ j ∈ Finset.Ioi (0 : Fin (N + 2)),
      (Ax a b u j - Ax a b u 0) =
      (b - a) * ∏ k : Fin N, (u k - a) := by
    rw [Fin.Ioi_zero_eq_map, Finset.prod_map, Fin.prod_univ_succ]
    rfl
  have h1 : ∏ j ∈ Finset.Ioi (0 : Fin (N + 1)).succ,
      (Ax a b u j - Ax a b u (0 : Fin (N + 1)).succ) =
      ∏ k : Fin N, (u k - b) := by
    rw [Fin.Ioi_succ, Finset.prod_map, Fin.Ioi_zero_eq_map, Finset.prod_map]
    refine Finset.prod_congr rfl fun k _ => ?_
    change Ax a b u ⟨k.1 + 2, by omega⟩ - Ax a b u ⟨1, by omega⟩ = u k - b
    rw [Cy, Eo]
  have hrest : ∏ k : Fin N, ∏ j ∈ Finset.Ioi k.succ.succ,
      (Ax a b u j - Ax a b u k.succ.succ) =
      ∏ k : Fin N, ∏ l ∈ Finset.Ioi k, (u l - u k) := by
    refine Finset.prod_congr rfl fun k _ => ?_
    rw [Fin.Ioi_succ, Finset.prod_map, Fin.Ioi_succ, Finset.prod_map]
    refine Finset.prod_congr rfl fun l _ => ?_
    change Ax a b u ⟨l.1 + 2, by omega⟩ - Ax a b u ⟨k.1 + 2, by omega⟩ = u l - u k
    rw [Cy, Cy]
  rw [h0, h1, hrest, Finset.prod_mul_distrib]
  ring
lemma cube_sub_cube_ω {a : ℕ} (ha : a = 1 \/ a = 2) (u y : QOmega) :
    u ^ 3 - y ^ 3 = (u - ω ^ a * y) * (u - y) * (u - ω ^ (2 * a) * y) := by
  rcases ha with rfl | rfl
  . apply QOmega.ext <;> simp [pow_succ] <;> ring
  . apply QOmega.ext <;> simp [pow_succ] <;> ring
lemma Av {N r a : ℕ} (hr : r = 1 \/ r = 2) (ha : a = 1 \/ a = 2)
    (y : QOmega) (u : Fin N -> QOmega) :
    A6 (A4 (N + 2) r) (Ax (ω ^ a * y) y u) =
      (if r = 1 then 1 else -(ω ^ (2 * a)) * y) * (∏ k : Fin N, (u k - ω ^ (2 * a) * y)) * A6 (A4 N r) u := by
  let F : (Fin (N + 1) -> QOmega) -> QOmega := fun w =>
    let y0 := w 0
    let u0 : Fin N -> QOmega := fun k => w k.succ
    A6 (A4 (N + 2) r) (Ax (ω ^ a * y0) y0 u0) - (if r = 1 then 1 else -(ω ^ (2 * a)) * y0) * (∏ k : Fin N, (u0 k - ω ^ (2 * a) * y0)) * A6 (A4 N r) u0
  suffices hF : ∀ w, F w = 0 by
    have h0 := hF (Fin.cons y u)
    simpa [F, sub_eq_zero] using h0
  apply Aw F
  ·
    intro w i
    have hLHS : ∃ p : Polynomial QOmega, ∀ t : QOmega,
        A6 (A4 (N + 2) r)
          (Ax (ω ^ a * Function.update w i t 0) (Function.update w i t 0)
            (fun k => Function.update w i t k.succ)) = p.eval t := by
      let φ : MvPolynomial (Fin (N + 2)) QOmega →+* Polynomial QOmega :=
        MvPolynomial.eval₂Hom Polynomial.C (fun j : Fin (N + 2) =>
          if j.1 = 0 then
            if (0 : Fin (N + 1)) = i then Polynomial.C (ω ^ a) * Polynomial.X
            else Polynomial.C (ω ^ a * w 0)
          else if j.1 = 1 then
            if (0 : Fin (N + 1)) = i then Polynomial.X
            else Polynomial.C (w 0)
          else
            let k : Fin (N + 1) := ⟨j.1 - 1, by omega⟩
            if k = i then Polynomial.X else Polynomial.C (w k))
      refine ⟨φ (B5 (A4 (N + 2) r)), fun t => ?_⟩
      unfold A6
      induction B5 (A4 (N + 2) r) using MvPolynomial.induction_on with
      | C c => simp [φ]
      | add p1 p2 h1 h2 => simp [φ, h1, h2]
      | mul_X p1 j h1 =>
        simp only [map_mul, Polynomial.eval_mul, h1, φ, MvPolynomial.eval₂Hom_X', MvPolynomial.eval_X]
        by_cases hj0 : j.1 = 0
        . have : Ax (ω ^ a * Function.update w i t 0) (Function.update w i t 0)
              (fun k => Function.update w i t k.succ) j = ω ^ a * Function.update w i t 0 := by
            simp [Ax, hj0]
          rw [this, if_pos hj0]
          by_cases hi0 : (0 : Fin (N + 1)) = i
          . subst hi0; simp
          . simp [hi0, Function.update_of_ne hi0]
        . by_cases hj1 : j.1 = 1
          . have : Ax (ω ^ a * Function.update w i t 0) (Function.update w i t 0)
                (fun k => Function.update w i t k.succ) j = Function.update w i t 0 := by
              simp [Ax, hj0, hj1]
            rw [this, if_neg hj0, if_pos hj1]
            by_cases hi0 : (0 : Fin (N + 1)) = i
            . subst hi0; simp
            . simp [hi0, Function.update_of_ne hi0]
          . have hsub : (⟨j.1 - 2, by omega⟩ : Fin N).succ = ⟨j.1 - 1, by omega⟩ := by
              ext; simp; omega
            have : Ax (ω ^ a * Function.update w i t 0) (Function.update w i t 0)
                (fun k => Function.update w i t k.succ) j =
                Function.update w i t ⟨j.1 - 1, by omega⟩ := by
              simp [Ax, hj0, hj1, hsub]
            rw [this, if_neg hj0, if_neg hj1]
            by_cases hik : (⟨j.1 - 1, by omega⟩ : Fin (N + 1)) = i
            . rw [if_pos hik, hik, Function.update_self, Polynomial.eval_X]
            . rw [if_neg hik, Function.update_of_ne hik, Polynomial.eval_C]
    have hRHS_s : ∃ p : Polynomial QOmega, ∀ t : QOmega,
        A6 (A4 N r) (fun k => Function.update w i t k.succ) = p.eval t := by
      refine Fin.cases ?_ (fun i' => ?_) i
      . refine ⟨Polynomial.C (A6 (A4 N r) (fun k => w k.succ)), fun t => ?_⟩
        simp [Function.update_of_ne (Fin.succ_ne_zero _)]
      . obtain ⟨p, hp⟩ := An (B5 (A4 N r)) (fun k => w k.succ) i'
        refine ⟨p, fun t => ?_⟩
        rw [<- hp t]
        unfold A6
        congr 2
        funext k
        by_cases hk : k = i'
        . subst hk; simp
        . simp [hk, Function.update_of_ne (Fin.succ_injective _ |>.ne hk)]
    have hRHS_p : ∃ p : Polynomial QOmega, ∀ t : QOmega,
        (if r = 1 then (1 : QOmega) else -(ω ^ (2 * a)) * Function.update w i t 0) * (∏ k : Fin N, (Function.update w i t k.succ - ω ^ (2 * a) * Function.update w i t 0)) =
          p.eval t := by
      let p0 : Polynomial QOmega :=
        if (0 : Fin (N + 1)) = i then Polynomial.X else Polynomial.C (w 0)
      let pf : Polynomial QOmega :=
        if r = 1 then 1 else Polynomial.C (-(ω ^ (2 * a))) * p0
      let pk : Fin N -> Polynomial QOmega := fun k =>
        (if k.succ = i then Polynomial.X else Polynomial.C (w k.succ)) - Polynomial.C (ω ^ (2 * a)) * p0
      refine ⟨pf * ∏ k : Fin N, pk k, fun t => ?_⟩
      have hp0 : p0.eval t = Function.update w i t 0 := by
        dsimp [p0]
        by_cases h0 : (0 : Fin (N + 1)) = i
        . subst h0; simp
        . simp [h0, Function.update_of_ne h0]
      simp only [Polynomial.eval_mul, Polynomial.eval_prod]
      congr 1
      . dsimp [pf]; split_ifs <;> simp [hp0]
      . refine Finset.prod_congr rfl fun k _ => ?_
        dsimp [pk]
        simp only [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_C, hp0]
        by_cases hk : k.succ = i
        . subst hk; simp
        . simp [hk, Function.update_of_ne hk]
    obtain ⟨p1, hp1⟩ := hLHS
    obtain ⟨p2, hp2⟩ := hRHS_s
    obtain ⟨p3, hp3⟩ := hRHS_p
    refine ⟨p1 - p3 * p2, fun t => ?_⟩
    simp only [F, Polynomial.eval_sub, Polynomial.eval_mul, <- hp1 t, <- hp2 t, <- hp3 t]
  ·
    intro f hf
    let y0 : QOmega := ((f 0 + 1 : ℕ) : QOmega)
    let u0 : Fin N -> QOmega := fun k => ((f k.succ + 1 : ℕ) : QOmega)
    let v0 := Ax (ω ^ a * y0) y0 u0
    have hv_inj : Function.Injective v0 := by
      have hpos : ∀ k : Fin (N + 1), ((f k + 1 : ℕ) : ℚ) ≠ 0 := fun k => by positivity
      intro i j hij
      by_cases hi0 : i.1 = 0 <;> by_cases hj0 : j.1 = 0
      . exact Fin.ext (by omega)
      . exfalso
        by_cases hj1 : j.1 = 1
        . have : ω ^ a * y0 = y0 := by simpa [v0, Ax, hi0, hj0, hj1] using hij
          have hy0_ne : y0 ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero _)
          have hω : ω ^ a = 1 := mul_right_cancel₀ hy0_ne (by simpa using this)
          rcases ha with rfl | rfl
          . exact ω_sub_one_ne_zero (sub_eq_zero.mpr (by simpa using hω))
          . exact ω_sq_sub_one_ne_zero (sub_eq_zero.mpr hω)
        . have : ω ^ a * y0 = u0 ⟨j.1 - 2, by omega⟩ := by
            simpa [v0, Ax, hi0, hj0, hj1] using hij
          have hq1 : ((f 0 + 1 : ℕ) : ℚ) ≠ 0 := hpos 0
          rcases ha with rfl | rfl
          . have h1 : ω * (((f 0 + 1 : ℕ) : ℚ) : QOmega) =
                (((f (⟨j.1 - 2, by omega⟩ : Fin N).succ + 1 : ℕ) : ℚ) : QOmega) := by
              simpa [y0, u0] using this
            exact ω_mul_rat_ne_rat hq1 h1
          . have h2 : ω * (((f ⟨j.1 - 1, by omega⟩ + 1 : ℕ) : ℚ) : QOmega) =
                (((f 0 + 1 : ℕ) : ℚ) : QOmega) := by
              have hmul := congrArg (ω * ·) this
              rw [<- mul_assoc, <- pow_succ', show 1 + 2 = 3 by rfl, ω_cube, one_mul] at hmul
              have hsub : (⟨j.1 - 2, by omega⟩ : Fin N).succ = ⟨j.1 - 1, by omega⟩ := by
                ext; simp; omega
              simpa [y0, u0, hsub] using hmul.symm
            exact ω_mul_rat_ne_rat (hpos _) h2
      . exfalso
        by_cases hi1 : i.1 = 1
        . have : y0 = ω ^ a * y0 := by simpa [v0, Ax, hi0, hj0, hi1] using hij
          have hy0_ne : y0 ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero _)
          have hω : ω ^ a = 1 := mul_right_cancel₀ hy0_ne (by simpa using this.symm)
          rcases ha with rfl | rfl
          . exact ω_sub_one_ne_zero (sub_eq_zero.mpr (by simpa using hω))
          . exact ω_sq_sub_one_ne_zero (sub_eq_zero.mpr hω)
        . have : u0 ⟨i.1 - 2, by omega⟩ = ω ^ a * y0 := by
            simpa [v0, Ax, hi0, hj0, hi1] using hij
          have hq1 : ((f 0 + 1 : ℕ) : ℚ) ≠ 0 := hpos 0
          rcases ha with rfl | rfl
          . have h1 : ω * (((f 0 + 1 : ℕ) : ℚ) : QOmega) =
                (((f (⟨i.1 - 2, by omega⟩ : Fin N).succ + 1 : ℕ) : ℚ) : QOmega) := by
              simpa [y0, u0] using this.symm
            exact ω_mul_rat_ne_rat hq1 h1
          . have h2 : ω * (((f ⟨i.1 - 1, by omega⟩ + 1 : ℕ) : ℚ) : QOmega) =
                (((f 0 + 1 : ℕ) : ℚ) : QOmega) := by
              have hmul := congrArg (ω * ·) this.symm
              rw [<- mul_assoc, <- pow_succ', show 1 + 2 = 3 by rfl, ω_cube, one_mul] at hmul
              have hsub : (⟨i.1 - 2, by omega⟩ : Fin N).succ = ⟨i.1 - 1, by omega⟩ := by
                ext; simp; omega
              simpa [y0, u0, hsub] using hmul.symm
            exact ω_mul_rat_ne_rat (hpos _) h2
      . by_cases hi1 : i.1 = 1 <;> by_cases hj1 : j.1 = 1
        . exact Fin.ext (by omega)
        . exfalso
          have : y0 = u0 ⟨j.1 - 2, by omega⟩ := by simpa [v0, Ax, hi0, hj0, hi1, hj1] using hij
          have hnat : f 0 + 1 = f (⟨j.1 - 2, by omega⟩ : Fin N).succ + 1 := Nat.cast_injective this
          have hfeq := hf (by omega : f 0 = f (⟨j.1 - 2, by omega⟩ : Fin N).succ)
          exact Fin.succ_ne_zero _ hfeq.symm
        . exfalso
          have : u0 ⟨i.1 - 2, by omega⟩ = y0 := by simpa [v0, Ax, hi0, hj0, hi1, hj1] using hij
          have hnat : f (⟨i.1 - 2, by omega⟩ : Fin N).succ + 1 = f 0 + 1 := Nat.cast_injective this
          have hfeq := hf (by omega : f (⟨i.1 - 2, by omega⟩ : Fin N).succ = f 0)
          exact Fin.succ_ne_zero _ hfeq
        . have : u0 ⟨i.1 - 2, by omega⟩ = u0 ⟨j.1 - 2, by omega⟩ := by
            simpa [v0, Ax, hi0, hj0, hi1, hj1] using hij
          have hnat : f (⟨i.1 - 2, by omega⟩ : Fin N).succ + 1 =
              f (⟨j.1 - 2, by omega⟩ : Fin N).succ + 1 := Nat.cast_injective this
          have hfeq := hf (by omega :
            f (⟨i.1 - 2, by omega⟩ : Fin N).succ = f (⟨j.1 - 2, by omega⟩ : Fin N).succ)
          have hval := congrArg Fin.val hfeq
          simp at hval
          exact Fin.ext (by omega)
    have hvd_ne : (Matrix.vandermonde v0).det ≠ 0 :=
      Matrix.det_vandermonde_ne_zero_iff.mpr hv_inj
    dsimp only [F]
    rw [sub_eq_zero]
    apply mul_left_cancel₀ hvd_ne
    rw [B3, Dx ha y0 u0, E7 (ω ^ a * y0) y0 u0, <- B3]
    have hprod_cube : ∏ k : Fin N, (u0 k ^ 3 - y0 ^ 3) =
        (∏ k : Fin N, (u0 k - ω ^ a * y0) * (u0 k - y0)) * (∏ k : Fin N, (u0 k - ω ^ (2 * a) * y0)) := by
      rw [<- Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun k _ => cube_sub_cube_ω ha (u0 k) y0
    rw [hprod_cube]
    have hcoeff : (1 - ω ^ (a * r)) * y0 ^ r =
        (y0 - ω ^ a * y0) * (if r = 1 then 1 else -(ω ^ (2 * a)) * y0) := by
      rcases hr with rfl | rfl <;> rcases ha with rfl | rfl <;>
        (apply QOmega.ext <;> simp [pow_succ, sq] <;> ring)
    rw [hcoeff]
    ring
lemma Cv {N r : ℕ} (hN : 3 <= N) (hr : r = 1 \/ r = 2)
    (v : Fin N -> QOmega) (u : QOmega)
    (h0 : v ⟨0, by omega⟩ = u)
    (h1 : v ⟨1, by omega⟩ = ω * u)
    (h2 : v ⟨2, by omega⟩ = ω ^ 2 * u) :
    A6 (A4 N r) v = 0 := by
  obtain ⟨m, rfl⟩ : ∃ m, N = m + 3 := ⟨N - 3, by omega⟩
  let vec : (Fin (m + 1) -> QOmega) -> Fin (m + 3) -> QOmega := fun w i =>
    if hi0 : i.1 = 0 then w 0
    else if hi1 : i.1 = 1 then ω * w 0
    else if hi2 : i.1 = 2 then ω ^ 2 * w 0
    else w ⟨i.1 - 2, by omega⟩
  let G : (Fin (m + 1) -> QOmega) -> QOmega := fun w => A6 (A4 (m + 3) r) (vec w)
  suffices hG : ∀ w, G w = 0 by
    let w0 : Fin (m + 1) -> QOmega := fun k =>
      if hk : k.1 = 0 then u else v ⟨k.1 + 2, by omega⟩
    have hv_eq : v = vec w0 := by
      funext i
      dsimp only [vec, w0]
      by_cases hi0 : i.1 = 0
      . have hi : i = ⟨0, by omega⟩ := Fin.ext hi0; rw [hi, h0]; simp
      . by_cases hi1 : i.1 = 1
        . have hi : i = ⟨1, by omega⟩ := Fin.ext hi1; rw [hi, h1]; simp
        . by_cases hi2 : i.1 = 2
          . have hi : i = ⟨2, by omega⟩ := Fin.ext hi2; rw [hi, h2]; simp
          . simp only [hi0, hi1, hi2, ↓reduceDIte]
            have hne0 : i.1 - 2 ≠ 0 := by omega
            simp only [hne0, ↓reduceDIte]
            congr 1; ext; simp; omega
    rw [hv_eq]; exact hG w0
  apply Aw G
  . intro w idx
    let φ : MvPolynomial (Fin (m + 3)) QOmega →+* Polynomial QOmega :=
      MvPolynomial.eval₂Hom Polynomial.C (fun j : Fin (m + 3) =>
        if j.1 = 0 then
          if (0 : Fin (m + 1)) = idx then Polynomial.X else Polynomial.C (w 0)
        else if j.1 = 1 then
          if (0 : Fin (m + 1)) = idx then Polynomial.C ω * Polynomial.X else Polynomial.C (ω * w 0)
        else if j.1 = 2 then
          if (0 : Fin (m + 1)) = idx then Polynomial.C (ω ^ 2) * Polynomial.X
          else Polynomial.C (ω ^ 2 * w 0)
        else
          let k : Fin (m + 1) := ⟨j.1 - 2, by omega⟩
          if k = idx then Polynomial.X else Polynomial.C (w k))
    refine ⟨φ (B5 (A4 (m + 3) r)), fun t => ?_⟩
    dsimp only [G, A6]
    induction B5 (A4 (m + 3) r) using MvPolynomial.induction_on with
    | C c => simp [φ]
    | add a b ha hb => simp [φ, ha, hb]
    | mul_X a j ha =>
      simp only [map_mul, Polynomial.eval_mul, ha, φ, MvPolynomial.eval₂Hom_X', MvPolynomial.eval_X]
      dsimp only [vec]
      by_cases hj0 : j.1 = 0
      . simp only [hj0, ↓reduceDIte, ↓reduceIte]
        by_cases h0i : (0 : Fin (m + 1)) = idx
        . subst h0i; simp
        . simp [h0i, Function.update_of_ne h0i]
      . by_cases hj1 : j.1 = 1
        . simp only [hj0, hj1, ↓reduceDIte, ↓reduceIte]
          by_cases h0i : (0 : Fin (m + 1)) = idx
          . subst h0i; simp
          . simp [h0i, Function.update_of_ne h0i]
        . by_cases hj2 : j.1 = 2
          . simp only [hj0, hj1, hj2, ↓reduceDIte, ↓reduceIte]
            by_cases h0i : (0 : Fin (m + 1)) = idx
            . subst h0i; simp
            . simp [h0i, Function.update_of_ne h0i]
          . simp only [hj0, hj1, hj2, ↓reduceDIte, ↓reduceIte]
            by_cases hki : (⟨j.1 - 2, by omega⟩ : Fin (m + 1)) = idx
            . rw [if_pos hki, hki, Function.update_self, Polynomial.eval_X]
            . rw [if_neg hki, Function.update_of_ne hki, Polynomial.eval_C]
  . intro f hf
    let w0 : Fin (m + 1) -> QOmega := fun k => ((f k + 1 : ℕ) : QOmega)
    let v0 := vec w0
    have hv0_inj : Function.Injective v0 := by
      have hpos : ∀ k : Fin (m + 1), ((f k + 1 : ℕ) : ℚ) ≠ 0 := fun k => by positivity
      intro i j hij
      have hω1 : ∀ k : Fin (m + 1), ω * w0 0 ≠ w0 k := fun k =>
        ω_mul_rat_ne_rat (hpos 0)
      have hω2 : ∀ k : Fin (m + 1), ω ^ 2 * w0 0 ≠ w0 k := fun k h => by
        have hmul := congrArg (ω * ·) h
        rw [<- mul_assoc, <- pow_succ', show 1 + 2 = 3 by rfl, ω_cube, one_mul] at hmul
        exact ω_mul_rat_ne_rat (hpos k) hmul.symm
      have hω12 : ω * w0 0 ≠ ω ^ 2 * w0 0 := ω_mul_rat_ne_ω_sq_mul_rat (hpos 0) (hpos 0)
      dsimp only [v0, vec] at hij
      split_ifs at hij with hi0 hj0 hj1 hj2 hj0' hj1' hj2' hi1 hi2 hj0'' hj1'' hj2''
      all_goals try exact Fin.ext (by omega)
      all_goals try exact absurd hij.symm (hω1 _)
      all_goals try exact absurd hij (hω1 _)
      all_goals try exact absurd hij.symm (hω2 _)
      all_goals try exact absurd hij (hω2 _)
      all_goals try exact absurd hij hω12
      all_goals try exact absurd hij.symm hω12
      ·
        have hnat : f 0 + 1 = f ⟨j.1 - 2, by omega⟩ + 1 := Nat.cast_injective hij
        have hfeq := hf (by omega : f 0 = f ⟨j.1 - 2, by omega⟩)
        have hval := congrArg Fin.val hfeq; simp at hval; omega
      ·
        have hnat : f ⟨i.1 - 2, by omega⟩ + 1 = f 0 + 1 := Nat.cast_injective hij
        have hfeq := hf (by omega : f ⟨i.1 - 2, by omega⟩ = f 0)
        have hval := congrArg Fin.val hfeq; simp at hval; omega
      ·
        have hnat : f ⟨i.1 - 2, by omega⟩ + 1 = f ⟨j.1 - 2, by omega⟩ + 1 := Nat.cast_injective hij
        have hfeq := hf (by omega : f ⟨i.1 - 2, by omega⟩ = f ⟨j.1 - 2, by omega⟩)
        have hval := congrArg Fin.val hfeq; simp at hval; exact Fin.ext (by omega)
    have hvd_ne : (Matrix.vandermonde v0).det ≠ 0 :=
      Matrix.det_vandermonde_ne_zero_iff.mpr hv0_inj
    have halt0 : (B4 (A4 (m + 3) r) v0).det = 0 := by
      let A := B4 (A4 (m + 3) r) v0
      let r0 : Fin (m + 3) := ⟨0, by omega⟩
      let r1 : Fin (m + 3) := ⟨1, by omega⟩
      let r2 : Fin (m + 3) := ⟨2, by omega⟩
      have h01 : r0 ≠ r1 := fun h => by have := congrArg Fin.val h; simp [r0, r1] at this
      have h02 : r0 ≠ r2 := fun h => by have := congrArg Fin.val h; simp [r0, r2] at this
      have hstep1 : A.det = (A.updateRow r0 (A r0 + ω ^ r • A r1)).det := by
        rw [Matrix.det_updateRow_add_smul_self A h01]
      let A1 := A.updateRow r0 (A r0 + ω ^ r • A r1)
      have hstep2 : A1.det = (A1.updateRow r0 (A1 r0 + ω ^ (2 * r) • A1 r2)).det := by
        rw [Matrix.det_updateRow_add_smul_self A1 h02]
      rw [hstep1, hstep2]
      apply Matrix.det_eq_zero_of_row_eq_zero r0
      intro j
      have hA1_r0 : A1 r0 j = A r0 j + ω ^ r * A r1 j := by simp [A1]
      have hA1_r2 : A1 r2 j = A r2 j := by simp [A1, h02.symm]
      simp only [Matrix.updateRow_self, Pi.add_apply, Pi.smul_apply, smul_eq_mul, hA1_r0, hA1_r2]
      have hv0 : v0 r0 = w0 0 := by simp [v0, vec, r0]
      have hv1 : v0 r1 = ω * w0 0 := by simp [v0, vec, r1]
      have hv2 : v0 r2 = ω ^ 2 * w0 0 := by simp [v0, vec, r2]
      simp only [A, B4, Matrix.of_apply, hv0, hv1, hv2, mul_pow]
      set e := A4 (m + 3) r j
      have hpow : (1 + ω ^ r * ω ^ e + ω ^ (2 * r) * (ω ^ 2) ^ e) = 0 := by
        have hmod := F5 hr j
        have hωe : ∀ k : ℕ, ω ^ k = ω ^ (k % 3) := fun k => by
          conv_lhs => rw [<- Nat.div_add_mod k 3]
          rw [pow_add, pow_mul, ω_cube, one_pow, one_mul]
        rw [<- pow_mul, <- pow_add, <- pow_add, hωe (r + e), hωe (2 * r + 2 * e)]
        rcases hr with rfl | rfl <;> rcases hmod with h | h
        . have h1 : (1 + e) % 3 = 1 := by omega
          have h2 : (2 * 1 + 2 * e) % 3 = 2 := by omega
          rw [h1, h2]; apply QOmega.ext <;> simp [sq]
        . have h1 : (1 + e) % 3 = 2 := by omega
          have h2 : (2 * 1 + 2 * e) % 3 = 1 := by omega
          rw [h1, h2]; apply QOmega.ext <;> simp [sq]
        . have h1 : (2 + e) % 3 = 2 := by omega
          have h2 : (2 * 2 + 2 * e) % 3 = 1 := by omega
          rw [h1, h2]; apply QOmega.ext <;> simp [sq]
        . have h1 : (2 + e) % 3 = 1 := by omega
          have h2 : (2 * 2 + 2 * e) % 3 = 2 := by omega
          rw [h1, h2]; apply QOmega.ext <;> simp [sq]
      calc w0 0 ^ e + ω ^ r * (ω ^ e * w0 0 ^ e) + ω ^ (2 * r) * ((ω ^ 2) ^ e * w0 0 ^ e)
          = (1 + ω ^ r * ω ^ e + ω ^ (2 * r) * (ω ^ 2) ^ e) * w0 0 ^ e := by ring
        _ = 0 := by rw [hpow, zero_mul]
    have hmul := B3 (A4 (m + 3) r) v0
    rw [halt0] at hmul
    exact (mul_eq_zero.mp hmul).resolve_left hvd_ne
lemma Ds {N : ℕ} (μ : Fin N -> ℕ) (hμ : StrictMono μ) :
    (∏ i : Fin N, ∏ j ∈ Finset.Ioi i, ((j.1 - i.1 : ℕ) : QOmega)) * A6 μ (fun _ => 1) =
    ∏ i : Fin N, ∏ j ∈ Finset.Ioi i, ((μ j - μ i : ℕ) : QOmega) := by
  let φ : MvPolynomial (Fin N) QOmega →+* Polynomial QOmega :=
    MvPolynomial.eval₂Hom Polynomial.C (fun i : Fin N => Polynomial.X ^ i.1)
  have hφ_eq := congrArg φ (Bm μ)
  rw [map_mul] at hφ_eq
  let geom (a b : ℕ) : Polynomial QOmega :=
    Polynomial.X ^ a * ∑ k ∈ Finset.range (b - a), Polynomial.X ^ k
  have hgeom : ∀ a b : ℕ, a <= b -> (Polynomial.X : Polynomial QOmega) ^ b - Polynomial.X ^ a = (Polynomial.X - 1) * geom a b := by
    intro a b hab
    dsimp only [geom]
    have hsum : (Polynomial.X - 1 : Polynomial QOmega) * ∑ k ∈ Finset.range (b - a), Polynomial.X ^ k = Polynomial.X ^ (b - a) - 1 := by
      rw [mul_comm, geom_sum_mul]
    calc (Polynomial.X : Polynomial QOmega) ^ b - Polynomial.X ^ a
        = Polynomial.X ^ a * (Polynomial.X ^ (b - a) - 1) := by
          rw [mul_sub, mul_one, <- pow_add, Nat.add_sub_cancel' hab]
      _ = Polynomial.X ^ a * ((Polynomial.X - 1) * ∑ k ∈ Finset.range (b - a), Polynomial.X ^ k) := by
          rw [hsum]
      _ = (Polynomial.X - 1) * (Polynomial.X ^ a * ∑ k ∈ Finset.range (b - a), Polynomial.X ^ k) := by
          ring
  have hgeom_eval1 : ∀ a b : ℕ, (geom a b).eval 1 = ((b - a : ℕ) : QOmega) := by
    intro a b
    simp [geom]
  have hφ_alt : φ (By μ) =
      ∏ i : Fin N, ∏ j ∈ Finset.Ioi i, (Polynomial.X ^ μ j - Polynomial.X ^ μ i) := by
    unfold By
    rw [RingHom.map_det]
    have hm : φ.mapMatrix (B4 μ (MvPolynomial.X : Fin N -> MvPolynomial (Fin N) QOmega)) =
        Matrix.transpose (Matrix.vandermonde (fun j : Fin N => (Polynomial.X : Polynomial QOmega) ^ μ j)) := by
      ext i j
      simp [B4, φ, <- pow_mul, mul_comm]
    rw [hm, Matrix.det_transpose, Matrix.det_vandermonde]
  have hφ_vand : φ (Bk N) =
      ∏ i : Fin N, ∏ j ∈ Finset.Ioi i, (Polynomial.X ^ j.1 - Polynomial.X ^ i.1) := by
    rw [C3, map_prod]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [map_prod]
    refine Finset.prod_congr rfl fun j _ => by simp [φ]
  rw [hφ_vand, hφ_alt] at hφ_eq
  let P : Polynomial QOmega := ∏ i : Fin N, ∏ _j ∈ Finset.Ioi i, (Polynomial.X - 1)
  have hP_ne : P ≠ 0 := by
    refine Finset.prod_ne_zero_iff.mpr fun i _ => Finset.prod_ne_zero_iff.mpr fun j _ => ?_
    exact Polynomial.X_sub_C_ne_zero 1
  have hLHS_fac : (∏ i : Fin N, ∏ j ∈ Finset.Ioi i, (Polynomial.X ^ j.1 - Polynomial.X ^ i.1)) =
      P * ∏ i : Fin N, ∏ j ∈ Finset.Ioi i, geom i.1 j.1 := by
    dsimp only [P]
    rw [<- Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [<- Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun j hj => ?_
    have hij : i < j := Finset.mem_Ioi.mp hj
    exact hgeom i.1 j.1 (Nat.le_of_lt hij)
  have hRHS_fac : (∏ i : Fin N, ∏ j ∈ Finset.Ioi i, (Polynomial.X ^ μ j - Polynomial.X ^ μ i)) =
      P * ∏ i : Fin N, ∏ j ∈ Finset.Ioi i, geom (μ i) (μ j) := by
    dsimp only [P]
    rw [<- Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [<- Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun j hj => ?_
    have hij : i < j := Finset.mem_Ioi.mp hj
    exact hgeom (μ i) (μ j) (le_of_lt (hμ hij))
  rw [hLHS_fac, hRHS_fac, mul_assoc] at hφ_eq
  have hcancel := mul_left_cancel₀ hP_ne hφ_eq
  have heval1 := congrArg (Polynomial.eval (1 : QOmega)) hcancel
  simp only [Polynomial.eval_mul, Polynomial.eval_prod, hgeom_eval1] at heval1
  have hφ_eval1 : ∀ p : MvPolynomial (Fin N) QOmega,
      (φ p).eval 1 = MvPolynomial.eval (fun _ => 1) p := by
    intro p
    induction p using MvPolynomial.induction_on with
    | C c => simp [φ]
    | add a b ha hb => simp only [map_add, Polynomial.eval_add, ha, hb]
    | mul_X a k ha =>
      simp only [map_mul, Polynomial.eval_mul, ha, φ, MvPolynomial.eval₂Hom_X', MvPolynomial.eval_X, Polynomial.eval_pow, Polynomial.eval_X, one_pow]
  rw [hφ_eval1] at heval1
  exact heval1
def Bq (w e n s : Bool) : Prop :=
  w.toNat + s.toNat = e.toNat + n.toNat
instance (w e n s : Bool) : Decidable (Bq w e n s) :=
  inferInstanceAs (Decidable (w.toNat + s.toNat = e.toNat + n.toNat))
def W (x y : QOmega) (w e n s : Bool) : QOmega :=
  match w, e, n, s with
  | false, false, false, false => ω * x - y
  | true, true, true, true => ω * x - y
  | false, false, true, true => ω * y - x
  | true, true, false, false => ω * y - x
  | false, true, false, true => (ω - 1) * x
  | true, false, true, false => (ω - 1) * y
  | _, _, _, _ => 0
lemma Fm (w e n s : Bool) :
    W 1 1 w e n s = if Bq w e n s then ω - 1 else 0 := by
  cases w <;> cases e <;> cases n <;> cases s <;>
    simp [W, Bq]
lemma Fv (x y : QOmega) (w e n s : Bool) (h : ¬ Bq w e n s) :
    W x y w e n s = 0 := by
  cases w <;> cases e <;> cases n <;> cases s <;> simp [W, Bq] at h ⊢
noncomputable def Dg (y : QOmega) (w e n s : Bool) : Polynomial QOmega :=
  match w, e, n, s with
  | false, false, false, false => Polynomial.C ω * Polynomial.X - Polynomial.C y
  | true, true, true, true => Polynomial.C ω * Polynomial.X - Polynomial.C y
  | false, false, true, true => Polynomial.C (ω * y) - Polynomial.X
  | true, true, false, false => Polynomial.C (ω * y) - Polynomial.X
  | false, true, false, true => Polynomial.C (ω - 1) * Polynomial.X
  | true, false, true, false => Polynomial.C ((ω - 1) * y)
  | _, _, _, _ => 0
lemma E1 (x y : QOmega) (w e n s : Bool) :
    (Dg y w e n s).eval x = W x y w e n s := by
  cases w <;> cases e <;> cases n <;> cases s <;> simp [Dg, W]
lemma C1 (c : QOmega) :
    (Polynomial.C c * Polynomial.X).natDegree <= 1 := by
  refine le_trans Polynomial.natDegree_mul_le ?_
  rw [Polynomial.natDegree_C, zero_add]
  exact Polynomial.natDegree_X_le
lemma Cj (a b : QOmega) :
    (Polynomial.C a * Polynomial.X - Polynomial.C b).natDegree <= 1 :=
  le_trans (Polynomial.natDegree_sub_le _ _)
    (max_le (C1 a) (by rw [Polynomial.natDegree_C]; exact Nat.zero_le 1))
lemma D6 (a : QOmega) :
    (Polynomial.C a - Polynomial.X).natDegree <= 1 :=
  le_trans (Polynomial.natDegree_sub_le _ _)
    (max_le (by rw [Polynomial.natDegree_C]; exact Nat.zero_le 1) Polynomial.natDegree_X_le)
lemma Dd (y : QOmega) (w e n s : Bool) :
    (Dg y w e n s).natDegree <= 1 := by
  cases w <;> cases e <;> cases n <;> cases s
  . exact Cj _ _
  . exact le_of_eq_of_le Polynomial.natDegree_zero (Nat.zero_le 1)
  . exact le_of_eq_of_le Polynomial.natDegree_zero (Nat.zero_le 1)
  . exact D6 _
  . exact le_of_eq_of_le Polynomial.natDegree_zero (Nat.zero_le 1)
  . exact C1 _
  . exact le_of_eq_of_le Polynomial.natDegree_zero (Nat.zero_le 1)
  . exact le_of_eq_of_le Polynomial.natDegree_zero (Nat.zero_le 1)
  . exact le_of_eq_of_le Polynomial.natDegree_zero (Nat.zero_le 1)
  . exact le_of_eq_of_le Polynomial.natDegree_zero (Nat.zero_le 1)
  . exact le_of_eq_of_le (Polynomial.natDegree_C _) (Nat.zero_le 1)
  . exact le_of_eq_of_le Polynomial.natDegree_zero (Nat.zero_le 1)
  . exact D6 _
  . exact le_of_eq_of_le Polynomial.natDegree_zero (Nat.zero_le 1)
  . exact le_of_eq_of_le Polynomial.natDegree_zero (Nat.zero_le 1)
  . exact Cj _ _
noncomputable def Df (x : QOmega) (w e n s : Bool) : Polynomial QOmega :=
  match w, e, n, s with
  | false, false, false, false => Polynomial.C (ω * x) - Polynomial.X
  | true, true, true, true => Polynomial.C (ω * x) - Polynomial.X
  | false, false, true, true => Polynomial.C ω * Polynomial.X - Polynomial.C x
  | true, true, false, false => Polynomial.C ω * Polynomial.X - Polynomial.C x
  | false, true, false, true => Polynomial.C ((ω - 1) * x)
  | true, false, true, false => Polynomial.C (ω - 1) * Polynomial.X
  | _, _, _, _ => 0
lemma Cl (x y : QOmega) (w e n s : Bool) :
    (Df x w e n s).eval y = W x y w e n s := by
  cases w <;> cases e <;> cases n <;> cases s <;> simp [Df, W]
def RH (u v : QOmega) (i1 i2 o1 o2 : Bool) : QOmega :=
  match i1, i2, o1, o2 with
  | false, false, false, false => ω * u - ω ^ 2 * v
  | true, true, true, true => ω * u - ω ^ 2 * v
  | false, true, false, true => (ω - ω ^ 2) * v
  | true, false, true, false => (ω - ω ^ 2) * u
  | false, true, true, false => v - u
  | true, false, false, true => v - u
  | _, _, _, _ => 0
def RV (u v : QOmega) (a b c d : Bool) : QOmega :=
  match a, b, c, d with
  | false, false, false, false => ω * u - ω ^ 2 * v
  | true, true, true, true => ω * u - ω ^ 2 * v
  | false, true, false, true => (ω - ω ^ 2) * u
  | true, false, true, false => (ω - ω ^ 2) * v
  | false, true, true, false => v - u
  | true, false, false, true => v - u
  | _, _, _, _ => 0
lemma ω_pow_four : ω ^ 4 = ω := by
  rw [show (4 : ℕ) = 3 + 1 by rfl, pow_add, ω_cube, one_mul, pow_one]
lemma ω_pow_five : ω ^ 5 = -ω - 1 := by
  rw [show (5 : ℕ) = 3 + 2 by rfl, pow_add, ω_cube, one_mul, ω_sq]
lemma ω_pow_six : ω ^ 6 = 1 := by
  rw [show (6 : ℕ) = 3 * 2 by rfl, pow_mul, ω_cube, one_pow]
lemma ω_pow_seven : ω ^ 7 = ω := by
  rw [show (7 : ℕ) = 6 + 1 by rfl, pow_add, ω_pow_six, one_mul, pow_one]
lemma ω_pow_eight : ω ^ 8 = -ω - 1 := by
  rw [show (8 : ℕ) = 6 + 2 by rfl, pow_add, ω_pow_six, one_mul, ω_sq]
lemma ω_pow_nine : ω ^ 9 = 1 := by
  rw [show (9 : ℕ) = 3 * 3 by rfl, pow_mul, ω_cube, one_pow]
lemma G3 (x1 x2 y : QOmega) (i1 i2 o1 o2 n s : Bool) :
    (∑ m1 : Bool, ∑ m2 : Bool, ∑ mv : Bool,
      RH x1 x2 i1 i2 m1 m2 * W x1 y m1 o1 mv s * W x2 y m2 o2 n mv) =
    (∑ m1 : Bool, ∑ m2 : Bool, ∑ mv : Bool,
      W x2 y i1 m1 mv s * W x1 y i2 m2 n mv * RH x1 x2 m1 m2 o1 o2) := by
  cases i1 <;> cases i2 <;> cases o1 <;> cases o2 <;> cases n <;> cases s <;>
    simp only [Fintype.sum_bool, RH, W, zero_mul, mul_zero, add_zero, zero_add] <;>
    (ring_nf <;> simp only [ω_sq, ω_cube, ω_pow_four, ω_pow_five] <;> ring)
lemma Fn (x y1 y2 : QOmega) (wE eE n1 n2 s1 s2 : Bool) :
    (∑ m1 : Bool, ∑ m2 : Bool, ∑ mh : Bool,
      RV y1 y2 n1 n2 m1 m2 * W x y1 wE mh m1 s1 * W x y2 mh eE m2 s2) =
    (∑ m1 : Bool, ∑ m2 : Bool, ∑ mh : Bool,
      W x y2 wE mh n1 m1 * W x y1 mh eE n2 m2 * RV y1 y2 m1 m2 s1 s2) := by
  cases wE <;> cases eE <;> cases n1 <;> cases n2 <;> cases s1 <;> cases s2 <;>
    simp only [Fintype.sum_bool, RV, W, zero_mul, mul_zero, add_zero, zero_add] <;>
    (ring_nf <;> simp only [ω_sq, ω_cube, ω_pow_four, ω_pow_five] <;> ring)
lemma Fw (x y1 y2 : QOmega) (wE eE n1 n2 s1 s2 : Bool) :
    (∑ m1 : Bool, ∑ m2 : Bool, ∑ mh : Bool,
      W x y2 wE mh n1 m1 * W x y1 mh eE n2 m2 * RV y1 y2 (!s2) (!s1) (!m2) (!m1)) =
    (∑ m1 : Bool, ∑ m2 : Bool, ∑ mh : Bool,
      RV y1 y2 (!m2) (!m1) (!n2) (!n1) * W x y1 wE mh m1 s1 * W x y2 mh eE m2 s2) := by
  cases wE <;> cases eE <;> cases n1 <;> cases n2 <;> cases s1 <;> cases s2 <;>
    simp only [Fintype.sum_bool, Bool.not_false, Bool.not_true, RV, W, zero_mul, mul_zero, add_zero, zero_add] <;>
    (ring_nf <;> simp only [ω_sq, ω_cube, ω_pow_four, ω_pow_five] <;> ring)
def Dz (u y : QOmega) (s : Bool) (vec : Bool × Bool × Bool -> QOmega)
    (e : Bool × Bool × Bool) : QOmega :=
  ∑ h0 : Bool, ∑ h1 : Bool, ∑ h2 : Bool, ∑ m1 : Bool, ∑ m2 : Bool,
    vec (h0, h1, h2) * W u y h0 e.1 false m1 * W (ω * u) y h1 e.2.1 m1 m2 * W (ω ^ 2 * u) y h2 e.2.2 m2 s
def Cz (vec : Bool × Bool × Bool -> QOmega) : Prop :=
  vec (false, false, true) = ω ^ 2 * vec (false, true, false) - ω * vec (true, false, false) ∧
  vec (false, true, true) = ω ^ 2 * vec (true, false, true) - ω * vec (true, true, false) ∧
  vec (true, true, true) = 0
lemma Ei :
    Cz (fun h => if h = (false, false, false) then 1 else 0) := by
  simp [Cz]
lemma Dm (u y : QOmega) (s : Bool) (vec : Bool × Bool × Bool -> QOmega)
    (hV : Cz vec) : Cz (Dz u y s vec) := by
  rcases hV with ⟨h1, h2, h3⟩
  refine ⟨?_, ?_, ?_⟩
  . cases s <;>
      simp only [Dz, Fintype.sum_bool, W, h1, h2, h3, zero_mul, mul_zero, add_zero, zero_add] <;>
      try (ring_nf; simp only [ω_sq, ω_cube, ω_pow_four, ω_pow_five, ω_pow_six, ω_pow_seven, ω_pow_eight, ω_pow_nine]; ring)
  . cases s <;>
      simp only [Dz, Fintype.sum_bool, W, h1, h2, h3, zero_mul, mul_zero, add_zero, zero_add] <;>
      try (ring_nf; simp only [ω_sq, ω_cube, ω_pow_four, ω_pow_five, ω_pow_six, ω_pow_seven, ω_pow_eight, ω_pow_nine]; ring)
  . cases s <;>
      simp only [Dz, Fintype.sum_bool, W, h1, h2, h3, zero_mul, mul_zero, add_zero, zero_add] <;>
      try (ring_nf; simp only [ω_sq, ω_cube, ω_pow_four, ω_pow_five, ω_pow_six, ω_pow_seven, ω_pow_eight, ω_pow_nine]; ring)
def Dq (u : QOmega) (vec : Bool × Bool × Bool -> QOmega)
    (e : Bool × Bool) : QOmega :=
  ∑ h0 : Bool, ∑ h1 : Bool, ∑ h2 : Bool, ∑ m1 : Bool,
    vec (h0, h1, h2) * W u (ω ^ 2 * u) h0 e.1 false m1 * W (ω * u) (ω ^ 2 * u) h1 e.2 m1 h2
def En (u y : QOmega) (s : Bool) (vec : Bool × Bool -> QOmega)
    (e : Bool × Bool) : QOmega :=
  ∑ h0 : Bool, ∑ h1 : Bool, ∑ m1 : Bool,
    vec (h0, h1) * W u y h0 e.1 false m1 * W (ω * u) y h1 e.2 m1 s
def Ep (vec : Bool × Bool -> QOmega) : Prop :=
  vec (false, false) = 0 /\ vec (true, true) = 0 /\ vec (true, false) = ω * vec (false, true)
lemma Ey (u : QOmega) (vec : Bool × Bool × Bool -> QOmega)
    (hV : Cz vec) : Ep (Dq u vec) := by
  rcases hV with ⟨h1, h2, h3⟩
  refine ⟨?_, ?_, ?_⟩
  . simp only [Dq, Fintype.sum_bool, W, h1, h2, h3, zero_mul, mul_zero, add_zero, zero_add] <;>
      (ring_nf <;> simp only [ω_sq, ω_cube, ω_pow_four, ω_pow_five, ω_pow_six, ω_pow_seven, ω_pow_eight, ω_pow_nine] <;> ring)
  . simp only [Dq, Fintype.sum_bool, W, h1, h2, h3, zero_mul, mul_zero, add_zero, zero_add] <;>
      (ring_nf <;> simp only [ω_sq, ω_cube, ω_pow_four, ω_pow_five, ω_pow_six, ω_pow_seven, ω_pow_eight, ω_pow_nine] <;> ring)
  . simp only [Dq, Fintype.sum_bool, W, h1, h2, h3, zero_mul, mul_zero, add_zero, zero_add] <;>
      (ring_nf <;> simp only [ω_sq, ω_cube, ω_pow_four, ω_pow_five, ω_pow_six, ω_pow_seven, ω_pow_eight, ω_pow_nine] <;> ring)
lemma E4 (u y : QOmega) (s : Bool) (vec : Bool × Bool -> QOmega)
    (hV : Ep vec) : Ep (En u y s vec) := by
  rcases hV with ⟨h0, h3, h12⟩
  refine ⟨?_, ?_, ?_⟩
  . cases s <;>
      simp only [En, Fintype.sum_bool, W, h0, h3, h12, zero_mul, mul_zero, add_zero, zero_add] <;>
      try (ring_nf; simp only [ω_sq, ω_cube, ω_pow_four, ω_pow_five, ω_pow_six]; ring)
  . cases s <;>
      simp only [En, Fintype.sum_bool, W, h0, h3, h12, zero_mul, mul_zero, add_zero, zero_add] <;>
      try (ring_nf; simp only [ω_sq, ω_cube, ω_pow_four, ω_pow_five, ω_pow_six]; ring)
  . cases s <;>
      simp only [En, Fintype.sum_bool, W, h0, h3, h12, zero_mul, mul_zero, add_zero, zero_add] <;>
      try (ring_nf; simp only [ω_sq, ω_cube, ω_pow_four, ω_pow_five, ω_pow_six]; ring)
def Au : ∀ {R : ℕ}, (Fin R -> QOmega) -> QOmega -> QOmega -> (Fin R -> Bool) -> (Fin R -> Bool) -> Bool -> Bool -> Bool -> Bool -> QOmega
  | 0, _, _, _, _, _, n1, n2, s1, s2 =>
      if n1 = s1 /\ n2 = s2 then 1 else 0
  | _ + 1, x, y1, y2, wL, eR, n1, n2, s1, s2 =>
      ∑ m1 : Bool, ∑ m2 : Bool, ∑ mh : Bool,
        W (x 0) y1 (wL 0) mh n1 m1 * W (x 0) y2 mh (eR 0) n2 m2 * Au (x ∘ Fin.succ) y1 y2 (wL ∘ Fin.succ) (eR ∘ Fin.succ) m1 m2 s1 s2
lemma Fd {R : ℕ} (x : Fin R -> QOmega) (y1 y2 : QOmega)
    (wL eR : Fin R -> Bool) (n1 n2 s1 s2 : Bool) :
    (∑ m1 : Bool, ∑ m2 : Bool, RV y1 y2 n1 n2 m1 m2 * Au x y1 y2 wL eR m1 m2 s1 s2) =
    (∑ m1 : Bool, ∑ m2 : Bool, Au x y2 y1 wL eR n1 n2 m1 m2 * RV y1 y2 m1 m2 s1 s2) := by
  induction R generalizing n1 n2 with
  | zero =>
    cases n1 <;> cases n2 <;> cases s1 <;> cases s2 <;> simp [Au]
  | succ R ih =>
    simp only [Au]
    have h1 : (∑ m1 : Bool, ∑ m2 : Bool, RV y1 y2 n1 n2 m1 m2 * ∑ k1 : Bool, ∑ k2 : Bool, ∑ mh : Bool,
          W (x 0) y1 (wL 0) mh m1 k1 * W (x 0) y2 mh (eR 0) m2 k2 * Au (x ∘ Fin.succ) y1 y2 (wL ∘ Fin.succ) (eR ∘ Fin.succ) k1 k2 s1 s2) =
        ∑ k1 : Bool, ∑ k2 : Bool,
          (∑ m1 : Bool, ∑ m2 : Bool, ∑ mh : Bool,
            RV y1 y2 n1 n2 m1 m2 * W (x 0) y1 (wL 0) mh m1 k1 * W (x 0) y2 mh (eR 0) m2 k2) * Au (x ∘ Fin.succ) y1 y2 (wL ∘ Fin.succ) (eR ∘ Fin.succ) k1 k2 s1 s2 := by
      simp only [Fintype.sum_bool]; ring
    rw [h1]
    simp_rw [Fn]
    have h2 : (∑ k1 : Bool, ∑ k2 : Bool,
        (∑ m1 : Bool, ∑ m2 : Bool, ∑ mh : Bool,
          W (x 0) y2 (wL 0) mh n1 m1 * W (x 0) y1 mh (eR 0) n2 m2 * RV y1 y2 m1 m2 k1 k2) * Au (x ∘ Fin.succ) y1 y2 (wL ∘ Fin.succ) (eR ∘ Fin.succ) k1 k2 s1 s2) =
        ∑ m1 : Bool, ∑ m2 : Bool, ∑ mh : Bool,
          W (x 0) y2 (wL 0) mh n1 m1 * W (x 0) y1 mh (eR 0) n2 m2 * (∑ k1 : Bool, ∑ k2 : Bool, RV y1 y2 m1 m2 k1 k2 * Au (x ∘ Fin.succ) y1 y2 (wL ∘ Fin.succ) (eR ∘ Fin.succ) k1 k2 s1 s2) := by
      simp only [Fintype.sum_bool]; ring
    rw [h2]
    simp_rw [ih]
    simp only [Fintype.sum_bool]; ring
lemma Fo {R : ℕ} (x : Fin R -> QOmega) (y1 y2 : QOmega)
    (wL eR : Fin R -> Bool) (n1 n2 s1 s2 : Bool) :
    (∑ m1 : Bool, ∑ m2 : Bool,
      Au x y2 y1 wL eR n1 n2 m1 m2 * RV y1 y2 (!s2) (!s1) (!m2) (!m1)) =
    (∑ m1 : Bool, ∑ m2 : Bool,
      RV y1 y2 (!m2) (!m1) (!n2) (!n1) * Au x y1 y2 wL eR m1 m2 s1 s2) := by
  induction R generalizing n1 n2 with
  | zero =>
    cases n1 <;> cases n2 <;> cases s1 <;> cases s2 <;> simp [Au]
  | succ R ih =>
    simp only [Au]
    have h1 : (∑ m1 : Bool, ∑ m2 : Bool,
        (∑ k1 : Bool, ∑ k2 : Bool, ∑ mh : Bool,
          W (x 0) y2 (wL 0) mh n1 k1 * W (x 0) y1 mh (eR 0) n2 k2 * Au (x ∘ Fin.succ) y2 y1 (wL ∘ Fin.succ) (eR ∘ Fin.succ) k1 k2 m1 m2) * RV y1 y2 (!s2) (!s1) (!m2) (!m1)) =
        ∑ k1 : Bool, ∑ k2 : Bool, ∑ mh : Bool,
          W (x 0) y2 (wL 0) mh n1 k1 * W (x 0) y1 mh (eR 0) n2 k2 * (∑ m1 : Bool, ∑ m2 : Bool,
              Au (x ∘ Fin.succ) y2 y1 (wL ∘ Fin.succ) (eR ∘ Fin.succ) k1 k2 m1 m2 * RV y1 y2 (!s2) (!s1) (!m2) (!m1)) := by
      simp only [Fintype.sum_bool]; ring
    rw [h1]
    simp_rw [ih]
    have h2 : (∑ k1 : Bool, ∑ k2 : Bool, ∑ mh : Bool,
        W (x 0) y2 (wL 0) mh n1 k1 * W (x 0) y1 mh (eR 0) n2 k2 * ∑ m1 : Bool, ∑ m2 : Bool,
            RV y1 y2 (!m2) (!m1) (!k2) (!k1) * Au (x ∘ Fin.succ) y1 y2 (wL ∘ Fin.succ) (eR ∘ Fin.succ) m1 m2 s1 s2) =
        ∑ m1 : Bool, ∑ m2 : Bool,
          (∑ k1 : Bool, ∑ k2 : Bool, ∑ mh : Bool,
            W (x 0) y2 (wL 0) mh n1 k1 * W (x 0) y1 mh (eR 0) n2 k2 * RV y1 y2 (!m2) (!m1) (!k2) (!k1)) * Au (x ∘ Fin.succ) y1 y2 (wL ∘ Fin.succ) (eR ∘ Fin.succ) m1 m2 s1 s2 := by
      simp only [Fintype.sum_bool]; ring
    rw [h2]
    simp_rw [Fw]
    simp only [Fintype.sum_bool]; ring
def Bb : ∀ {C : ℕ}, QOmega -> QOmega -> (Fin C -> QOmega) -> (Fin C -> Bool) -> (Fin C -> Bool) -> Bool -> Bool -> Bool -> Bool -> QOmega
  | 0, _, _, _, _, _, i1, i2, o1, o2 =>
      if i1 = o1 /\ i2 = o2 then 1 else 0
  | _ + 1, x1, x2, y, vT, vB, i1, i2, o1, o2 =>
      ∑ m1 : Bool, ∑ m2 : Bool, ∑ mv : Bool,
        W x1 (y 0) i1 m1 mv (vB 0) * W x2 (y 0) i2 m2 (vT 0) mv * Bb x1 x2 (y ∘ Fin.succ) (vT ∘ Fin.succ) (vB ∘ Fin.succ) m1 m2 o1 o2
lemma Fp {C : ℕ} (x1 x2 : QOmega) (y : Fin C -> QOmega)
    (vT vB : Fin C -> Bool) (i1 i2 o1 o2 : Bool) :
    (∑ m1 : Bool, ∑ m2 : Bool, RH x1 x2 i1 i2 m1 m2 * Bb x1 x2 y vT vB m1 m2 o1 o2) =
    (∑ m1 : Bool, ∑ m2 : Bool, Bb x2 x1 y vT vB i1 i2 m1 m2 * RH x1 x2 m1 m2 o1 o2) := by
  induction C generalizing i1 i2 with
  | zero =>
    cases i1 <;> cases i2 <;> cases o1 <;> cases o2 <;> simp [Bb]
  | succ C ih =>
    simp only [Bb]
    have h1 : (∑ m1 : Bool, ∑ m2 : Bool, RH x1 x2 i1 i2 m1 m2 * ∑ k1 : Bool, ∑ k2 : Bool, ∑ mv : Bool,
          W x1 (y 0) m1 k1 mv (vB 0) * W x2 (y 0) m2 k2 (vT 0) mv * Bb x1 x2 (y ∘ Fin.succ) (vT ∘ Fin.succ) (vB ∘ Fin.succ) k1 k2 o1 o2) =
        ∑ k1 : Bool, ∑ k2 : Bool,
          (∑ m1 : Bool, ∑ m2 : Bool, ∑ mv : Bool,
            RH x1 x2 i1 i2 m1 m2 * W x1 (y 0) m1 k1 mv (vB 0) * W x2 (y 0) m2 k2 (vT 0) mv) * Bb x1 x2 (y ∘ Fin.succ) (vT ∘ Fin.succ) (vB ∘ Fin.succ) k1 k2 o1 o2 := by
      simp only [Fintype.sum_bool]; ring
    rw [h1]
    simp_rw [G3]
    have h2 : (∑ k1 : Bool, ∑ k2 : Bool,
        (∑ m1 : Bool, ∑ m2 : Bool, ∑ mv : Bool,
          W x2 (y 0) i1 m1 mv (vB 0) * W x1 (y 0) i2 m2 (vT 0) mv * RH x1 x2 m1 m2 k1 k2) * Bb x1 x2 (y ∘ Fin.succ) (vT ∘ Fin.succ) (vB ∘ Fin.succ) k1 k2 o1 o2) =
        ∑ m1 : Bool, ∑ m2 : Bool, ∑ mv : Bool,
          W x2 (y 0) i1 m1 mv (vB 0) * W x1 (y 0) i2 m2 (vT 0) mv * (∑ k1 : Bool, ∑ k2 : Bool, RH x1 x2 m1 m2 k1 k2 * Bb x1 x2 (y ∘ Fin.succ) (vT ∘ Fin.succ) (vB ∘ Fin.succ) k1 k2 o1 o2) := by
      simp only [Fintype.sum_bool]; ring
    rw [h2]
    simp_rw [ih]
    simp only [Fintype.sum_bool]; ring
lemma Dt {R1 R2 : ℕ} (xL : Fin R1 -> QOmega) (xR : Fin R2 -> QOmega)
    (y1 y2 : QOmega) (wL1 eR1 : Fin R1 -> Bool) (wL2 eR2 : Fin R2 -> Bool) :
    (ω * y1 - ω ^ 2 * y2) * (∑ s1 : Bool, ∑ s2 : Bool,
        Au xL y1 y2 wL1 eR1 false false s1 s2 * Au xR y2 y1 wL2 eR2 false false (!s2) (!s1)) =
    (ω * y1 - ω ^ 2 * y2) * (∑ m1 : Bool, ∑ m2 : Bool,
        Au xL y2 y1 wL1 eR1 false false m1 m2 * Au xR y1 y2 wL2 eR2 false false (!m2) (!m1)) := by
  have hL : (ω * y1 - ω ^ 2 * y2) * (∑ s1 : Bool, ∑ s2 : Bool,
        Au xL y1 y2 wL1 eR1 false false s1 s2 * Au xR y2 y1 wL2 eR2 false false (!s2) (!s1)) =
      ∑ s1 : Bool, ∑ s2 : Bool,
        (∑ m1 : Bool, ∑ m2 : Bool, RV y1 y2 false false m1 m2 * Au xL y1 y2 wL1 eR1 m1 m2 s1 s2) * Au xR y2 y1 wL2 eR2 false false (!s2) (!s1) := by
    simp only [Fintype.sum_bool, RV, zero_mul, add_zero, zero_add]; ring
  rw [hL]
  simp_rw [Fd]
  have hmid : (∑ s1 : Bool, ∑ s2 : Bool,
      (∑ m1 : Bool, ∑ m2 : Bool, Au xL y2 y1 wL1 eR1 false false m1 m2 * RV y1 y2 m1 m2 s1 s2) * Au xR y2 y1 wL2 eR2 false false (!s2) (!s1)) =
      ∑ m1 : Bool, ∑ m2 : Bool,
        Au xL y2 y1 wL1 eR1 false false m1 m2 * (∑ t1 : Bool, ∑ t2 : Bool,
          Au xR y2 y1 wL2 eR2 false false t1 t2 * RV y1 y2 (!(!m1)) (!(!m2)) (!t2) (!t1)) := by
    simp only [Fintype.sum_bool, Bool.not_false, Bool.not_true]; ring
  rw [hmid]
  simp_rw [Fo]
  simp only [Fintype.sum_bool, Bool.not_false, Bool.not_true, RV, zero_mul, add_zero, zero_add]
  ring
lemma Fh {C : ℕ} (x1 x2 : QOmega) (y : Fin C -> QOmega)
    (vT vB : Fin C -> Bool) :
    (ω * x1 - ω ^ 2 * x2) * Bb x1 x2 y vT vB false false true true =
    (ω * x1 - ω ^ 2 * x2) * Bb x2 x1 y vT vB false false true true := by
  have hL : (ω * x1 - ω ^ 2 * x2) * Bb x1 x2 y vT vB false false true true =
      ∑ m1 : Bool, ∑ m2 : Bool, RH x1 x2 false false m1 m2 * Bb x1 x2 y vT vB m1 m2 true true := by
    simp only [Fintype.sum_bool, RH, zero_mul, add_zero, zero_add]
  have hR : (ω * x1 - ω ^ 2 * x2) * Bb x2 x1 y vT vB false false true true =
      ∑ m1 : Bool, ∑ m2 : Bool, Bb x2 x1 y vT vB false false m1 m2 * RH x1 x2 m1 m2 true true := by
    simp only [Fintype.sum_bool, RH, mul_zero, add_zero, zero_add]; ring
  rw [hL, hR, Fp]
def Bg (n : ℕ) {β : Type*} : β × (Fin n -> β) ≃ (Fin (n + 1) -> β) where
  toFun p := Fin.cons p.1 p.2
  invFun f := (f 0, fun i => f i.succ)
  left_inv p := by ext <;> simp
  right_inv f := by funext i; refine Fin.cases (by simp) (fun j => by simp) i
lemma Dl {R : ℕ} (x : Fin R -> QOmega) (y1 y2 : QOmega)
    (wL eR : Fin R -> Bool) (n1 n2 s1 s2 : Bool) :
    Au x y1 y2 wL eR n1 n2 s1 s2 =
      ∑ mh : Fin R -> Bool, ∑ v1 : Fin (R + 1) -> Bool, ∑ v2 : Fin (R + 1) -> Bool,
        if v1 0 = n1 /\ v2 0 = n2 /\ v1 (Fin.last R) = s1 /\ v2 (Fin.last R) = s2 then
          ∏ i : Fin R, W (x i) y1 (wL i) (mh i) (v1 i.castSucc) (v1 i.succ) * W (x i) y2 (mh i) (eR i) (v2 i.castSucc) (v2 i.succ)
        else 0 := by
  induction R generalizing n1 n2 with
  | zero =>
    simp only [Au, Fin.prod_univ_zero]
    rw [Fintype.sum_unique (f := fun _ : Fin 0 -> Bool => _)]
    symm
    have h1 : (∑ v1 : Fin 1 -> Bool, ∑ v2 : Fin 1 -> Bool,
        if v1 0 = n1 /\ v2 0 = n2 /\ v1 (Fin.last 0) = s1 /\ v2 (Fin.last 0) = s2 then (1 : QOmega)
        else 0) =
        ∑ b1 : Bool, ∑ b2 : Bool,
          if b1 = n1 /\ b2 = n2 /\ b1 = s1 /\ b2 = s2 then (1 : QOmega) else 0 := by
      refine Fintype.sum_equiv (Equiv.funUnique (Fin 1) Bool) _ _ fun v1 => ?_
      refine Fintype.sum_equiv (Equiv.funUnique (Fin 1) Bool) _ _ fun v2 => ?_
      rfl
    rw [h1]
    cases n1 <;> cases n2 <;> cases s1 <;> cases s2 <;> simp only [Fintype.sum_bool] <;> simp
  | succ R ih =>
    simp only [Au]
    let eH : Bool × (Fin R -> Bool) ≃ (Fin (R + 1) -> Bool) := Bg R
    let eV : Bool × (Fin (R + 1) -> Bool) ≃ (Fin (R + 2) -> Bool) := Bg (R + 1)
    symm
    rw [Fintype.sum_equiv eH.symm _ (fun p => ∑ v1 : Fin (R + 2) -> Bool, ∑ v2 : Fin (R + 2) -> Bool, if v1 0 = n1 /\ v2 0 = n2 /\ v1 (Fin.last (R + 1)) = s1 /\ v2 (Fin.last (R + 1)) = s2 then
        ∏ i : Fin (R + 1), W (x i) y1 (wL i) (eH p i) (v1 i.castSucc) (v1 i.succ) * W (x i) y2 (eH p i) (eR i) (v2 i.castSucc) (v2 i.succ)
      else 0) (fun f => by simp)]
    rw [Fintype.sum_prod_type]
    conv_lhs =>
      arg 2; ext mh0; arg 2; ext mhR
      rw [Fintype.sum_equiv eV.symm _ (fun p1 => ∑ v2 : Fin (R + 2) -> Bool, if eV p1 0 = n1 /\ v2 0 = n2 /\ eV p1 (Fin.last (R + 1)) = s1 /\ v2 (Fin.last (R + 1)) = s2 then
          ∏ i : Fin (R + 1), W (x i) y1 (wL i) (eH (mh0, mhR) i) (eV p1 i.castSucc) (eV p1 i.succ) * W (x i) y2 (eH (mh0, mhR) i) (eR i) (v2 i.castSucc) (v2 i.succ)
        else 0) (fun f => by simp)]
      rw [Fintype.sum_prod_type]
    conv_lhs =>
      arg 2; ext mh0; arg 2; ext mhR; arg 2; ext v10; arg 2; ext v1R
      rw [Fintype.sum_equiv eV.symm _ (fun p2 =>
        if eV (v10, v1R) 0 = n1 /\ eV p2 0 = n2 /\ eV (v10, v1R) (Fin.last (R + 1)) = s1 ∧
            eV p2 (Fin.last (R + 1)) = s2 then
          ∏ i : Fin (R + 1),
            W (x i) y1 (wL i) (eH (mh0, mhR) i) (eV (v10, v1R) i.castSucc) (eV (v10, v1R) i.succ) * W (x i) y2 (eH (mh0, mhR) i) (eR i) (eV p2 i.castSucc) (eV p2 i.succ)
        else 0) (fun f => by simp)]
      rw [Fintype.sum_prod_type]
    have heH0 : ∀ a b, eH (a, b) 0 = a := fun a b => by simp [eH, Bg]
    have heHs : ∀ a b (i : Fin R), eH (a, b) i.succ = b i := fun a b i => by simp [eH, Bg]
    have heV0 : ∀ a b, eV (a, b) 0 = a := fun a b => by simp [eV, Bg]
    have heVs : ∀ a b (i : Fin (R + 1)), eV (a, b) i.succ = b i := fun a b i => by
      simp [eV, Bg]
    have heVl : ∀ a b, eV (a, b) (Fin.last (R + 1)) = b (Fin.last R) := fun a b => by
      have : Fin.last (R + 1) = (Fin.last R).succ := rfl
      rw [this, heVs]
    simp_rw [heV0, heVl, Fin.prod_univ_succ, heH0, heHs, Fin.castSucc_zero, Fin.succ_zero_eq_one, heV0, show (1 : Fin (R + 2)) = (0 : Fin (R + 1)).succ from rfl, heVs]
    have hkill1 : ∀ (mh0 : Bool) (mhR : Fin R -> Bool),
        (∑ v10 : Bool, ∑ v1R : Fin (R + 1) -> Bool, ∑ v20 : Bool, ∑ v2R : Fin (R + 1) -> Bool,
          if v10 = n1 /\ v20 = n2 /\ v1R (Fin.last R) = s1 /\ v2R (Fin.last R) = s2 then
            W (x 0) y1 (wL 0) mh0 v10 (v1R 0) * W (x 0) y2 mh0 (eR 0) v20 (v2R 0) * ∏ i : Fin R,
              W (x i.succ) y1 (wL i.succ) (mhR i) (eV (v10, v1R) i.succ.castSucc) (v1R i.succ) * W (x i.succ) y2 (mhR i) (eR i.succ) (eV (v20, v2R) i.succ.castSucc) (v2R i.succ)
          else 0) =
        ∑ v1R : Fin (R + 1) -> Bool, ∑ v2R : Fin (R + 1) -> Bool,
          if v1R (Fin.last R) = s1 /\ v2R (Fin.last R) = s2 then
            W (x 0) y1 (wL 0) mh0 n1 (v1R 0) * W (x 0) y2 mh0 (eR 0) n2 (v2R 0) * ∏ i : Fin R,
              W (x i.succ) y1 (wL i.succ) (mhR i) (v1R i.castSucc) (v1R i.succ) * W (x i.succ) y2 (mhR i) (eR i.succ) (v2R i.castSucc) (v2R i.succ)
          else 0 := by
      intro mh0 mhR
      have hcs : ∀ a b (i : Fin R), eV (a, b) i.succ.castSucc = b i.castSucc := fun a b i => by
        have : i.succ.castSucc = i.castSucc.succ := rfl
        rw [this, heVs]
      simp_rw [hcs]
      rw [Finset.sum_eq_single n1]
      . refine Finset.sum_congr rfl fun v1R _ => ?_
        rw [Finset.sum_eq_single n2]
        . refine Finset.sum_congr rfl fun v2R _ => by simp
        . intro b _ hb; refine Finset.sum_eq_zero fun _ _ => by simp [hb]
        . intro h; exact absurd (Finset.mem_univ _) h
      . intro b _ hb
        refine Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ =>
          Finset.sum_eq_zero fun _ _ => by simp [hb]
      . intro h; exact absurd (Finset.mem_univ _) h
    simp_rw [hkill1]
    simp_rw [ih]
    have hsplit : ∀ mh0 : Bool,
        (∑ mhR : Fin R -> Bool, ∑ v1R : Fin (R + 1) -> Bool, ∑ v2R : Fin (R + 1) -> Bool,
          if v1R (Fin.last R) = s1 /\ v2R (Fin.last R) = s2 then
            W (x 0) y1 (wL 0) mh0 n1 (v1R 0) * W (x 0) y2 mh0 (eR 0) n2 (v2R 0) * ∏ i : Fin R,
              W (x i.succ) y1 (wL i.succ) (mhR i) (v1R i.castSucc) (v1R i.succ) * W (x i.succ) y2 (mhR i) (eR i.succ) (v2R i.castSucc) (v2R i.succ)
          else 0) =
        ∑ m1 : Bool, ∑ m2 : Bool,
          W (x 0) y1 (wL 0) mh0 n1 m1 * W (x 0) y2 mh0 (eR 0) n2 m2 * (∑ mhR : Fin R -> Bool, ∑ v1R : Fin (R + 1) -> Bool, ∑ v2R : Fin (R + 1) -> Bool,
            if v1R 0 = m1 /\ v2R 0 = m2 /\ v1R (Fin.last R) = s1 /\ v2R (Fin.last R) = s2 then
              ∏ i : Fin R,
                W (x i.succ) y1 (wL i.succ) (mhR i) (v1R i.castSucc) (v1R i.succ) * W (x i.succ) y2 (mhR i) (eR i.succ) (v2R i.castSucc) (v2R i.succ)
            else 0) := by
      intro mh0
      symm
      simp_rw [Finset.mul_sum, mul_ite, mul_zero]
      simp only [Fintype.sum_bool, <- Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun mhR _ => Finset.sum_congr rfl fun v1R _ =>
        Finset.sum_congr rfl fun v2R _ => ?_
      cases v1R 0 <;> cases v2R 0 <;> simp
    simp_rw [hsplit]
    simp only [Fintype.sum_bool, Function.comp_apply]; ring
lemma F1 {C : ℕ} (x1 x2 : QOmega) (y : Fin C -> QOmega)
    (vT vB : Fin C -> Bool) (i1 i2 o1 o2 : Bool) :
    Bb x1 x2 y vT vB i1 i2 o1 o2 =
      ∑ mv : Fin C -> Bool, ∑ h1 : Fin (C + 1) -> Bool, ∑ h2 : Fin (C + 1) -> Bool,
        if h1 0 = i1 /\ h2 0 = i2 /\ h1 (Fin.last C) = o1 /\ h2 (Fin.last C) = o2 then
          ∏ j : Fin C, W x1 (y j) (h1 j.castSucc) (h1 j.succ) (mv j) (vB j) * W x2 (y j) (h2 j.castSucc) (h2 j.succ) (vT j) (mv j)
        else 0 := by
  induction C generalizing i1 i2 with
  | zero =>
    simp only [Bb, Fin.prod_univ_zero]
    rw [Fintype.sum_unique (f := fun _ : Fin 0 -> Bool => _)]
    symm
    have h1 : (∑ h1 : Fin 1 -> Bool, ∑ h2 : Fin 1 -> Bool,
        if h1 0 = i1 /\ h2 0 = i2 /\ h1 (Fin.last 0) = o1 /\ h2 (Fin.last 0) = o2 then (1 : QOmega)
        else 0) =
        ∑ b1 : Bool, ∑ b2 : Bool,
          if b1 = i1 /\ b2 = i2 /\ b1 = o1 /\ b2 = o2 then (1 : QOmega) else 0 := by
      refine Fintype.sum_equiv (Equiv.funUnique (Fin 1) Bool) _ _ fun h1 => ?_
      refine Fintype.sum_equiv (Equiv.funUnique (Fin 1) Bool) _ _ fun h2 => ?_
      rfl
    rw [h1]
    cases i1 <;> cases i2 <;> cases o1 <;> cases o2 <;> simp only [Fintype.sum_bool] <;> simp
  | succ C ih =>
    simp only [Bb]
    let eV : Bool × (Fin C -> Bool) ≃ (Fin (C + 1) -> Bool) := Bg C
    let eH : Bool × (Fin (C + 1) -> Bool) ≃ (Fin (C + 2) -> Bool) := Bg (C + 1)
    symm
    rw [Fintype.sum_equiv eV.symm _ (fun p => ∑ h1 : Fin (C + 2) -> Bool, ∑ h2 : Fin (C + 2) -> Bool, if h1 0 = i1 /\ h2 0 = i2 /\ h1 (Fin.last (C + 1)) = o1 /\ h2 (Fin.last (C + 1)) = o2 then
        ∏ j : Fin (C + 1), W x1 (y j) (h1 j.castSucc) (h1 j.succ) (eV p j) (vB j) * W x2 (y j) (h2 j.castSucc) (h2 j.succ) (vT j) (eV p j)
      else 0) (fun f => by simp)]
    rw [Fintype.sum_prod_type]
    conv_lhs =>
      arg 2; ext mv0; arg 2; ext mvR
      rw [Fintype.sum_equiv eH.symm _ (fun p1 => ∑ h2 : Fin (C + 2) -> Bool, if eH p1 0 = i1 /\ h2 0 = i2 /\ eH p1 (Fin.last (C + 1)) = o1 /\ h2 (Fin.last (C + 1)) = o2 then
          ∏ j : Fin (C + 1), W x1 (y j) (eH p1 j.castSucc) (eH p1 j.succ) (eV (mv0, mvR) j) (vB j) * W x2 (y j) (h2 j.castSucc) (h2 j.succ) (vT j) (eV (mv0, mvR) j)
        else 0) (fun f => by simp)]
      rw [Fintype.sum_prod_type]
    conv_lhs =>
      arg 2; ext mv0; arg 2; ext mvR; arg 2; ext h10; arg 2; ext h1R
      rw [Fintype.sum_equiv eH.symm _ (fun p2 =>
        if eH (h10, h1R) 0 = i1 /\ eH p2 0 = i2 /\ eH (h10, h1R) (Fin.last (C + 1)) = o1 ∧
            eH p2 (Fin.last (C + 1)) = o2 then
          ∏ j : Fin (C + 1),
            W x1 (y j) (eH (h10, h1R) j.castSucc) (eH (h10, h1R) j.succ) (eV (mv0, mvR) j) (vB j) * W x2 (y j) (eH p2 j.castSucc) (eH p2 j.succ) (vT j) (eV (mv0, mvR) j)
        else 0) (fun f => by simp)]
      rw [Fintype.sum_prod_type]
    have heV0 : ∀ a b, eV (a, b) 0 = a := fun a b => by simp [eV, Bg]
    have heVs : ∀ a b (j : Fin C), eV (a, b) j.succ = b j := fun a b j => by
      simp [eV, Bg]
    have heH0 : ∀ a b, eH (a, b) 0 = a := fun a b => by simp [eH, Bg]
    have heHs : ∀ a b (j : Fin (C + 1)), eH (a, b) j.succ = b j := fun a b j => by
      simp [eH, Bg]
    have heHl : ∀ a b, eH (a, b) (Fin.last (C + 1)) = b (Fin.last C) := fun a b => by
      have : Fin.last (C + 1) = (Fin.last C).succ := rfl
      rw [this, heHs]
    simp_rw [heH0, heHl, Fin.prod_univ_succ, heV0, heVs, Fin.castSucc_zero, Fin.succ_zero_eq_one, heH0, show (1 : Fin (C + 2)) = (0 : Fin (C + 1)).succ from rfl, heHs]
    have hkill1 : ∀ (mv0 : Bool) (mvR : Fin C -> Bool),
        (∑ h10 : Bool, ∑ h1R : Fin (C + 1) -> Bool, ∑ h20 : Bool, ∑ h2R : Fin (C + 1) -> Bool,
          if h10 = i1 /\ h20 = i2 /\ h1R (Fin.last C) = o1 /\ h2R (Fin.last C) = o2 then
            W x1 (y 0) h10 (h1R 0) mv0 (vB 0) * W x2 (y 0) h20 (h2R 0) (vT 0) mv0 * ∏ j : Fin C,
              W x1 (y j.succ) (eH (h10, h1R) j.succ.castSucc) (h1R j.succ) (mvR j) (vB j.succ) * W x2 (y j.succ) (eH (h20, h2R) j.succ.castSucc) (h2R j.succ) (vT j.succ) (mvR j)
          else 0) =
        ∑ h1R : Fin (C + 1) -> Bool, ∑ h2R : Fin (C + 1) -> Bool,
          if h1R (Fin.last C) = o1 /\ h2R (Fin.last C) = o2 then
            W x1 (y 0) i1 (h1R 0) mv0 (vB 0) * W x2 (y 0) i2 (h2R 0) (vT 0) mv0 * ∏ j : Fin C,
              W x1 (y j.succ) (h1R j.castSucc) (h1R j.succ) (mvR j) (vB j.succ) * W x2 (y j.succ) (h2R j.castSucc) (h2R j.succ) (vT j.succ) (mvR j)
          else 0 := by
      intro mv0 mvR
      have hcs : ∀ a b (j : Fin C), eH (a, b) j.succ.castSucc = b j.castSucc := fun a b j => by
        have : j.succ.castSucc = j.castSucc.succ := rfl
        rw [this, heHs]
      simp_rw [hcs]
      rw [Finset.sum_eq_single i1]
      . refine Finset.sum_congr rfl fun h1R _ => ?_
        rw [Finset.sum_eq_single i2]
        . refine Finset.sum_congr rfl fun h2R _ => by simp
        . intro b _ hb; refine Finset.sum_eq_zero fun _ _ => by simp [hb]
        . intro h; exact absurd (Finset.mem_univ _) h
      . intro b _ hb
        refine Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ =>
          Finset.sum_eq_zero fun _ _ => by simp [hb]
      . intro h; exact absurd (Finset.mem_univ _) h
    simp_rw [hkill1]
    simp_rw [ih]
    have hsplit : ∀ mv0 : Bool,
        (∑ mvR : Fin C -> Bool, ∑ h1R : Fin (C + 1) -> Bool, ∑ h2R : Fin (C + 1) -> Bool,
          if h1R (Fin.last C) = o1 /\ h2R (Fin.last C) = o2 then
            W x1 (y 0) i1 (h1R 0) mv0 (vB 0) * W x2 (y 0) i2 (h2R 0) (vT 0) mv0 * ∏ j : Fin C,
              W x1 (y j.succ) (h1R j.castSucc) (h1R j.succ) (mvR j) (vB j.succ) * W x2 (y j.succ) (h2R j.castSucc) (h2R j.succ) (vT j.succ) (mvR j)
          else 0) =
        ∑ m1 : Bool, ∑ m2 : Bool,
          W x1 (y 0) i1 m1 mv0 (vB 0) * W x2 (y 0) i2 m2 (vT 0) mv0 * (∑ mvR : Fin C -> Bool, ∑ h1R : Fin (C + 1) -> Bool, ∑ h2R : Fin (C + 1) -> Bool,
            if h1R 0 = m1 /\ h2R 0 = m2 /\ h1R (Fin.last C) = o1 /\ h2R (Fin.last C) = o2 then
              ∏ j : Fin C,
                W x1 (y j.succ) (h1R j.castSucc) (h1R j.succ) (mvR j) (vB j.succ) * W x2 (y j.succ) (h2R j.castSucc) (h2R j.succ) (vT j.succ) (mvR j)
            else 0) := by
      intro mv0
      symm
      simp_rw [Finset.mul_sum, mul_ite, mul_zero]
      simp only [Fintype.sum_bool, <- Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun mvR _ => Finset.sum_congr rfl fun h1R _ =>
        Finset.sum_congr rfl fun h2R _ => ?_
      cases h1R 0 <;> cases h2R 0 <;> simp
    simp_rw [hsplit]
    simp only [Fintype.sum_bool, Function.comp_apply]; ring
def A0 (b : Bool) : ℤ := if b then 1 else 0
lemma Ci (b : Bool) : A0 (!b) = 1 - A0 b := by
  cases b <;> rfl
lemma Cm : Function.Injective A0 := by
  intro a b h; cases a <;> cases b <;> simp [A0] at h ⊢
lemma Be (w e n s : Bool) :
    Bq w e n s ↔ A0 e - A0 w = A0 s - A0 n := by
  cases w <;> cases e <;> cases n <;> cases s <;> decide
lemma C0 (a b : Bool) :
    A0 a - A0 b = -1 \/ A0 a - A0 b = 0 \/ A0 a - A0 b = 1 := by
  cases a <;> cases b <;> simp [A0]
lemma A9 {n : ℕ} (b : Fin (n + 1) -> Bool) (r : Fin (n + 1)) :
    (∑ k ∈ Finset.univ.filter (fun k : Fin n => k.1 < r.1),
      (A0 (b k.succ) - A0 (b k.castSucc))) =
    A0 (b r) - A0 (b 0) := by
  rcases r with ⟨r, hr⟩
  induction r with
  | zero =>
    have hempty : Finset.univ.filter (fun k : Fin n => k.1 < 0) = ∅ := by
      ext k; simp
    rw [hempty, Finset.sum_empty]
    change (0 : ℤ) = A0 (b 0) - A0 (b 0)
    ring
  | succ r ih =>
    let lastK : Fin n := ⟨r, by omega⟩
    have hsplit : Finset.univ.filter (fun k : Fin n => k.1 < r + 1) =
        insert lastK (Finset.univ.filter (fun k : Fin n => k.1 < r)) := by
      ext k
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, lastK]
      constructor
      . intro hk
        by_cases heq : k.1 = r
        . left; exact Fin.ext heq
        . right; omega
      . rintro (rfl | hk)
        . dsimp [lastK]; omega
        . omega
    have hnotmem : lastK ∉ Finset.univ.filter (fun k : Fin n => k.1 < r) := by
      simp [lastK]
    rw [hsplit, Finset.sum_insert hnotmem, ih (by omega)]
    have h1 : lastK.succ = ⟨r + 1, hr⟩ := by ext; rfl
    have h2 : lastK.castSucc = ⟨r, by omega⟩ := by ext; rfl
    rw [h1, h2]
    ring
lemma Ah {n : ℕ} (k : Fin n) :
    Finset.univ.filter (· <= k) = Finset.univ.filter (fun j : Fin n => j.1 < k.succ.1) := by
  ext j
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.le_iff_val_le_val, Fin.val_succ]
  omega
lemma B1 {n : ℕ} :
    Finset.univ.filter (fun j : Fin n => j.1 < (Fin.last n).1) = Finset.univ := by
  ext j; simp [j.2]
lemma Bl {n : ℕ} (f : Fin n -> ℤ) (r : Fin (n + 1)) :
    (∑ k ∈ Finset.univ.filter (fun k : Fin n => k.1 < r.1), f k.rev) + (∑ k ∈ Finset.univ.filter (fun k : Fin n => k.1 < r.rev.1), f k) =
    ∑ k : Fin n, f k := by
  have h1 : (∑ k ∈ Finset.univ.filter (fun k : Fin n => k.1 < r.1), f k.rev) =
      ∑ k ∈ Finset.univ.filter (fun k : Fin n => ¬ (k.1 < r.rev.1)), f k := by
    refine Finset.sum_bij (fun k _ => k.rev) ?_ ?_ ?_ ?_
    . intro k hk
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.val_rev] at hk ⊢
      omega
    . intro a _ b _ h; exact Fin.rev_injective h
    . intro k hk
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.val_rev] at hk
      refine ⟨k.rev, ?_, Fin.rev_rev k⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.val_rev]
      omega
    . intro k _; rfl
  rw [h1, add_comm]
  exact Finset.sum_filter_add_sum_filter_not Finset.univ (fun k : Fin n => k.1 < r.rev.1) f
lemma Ai {n : ℕ} (f : Fin n -> ℤ) (j : Fin n) :
    (∑ k ∈ Finset.univ.filter (fun k : Fin n => k.1 < j.succ.1), f k) - (∑ k ∈ Finset.univ.filter (fun k : Fin n => k.1 < j.castSucc.1), f k) = f j := by
  have hsplit : Finset.univ.filter (fun k : Fin n => k.1 < j.succ.1) =
      insert j (Finset.univ.filter (fun k : Fin n => k.1 < j.castSucc.1)) := by
    ext k
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.val_succ, Fin.val_castSucc]
    constructor
    . intro hk
      by_cases heq : k.1 = j.1
      . left; exact Fin.ext heq
      . right; omega
    . rintro (rfl | hk) <;> omega
  have hnot : j ∉ Finset.univ.filter (fun k : Fin n => k.1 < j.castSucc.1) := by simp
  rw [hsplit, Finset.sum_insert hnot]
  ring
def Ab {m : ℕ} (y : Fin m -> QOmega) (j : Fin (2 * m)) : QOmega :=
  if h : j.1 < m then y ⟨j.1, h⟩ else y ⟨2 * m - 1 - j.1, by omega⟩
lemma Dr {m : ℕ} (y : Fin m -> QOmega) (j : Fin (2 * m)) :
    Ab y j.rev = Ab y j := by
  unfold Ab
  simp only [Fin.val_rev]
  by_cases hj : j.1 < m
  . have h1 : ¬ (2 * m - (j.1 + 1) < m) := by omega
    rw [dif_pos hj, dif_neg h1]
    congr 1; ext; dsimp; omega
  . have h1 : 2 * m - (j.1 + 1) < m := by omega
    rw [dif_neg hj, dif_pos h1]
    congr 1; ext; dsimp; omega
def Bf {m : ℕ}
    (h : Fin m -> Fin (2 * m + 1) -> Bool)
    (v : Fin (m + 1) -> Fin (2 * m) -> Bool) : Prop :=
  (∀ i : Fin m, h i 0 = false /\ h i (Fin.last (2 * m)) = true) ∧
  (∀ j : Fin (2 * m), v 0 j = false) ∧
  (∀ j : Fin (2 * m), v (Fin.last m) j.rev = !(v (Fin.last m) j))
instance {m : ℕ} (h : Fin m -> Fin (2 * m + 1) -> Bool)
    (v : Fin (m + 1) -> Fin (2 * m) -> Bool) : Decidable (Bf h v) :=
  inferInstanceAs (Decidable (_ /\ _ /\ _))
def D2 {m : ℕ}
    (h : Fin m -> Fin (2 * m + 1) -> Bool)
    (v : Fin (m + 1) -> Fin (2 * m) -> Bool) : Prop :=
  ∀ (i : Fin m) (j : Fin (2 * m)),
    Bq (h i j.castSucc) (h i j.succ) (v i.castSucc j) (v i.succ j)
instance {m : ℕ} (h : Fin m -> Fin (2 * m + 1) -> Bool)
    (v : Fin (m + 1) -> Fin (2 * m) -> Bool) : Decidable (D2 h v) :=
  inferInstanceAs (Decidable (∀ i j, Bq _ _ _ _))
def Aj {m : ℕ} (x y : Fin m -> QOmega)
    (h : Fin m -> Fin (2 * m + 1) -> Bool) (v : Fin (m + 1) -> Fin (2 * m) -> Bool) : QOmega :=
  if Bf h v then
    ∏ i : Fin m, ∏ j : Fin (2 * m),
      W (x i) (Ab y j) (h i j.castSucc) (h i j.succ) (v i.castSucc j) (v i.succ j)
  else 0
def Ba (m : ℕ) (x y : Fin m -> QOmega) : QOmega :=
  ∑ h : Fin m -> Fin (2 * m + 1) -> Bool, ∑ v : Fin (m + 1) -> Fin (2 * m) -> Bool, Aj x y h v
def Fi (m : ℕ) :
    { M : Matrix (Fin (2 * m)) (Fin (2 * m)) ℤ // IsHalfTurnASM M } ≃
    { p : (Fin m -> Fin (2 * m + 1) -> Bool) × (Fin (m + 1) -> Fin (2 * m) -> Bool) //
      Bf p.1 p.2 /\ D2 p.1 p.2 } where
  toFun M :=
    let h : Fin m -> Fin (2 * m + 1) -> Bool := fun i j =>
      decide ((∑ k ∈ Finset.univ.filter (fun k : Fin (2 * m) => k.1 < j.1),
        M.1 ⟨i.1, by omega⟩ k) = 1)
    let v : Fin (m + 1) -> Fin (2 * m) -> Bool := fun i j =>
      decide ((∑ k ∈ Finset.univ.filter (fun k : Fin (2 * m) => k.1 < i.1),
        M.1 k j) = 1)
    have hpref_row : ∀ (i : Fin (2 * m)) (j : Fin (2 * m + 1)),
        let s := ∑ k ∈ Finset.univ.filter (fun k : Fin (2 * m) => k.1 < j.1), M.1 i k
        s = 0 \/ s = 1 := by
      intro i j
      rcases j with ⟨j, hj⟩
      cases j with
      | zero =>
        left
        have : Finset.univ.filter (fun k : Fin (2 * m) => k.1 < 0) = ∅ := by ext k; simp
        simp
      | succ j' =>
        have hlt : j' < 2 * m := by omega
        have heq := Ah (⟨j', hlt⟩ : Fin (2 * m))
        change (∑ k ∈ Finset.univ.filter (fun k : Fin (2 * m) => k.1 < (⟨j', hlt⟩ : Fin (2 * m)).succ.1),
          M.1 i k) = 0 ∨
          (∑ k ∈ Finset.univ.filter (fun k : Fin (2 * m) => k.1 < (⟨j', hlt⟩ : Fin (2 * m)).succ.1),
          M.1 i k) = 1
        rw [<- heq]
        exact M.2.2.2.2.1 i ⟨j', hlt⟩
    have hpref_col : ∀ (i : Fin (2 * m + 1)) (j : Fin (2 * m)),
        let s := ∑ k ∈ Finset.univ.filter (fun k : Fin (2 * m) => k.1 < i.1), M.1 k j
        s = 0 \/ s = 1 := by
      intro i j
      rcases i with ⟨i, hi⟩
      cases i with
      | zero =>
        left
        simp
      | succ i' =>
        have hlt : i' < 2 * m := by omega
        have heq := Ah (⟨i', hlt⟩ : Fin (2 * m))
        change (∑ k ∈ Finset.univ.filter (fun k : Fin (2 * m) => k.1 < (⟨i', hlt⟩ : Fin (2 * m)).succ.1),
          M.1 k j) = 0 ∨
          (∑ k ∈ Finset.univ.filter (fun k : Fin (2 * m) => k.1 < (⟨i', hlt⟩ : Fin (2 * m)).succ.1),
          M.1 k j) = 1
        rw [<- heq]
        exact M.2.2.2.2.2.1 j ⟨i', hlt⟩
    have hh_int : ∀ (i : Fin m) (j : Fin (2 * m + 1)),
        A0 (h i j) =
          ∑ k ∈ Finset.univ.filter (fun k : Fin (2 * m) => k.1 < j.1), M.1 ⟨i.1, by omega⟩ k := by
      intro i j
      rcases hpref_row ⟨i.1, by omega⟩ j with h0 | h1
      . simp [h, A0, h0]
      . simp [h, A0, h1]
    have hv_int : ∀ (i : Fin (m + 1)) (j : Fin (2 * m)),
        A0 (v i j) =
          ∑ k ∈ Finset.univ.filter (fun k : Fin (2 * m) => k.1 < i.1), M.1 k j := by
      intro i j
      rcases hpref_col ⟨i.1, by omega⟩ j with h0 | h1
      . simp [v, A0, h0]
      . simp [v, A0, h1]
    ⟨(h, v), by
      refine ⟨⟨?_, ?_, ?_⟩, ?_⟩
      . intro i
        constructor
        . have he : Finset.univ.filter (fun k : Fin (2 * m) => k.1 < 0) = ∅ := by ext k; simp
          simp [h, he]
        . have hf : Finset.univ.filter (fun k : Fin (2 * m) => k.1 < (Fin.last (2 * m)).1) =
              Finset.univ := B1
          simp [h, hf, M.2.2.1]
      . intro j
        have he : Finset.univ.filter (fun k : Fin (2 * m) => k.1 < 0) = ∅ := by ext k; simp
        simp [v, he]
      . intro j
        apply Cm
        rw [Ci, hv_int, hv_int]
        have hrev_eq : (∑ k ∈ Finset.univ.filter (fun k : Fin (2 * m) => k.1 < (Fin.last m).1),
            M.1 k j.rev) =
            ∑ k ∈ Finset.univ.filter (fun k : Fin (2 * m) => k.1 < (Fin.last m).1),
              M.1 k.rev j := by
          refine Finset.sum_congr rfl fun k _ => ?_
          simpa [Fin.rev_rev] using M.2.2.2.2.2.2 k.rev j
        rw [hrev_eq]
        have hmid : (⟨m, by omega⟩ : Fin (2 * m + 1)).rev = ⟨m, by omega⟩ := by
          ext; simp [Fin.val_rev]; omega
        have hadd := Bl (fun k : Fin (2 * m) => M.1 k j) ⟨m, by omega⟩
        rw [hmid, M.2.2.2.1 j] at hadd
        change (∑ k ∈ Finset.univ.filter (fun k : Fin (2 * m) => k.1 < m), M.1 k.rev j) =
          1 - ∑ k ∈ Finset.univ.filter (fun k : Fin (2 * m) => k.1 < m), M.1 k j
        linarith
      . intro i j
        rw [Be, hh_int, hh_int, hv_int, hv_int]
        have hrow := Ai (fun k : Fin (2 * m) => M.1 ⟨i.1, by omega⟩ k) j
        have hcol := Ai (fun k : Fin (2 * m) => M.1 k j) ⟨i.1, by omega⟩
        change (∑ k ∈ Finset.univ.filter (fun k : Fin (2 * m) => k.1 < j.succ.1),
            M.1 ⟨i.1, by omega⟩ k) - (∑ k ∈ Finset.univ.filter (fun k : Fin (2 * m) => k.1 < j.castSucc.1),
            M.1 ⟨i.1, by omega⟩ k) =
          (∑ k ∈ Finset.univ.filter (fun k : Fin (2 * m) => k.1 < (⟨i.1, by omega⟩ : Fin (2 * m)).succ.1),
            M.1 k j) - (∑ k ∈ Finset.univ.filter (fun k : Fin (2 * m) => k.1 < (⟨i.1, by omega⟩ : Fin (2 * m)).castSucc.1),
            M.1 k j)
        rw [hrow, hcol]⟩
  invFun p :=
    let h := p.1.1
    let v := p.1.2
    have hh0 : ∀ i : Fin m, h i 0 = false := fun i => (p.2.1.1 i).1
    have hhl : ∀ i : Fin m, h i (Fin.last (2 * m)) = true := fun i => (p.2.1.1 i).2
    have hv0 : ∀ j : Fin (2 * m), v 0 j = false := p.2.1.2.1
    have hvr : ∀ j : Fin (2 * m), v (Fin.last m) j.rev = !(v (Fin.last m) j) := p.2.1.2.2
    let M : Matrix (Fin (2 * m)) (Fin (2 * m)) ℤ := Matrix.of fun i j =>
      if hi : i.1 < m then
        A0 (h ⟨i.1, hi⟩ j.succ) - A0 (h ⟨i.1, hi⟩ j.castSucc)
      else
        A0 (h ⟨2 * m - 1 - i.1, by omega⟩ j.rev.succ) - A0 (h ⟨2 * m - 1 - i.1, by omega⟩ j.rev.castSucc)
    have hM_ht : ∀ i j : Fin (2 * m), M i.rev j.rev = M i j := by
      intro i j
      simp only [M, Matrix.of_apply, Fin.val_rev, Fin.rev_rev]
      by_cases hi : i.1 < m
      . have hnot : ¬ (2 * m - (i.1 + 1) < m) := by omega
        rw [dif_pos hi, dif_neg hnot]
        have hidx : (⟨2 * m - 1 - (2 * m - (i.1 + 1)), by omega⟩ : Fin m) = ⟨i.1, hi⟩ := by
          ext; dsimp; omega
        rw [hidx]
      . have hpos : 2 * m - (i.1 + 1) < m := by omega
        rw [dif_neg hi, dif_pos hpos]
        have hidx : (⟨2 * m - (i.1 + 1), hpos⟩ : Fin m) = ⟨2 * m - 1 - i.1, by omega⟩ := by
          ext; dsimp; omega
        rw [hidx]
    have hM_col_top : ∀ (i : Fin m) (j : Fin (2 * m)),
        M ⟨i.1, by omega⟩ j = A0 (v i.succ j) - A0 (v i.castSucc j) := by
      intro i j
      have hi : i.1 < m := i.2
      simp only [M, Matrix.of_apply, hi, ↓reduceDIte]
      exact (Be _ _ _ _).mp (p.2.2 i j)
    have hcol_pref : ∀ (j : Fin (2 * m)) (r : Fin (2 * m + 1)),
        (∑ i ∈ Finset.univ.filter (fun i : Fin (2 * m) => i.1 < r.1), M i j) =
          if hr : r.1 <= m then A0 (v ⟨r.1, by omega⟩ j)
          else 1 - A0 (v ⟨2 * m - r.1, by omega⟩ j.rev) := by
      intro j r
      by_cases hr : r.1 <= m
      . rw [dif_pos hr]
        have hsub : (∑ i ∈ Finset.univ.filter (fun i : Fin (2 * m) => i.1 < r.1), M i j) =
            ∑ i ∈ Finset.univ.filter (fun i : Fin m => i.1 < r.1),
              (A0 (v i.succ j) - A0 (v i.castSucc j)) := by
          refine Finset.sum_bij (fun i hi => ⟨i.1, by
            have := (Finset.mem_filter.mp hi).2; omega⟩) ?_ ?_ ?_ ?_
          . intro i hi; simp [(Finset.mem_filter.mp hi).2]
          . intro a _ b _ hab; exact Fin.ext (by simpa using congrArg Fin.val hab)
          . intro i hi
            refine ⟨⟨i.1, by omega⟩, ?_, by ext; rfl⟩
            simp [(Finset.mem_filter.mp hi).2]
          . intro i hi
            have := hM_col_top ⟨i.1, by have := (Finset.mem_filter.mp hi).2; omega⟩ j
            exact this
        rw [hsub]
        have htel := A9 (fun k : Fin (m + 1) => v k j) ⟨r.1, by omega⟩
        rw [htel, hv0 j]
        simp [A0]
      . rw [dif_neg hr]
        have hpart : (∑ i ∈ Finset.univ.filter (fun i : Fin (2 * m) => i.1 < r.1), M i j) =
            (∑ i ∈ Finset.univ.filter (fun i : Fin (2 * m) => i.1 < m), M i j) + (∑ i ∈ Finset.univ.filter (fun i : Fin (2 * m) => m <= i.1 /\ i.1 < r.1), M i j) := by
          rw [<- Finset.sum_union]
          . congr 1; ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union]; omega
          . rw [Finset.disjoint_left]; intro i h1 h2
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2; omega
        rw [hpart]
        have hp1 : (∑ i ∈ Finset.univ.filter (fun i : Fin (2 * m) => i.1 < m), M i j) =
            A0 (v (Fin.last m) j) := by
          have hsub : (∑ i ∈ Finset.univ.filter (fun i : Fin (2 * m) => i.1 < m), M i j) =
              ∑ i ∈ Finset.univ.filter (fun i : Fin m => i.1 < (Fin.last m).1),
                (A0 (v i.succ j) - A0 (v i.castSucc j)) := by
            refine Finset.sum_bij (fun i hi => ⟨i.1, (Finset.mem_filter.mp hi).2⟩) ?_ ?_ ?_ ?_
            . intro i hi; simp
            . intro a _ b _ hab; exact Fin.ext (by simpa using congrArg Fin.val hab)
            . intro i hi; exact ⟨⟨i.1, by omega⟩, by simp [i.2], by ext; rfl⟩
            . intro i hi; exact hM_col_top ⟨i.1, (Finset.mem_filter.mp hi).2⟩ j
          rw [hsub, A9 (fun k : Fin (m + 1) => v k j) (Fin.last m), hv0 j]
          simp [A0]
        have hp2 : (∑ i ∈ Finset.univ.filter (fun i : Fin (2 * m) => m <= i.1 /\ i.1 < r.1), M i j) =
            A0 (v (Fin.last m) j.rev) - A0 (v ⟨2 * m - r.1, by omega⟩ j.rev) := by
          have hbij : (∑ i ∈ Finset.univ.filter (fun i : Fin (2 * m) => m <= i.1 /\ i.1 < r.1), M i j) =
              ∑ k ∈ Finset.univ.filter (fun k : Fin m => 2 * m - r.1 <= k.1),
                (A0 (v k.succ j.rev) - A0 (v k.castSucc j.rev)) := by
            refine Finset.sum_bij (fun i hi => ⟨2 * m - 1 - i.1, by
              have := (Finset.mem_filter.mp hi).2; omega⟩) ?_ ?_ ?_ ?_
            . intro i hi
              have := (Finset.mem_filter.mp hi).2
              simp only [Finset.mem_filter, Finset.mem_univ, true_and]; omega
            . intro a ha b hb hab
              have hval := congrArg Fin.val hab; dsimp at hval
              have := (Finset.mem_filter.mp ha).2; have := (Finset.mem_filter.mp hb).2
              exact Fin.ext (by omega)
            . intro k hk
              have hk' := (Finset.mem_filter.mp hk).2
              refine ⟨⟨2 * m - 1 - k.1, by omega⟩, ?_, by ext; dsimp; omega⟩
              simp only [Finset.mem_filter, Finset.mem_univ, true_and]; omega
            . intro i hi
              have hi' := (Finset.mem_filter.mp hi).2
              have hrev : i.rev = ⟨2 * m - 1 - i.1, by omega⟩ := by
                ext; simp [Fin.val_rev]; omega
              rw [<- hM_ht i j, hrev]
              exact hM_col_top ⟨2 * m - 1 - i.1, by omega⟩ j.rev
          rw [hbij]
          have hadd := Finset.sum_filter_add_sum_filter_not Finset.univ
            (fun k : Fin m => k.1 < 2 * m - r.1)
            (fun k : Fin m => A0 (v k.succ j.rev) - A0 (v k.castSucc j.rev))
          have hcompl : Finset.univ.filter (fun k : Fin m => ¬ (k.1 < 2 * m - r.1)) =
              Finset.univ.filter (fun k : Fin m => 2 * m - r.1 <= k.1) := by
            ext k; simp
          rw [hcompl] at hadd
          have htot : (∑ k : Fin m,
              (A0 (v k.succ j.rev) - A0 (v k.castSucc j.rev))) =
              A0 (v (Fin.last m) j.rev) - A0 (v 0 j.rev) := by
            rw [<- B1, A9 (fun k : Fin (m + 1) => v k j.rev) (Fin.last m)]
          have hpre := A9 (fun k : Fin (m + 1) => v k j.rev)
            ⟨2 * m - r.1, by omega⟩
          linarith
        rw [hp1, hp2, hvr j, Ci]
        ring
    ⟨M, by
      refine ⟨?_, ?_, ?_, ?_, ?_, hM_ht⟩
      . intro i j
        simp only [M, Matrix.of_apply]
        split_ifs <;> exact C0 _ _
      . intro i
        by_cases hi : i.1 < m
        . have hrow : ∀ j : Fin (2 * m), M i j =
              A0 (h ⟨i.1, hi⟩ j.succ) - A0 (h ⟨i.1, hi⟩ j.castSucc) := fun j => by
            simp [M, hi]
          simp_rw [hrow]
          rw [<- B1, A9, hh0 ⟨i.1, hi⟩, hhl ⟨i.1, hi⟩]
          simp [A0]
        . have hrev : i.rev.1 < m := by simp [Fin.val_rev]; omega
          have hsum : (∑ j : Fin (2 * m), M i j) = ∑ j : Fin (2 * m), M i.rev j := by
            refine Finset.sum_bij (fun j _ => j.rev) (fun _ _ => Finset.mem_univ _)
              (fun _ _ _ _ h => Fin.rev_injective h)
              (fun j _ => ⟨j.rev, Finset.mem_univ _, Fin.rev_rev j⟩) (fun j _ => (hM_ht i j).symm)
          rw [hsum]
          have hrow : ∀ j : Fin (2 * m), M i.rev j =
              A0 (h ⟨i.rev.1, hrev⟩ j.succ) - A0 (h ⟨i.rev.1, hrev⟩ j.castSucc) :=
            fun j => by simp only [M, Matrix.of_apply, hrev, ↓reduceDIte]
          simp_rw [hrow]
          rw [<- B1, A9, hh0 ⟨i.rev.1, hrev⟩, hhl ⟨i.rev.1, hrev⟩]
          simp [A0]
      . intro j
        rw [<- B1, hcol_pref j (Fin.last (2 * m))]
        by_cases hm0 : m = 0
        . subst hm0; exact Fin.elim0 j
        . have hnot : ¬ ((Fin.last (2 * m)).1 <= m) := by simp; omega
          rw [dif_neg hnot]
          have hz : (⟨2 * m - (Fin.last (2 * m)).1, by omega⟩ : Fin (m + 1)) = 0 := by
            ext; simp
          rw [hz, hv0 j.rev]
          simp [A0]
      . intro i k
        rw [Ah]
        by_cases hi : i.1 < m
        . have hrow : ∀ j : Fin (2 * m), M i j =
              A0 (h ⟨i.1, hi⟩ j.succ) - A0 (h ⟨i.1, hi⟩ j.castSucc) := fun j => by
            simp [M, hi]
          simp_rw [hrow]
          rw [A9, hh0 ⟨i.1, hi⟩]
          cases h ⟨i.1, hi⟩ k.succ <;> simp [A0]
        . have hrev : i.rev.1 < m := by simp [Fin.val_rev]; omega
          have hrow : ∀ j : Fin (2 * m), M i j = M i.rev j.rev := fun j => (hM_ht i j).symm
          simp_rw [hrow]
          have hadd := Bl (fun j : Fin (2 * m) => M i.rev j) k.succ
          have htot : ∑ j : Fin (2 * m), M i.rev j = 1 := by
            have hrow' : ∀ j : Fin (2 * m), M i.rev j =
                A0 (h ⟨i.rev.1, hrev⟩ j.succ) - A0 (h ⟨i.rev.1, hrev⟩ j.castSucc) :=
              fun j => by simp only [M, Matrix.of_apply, hrev, ↓reduceDIte]
            simp_rw [hrow']
            rw [<- B1, A9, hh0 ⟨i.rev.1, hrev⟩, hhl ⟨i.rev.1, hrev⟩]
            simp [A0]
          have hother : (∑ j ∈ Finset.univ.filter (fun j : Fin (2 * m) => j.1 < k.succ.rev.1),
              M i.rev j) = A0 (h ⟨i.rev.1, hrev⟩ k.succ.rev) := by
            have hrow' : ∀ j : Fin (2 * m), M i.rev j =
                A0 (h ⟨i.rev.1, hrev⟩ j.succ) - A0 (h ⟨i.rev.1, hrev⟩ j.castSucc) :=
              fun j => by simp only [M, Matrix.of_apply, hrev, ↓reduceDIte]
            simp_rw [hrow']
            rw [A9, hh0 ⟨i.rev.1, hrev⟩]
            simp [A0]
          rw [htot, hother] at hadd
          cases h ⟨i.rev.1, hrev⟩ k.succ.rev <;> simp [A0] at hadd ⊢ <;> omega
      . intro j k
        rw [Ah, hcol_pref j k.succ]
        split_ifs
        . cases v ⟨k.succ.1, by omega⟩ j <;> simp [A0]
        . cases v ⟨2 * m - k.succ.1, by omega⟩ j.rev <;> simp [A0]⟩
  left_inv M := by
    ext i j
    have hpref_row : ∀ (r : Fin (2 * m)) (c : Fin (2 * m + 1)),
        let s := ∑ k ∈ Finset.univ.filter (fun k : Fin (2 * m) => k.1 < c.1), M.1 r k
        s = 0 \/ s = 1 := by
      intro r c; rcases c with ⟨c, hc⟩
      cases c with
      | zero =>
        left; simp
      | succ c' =>
        have hlt : c' < 2 * m := by omega
        have heq := Ah (⟨c', hlt⟩ : Fin (2 * m))
        change (∑ k ∈ Finset.univ.filter (fun k : Fin (2 * m) => k.1 < (⟨c', hlt⟩ : Fin (2 * m)).succ.1),
          M.1 r k) = 0 ∨
          (∑ k ∈ Finset.univ.filter (fun k : Fin (2 * m) => k.1 < (⟨c', hlt⟩ : Fin (2 * m)).succ.1),
          M.1 r k) = 1
        rw [<- heq]
        exact M.2.2.2.2.1 r ⟨c', hlt⟩
    have hh_int : ∀ (r : Fin (2 * m)) (c : Fin (2 * m + 1)),
        A0 (decide ((∑ k ∈ Finset.univ.filter (fun k : Fin (2 * m) => k.1 < c.1),
          M.1 r k) = 1)) =
        ∑ k ∈ Finset.univ.filter (fun k : Fin (2 * m) => k.1 < c.1), M.1 r k := by
      intro r c
      rcases hpref_row r c with h0 | h1
      . simp [A0, h0]
      . simp [A0, h1]
    simp only [Matrix.of_apply]
    by_cases hi : i.1 < m
    . rw [dif_pos hi, hh_int, hh_int, Ai]
    . rw [dif_neg hi, hh_int, hh_int, Ai]
      have hrev : i.rev = ⟨2 * m - 1 - i.1, by omega⟩ := by ext; simp [Fin.val_rev]; omega
      rw [<- hrev]
      exact M.2.2.2.2.2.2 i j
  right_inv p := by
    ext i j
    . dsimp only
      simp only [Matrix.of_apply]
      have hrow : ∀ k : Fin (2 * m),
          (if hi : i.1 < m then
            A0 (p.1.1 ⟨i.1, hi⟩ k.succ) - A0 (p.1.1 ⟨i.1, hi⟩ k.castSucc)
          else
            A0 (p.1.1 ⟨2 * m - 1 - i.1, by omega⟩ k.rev.succ) - A0 (p.1.1 ⟨2 * m - 1 - i.1, by omega⟩ k.rev.castSucc)) =
          A0 (p.1.1 i k.succ) - A0 (p.1.1 i k.castSucc) := fun k => by
        rw [dif_pos i.2]
      simp_rw [hrow, A9, (p.2.1.1 i).1]
      cases p.1.1 i j <;> simp [A0]
    . dsimp only
      simp only [Matrix.of_apply]
      have hsum : (∑ k ∈ Finset.univ.filter (fun k : Fin (2 * m) => k.1 < i.1),
          (if hk : k.1 < m then
            A0 (p.1.1 ⟨k.1, hk⟩ j.succ) - A0 (p.1.1 ⟨k.1, hk⟩ j.castSucc)
          else
            A0 (p.1.1 ⟨2 * m - 1 - k.1, by omega⟩ j.rev.succ) - A0 (p.1.1 ⟨2 * m - 1 - k.1, by omega⟩ j.rev.castSucc))) =
          ∑ k ∈ Finset.univ.filter (fun k : Fin m => k.1 < i.1),
            (A0 (p.1.2 k.succ j) - A0 (p.1.2 k.castSucc j)) := by
        refine Finset.sum_bij (fun k hk => ⟨k.1, by
          have := (Finset.mem_filter.mp hk).2; omega⟩) ?_ ?_ ?_ ?_
        . intro k hk; simp [(Finset.mem_filter.mp hk).2]
        . intro a _ b _ hab; exact Fin.ext (by simpa using congrArg Fin.val hab)
        . intro k hk; exact ⟨⟨k.1, by omega⟩, by simp [(Finset.mem_filter.mp hk).2], by ext; rfl⟩
        . intro k hk
          have hkm : k.1 < m := by have := (Finset.mem_filter.mp hk).2; omega
          rw [dif_pos hkm]
          exact (Be _ _ _ _).mp (p.2.2 ⟨k.1, hkm⟩ j)
      have hval : (∑ k ∈ Finset.univ.filter (fun k : Fin (2 * m) => k.1 < i.1),
          (if hk : k.1 < m then
            A0 (p.1.1 ⟨k.1, hk⟩ j.succ) - A0 (p.1.1 ⟨k.1, hk⟩ j.castSucc)
          else
            A0 (p.1.1 ⟨2 * m - 1 - k.1, by omega⟩ j.rev.succ) - A0 (p.1.1 ⟨2 * m - 1 - k.1, by omega⟩ j.rev.castSucc))) =
          A0 (p.1.2 i j) := by
        rw [hsum, A9 (fun k : Fin (m + 1) => p.1.2 k j) i, p.2.1.2.1 j]
        simp [A0]
      simp only [hval]
      cases p.1.2 i j <;> simp [A0]
lemma G1 (m : ℕ) :
    Ba m (fun _ => 1) (fun _ => 1) = (ω - 1) ^ (2 * m ^ 2) * (a (2 * m) : QOmega) := by
  have hcol1 : ∀ j : Fin (2 * m), Ab (fun _ : Fin m => (1 : QOmega)) j = 1 := fun j => by
    unfold Ab; split_ifs <;> rfl
  have hwt : ∀ h v,
      Aj (fun _ : Fin m => (1 : QOmega)) (fun _ : Fin m => (1 : QOmega)) h v =
        if Bf h v /\ D2 h v then (ω - 1) ^ (2 * m ^ 2) else 0 := by
    intro h v
    unfold Aj
    simp_rw [hcol1, Fm]
    by_cases hb : Bf h v
    . rw [if_pos hb]
      by_cases hi : D2 h v
      . rw [if_pos ⟨hb, hi⟩]
        have h1 : ∀ (i : Fin m) (j : Fin (2 * m)),
            (if Bq (h i j.castSucc) (h i j.succ) (v i.castSucc j) (v i.succ j) then
              ω - 1 else 0) = ω - 1 := fun i j => if_pos (hi i j)
        simp_rw [h1, Finset.prod_const, Finset.card_univ, Fintype.card_fin, <- pow_mul]
        congr 1; ring
      . rw [if_neg (fun hc => hi hc.2)]
        unfold D2 at hi
        push Not at hi
        rcases hi with ⟨i0, j0, hnot⟩
        refine Finset.prod_eq_zero (Finset.mem_univ i0) ?_
        exact Finset.prod_eq_zero (Finset.mem_univ j0) (if_neg hnot)
    . rw [if_neg hb, if_neg (fun hc => hb hc.1)]
  unfold Ba
  simp_rw [hwt]
  rw [<- Fintype.sum_prod_type']
  simp only [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul]
  rw [mul_comm]
  congr 1
  have hcard_sub : (Finset.univ.filter (fun p : (Fin m -> Fin (2 * m + 1) -> Bool) ×
      (Fin (m + 1) -> Fin (2 * m) -> Bool) => Bf p.1 p.2 /\ D2 p.1 p.2)).card =
      Fintype.card { p : (Fin m -> Fin (2 * m + 1) -> Bool) × (Fin (m + 1) -> Fin (2 * m) -> Bool) //
        Bf p.1 p.2 /\ D2 p.1 p.2 } :=
    (Fintype.card_subtype _).symm
  have hcard_eq : Fintype.card { p : (Fin m -> Fin (2 * m + 1) -> Bool) ×
      (Fin (m + 1) -> Fin (2 * m) -> Bool) // Bf p.1 p.2 /\ D2 p.1 p.2 } =
      a (2 * m) := by
    unfold a
    rw [<- Nat.card_eq_fintype_card, <- Nat.card_congr (Fi m)]
    exact Nat.card_coe_set_eq { M : Matrix (Fin (2 * m)) (Fin (2 * m)) ℤ | IsHalfTurnASM M }
  rw [hcard_sub, hcard_eq]
def Ck {α β : Type*} [DecidableEq α] (a : α) :
    (α -> β) ≃ β × ({x : α // x ≠ a} -> β) where
  toFun f := (f a, fun x => f x.1)
  invFun p x := if h : x = a then p.1 else p.2 ⟨x, h⟩
  left_inv f := by funext x; by_cases h : x = a <;> simp [h]
  right_inv p := by
    rcases p with ⟨p1, pR⟩
    ext
    . simp
    . rename_i x; simp [x.2]
def B8 {α β γ : Type*} : (α -> β -> γ) ≃ (β -> α -> γ) where
  toFun f b a := f a b
  invFun f a b := f b a
  left_inv _ := rfl
  right_inv _ := rfl
def B9 {α β : Type*} [DecidableEq α] {a b : α} (hab : a ≠ b) :
    (α -> β) ≃ (β × β) × ({x : α // x ≠ a /\ x ≠ b} -> β) where
  toFun f := ((f a, f b), fun x => f x.1)
  invFun p x := if h1 : x = a then p.1.1 else if h2 : x = b then p.1.2 else p.2 ⟨x, h1, h2⟩
  left_inv f := by
    funext x
    dsimp only
    by_cases h1 : x = a
    . rw [dif_pos h1, h1]
    . by_cases h2 : x = b
      . rw [dif_neg h1, dif_pos h2, h2]
      . rw [dif_neg h1, dif_neg h2]
  right_inv p := by
    rcases p with ⟨⟨p1, p2⟩, pR⟩
    apply Prod.ext
    . apply Prod.ext
      . simp
      . simp [hab.symm]
    . funext x; simp [x.2.1, x.2.2]
def Bi {α β : Type*} [DecidableEq α] {a b c d : α}
    (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d) :
    (α -> β) ≃ ((β × β) × (β × β)) × ({x : α // x ≠ a /\ x ≠ b /\ x ≠ c /\ x ≠ d} -> β) where
  toFun f := (((f a, f b), (f c, f d)), fun x => f x.1)
  invFun p x :=
    if h1 : x = a then p.1.1.1
    else if h2 : x = b then p.1.1.2
    else if h3 : x = c then p.1.2.1
    else if h4 : x = d then p.1.2.2
    else p.2 ⟨x, h1, h2, h3, h4⟩
  left_inv f := by
    funext x
    dsimp only
    by_cases h1 : x = a
    . rw [dif_pos h1, h1]
    . by_cases h2 : x = b
      . rw [dif_neg h1, dif_pos h2, h2]
      . by_cases h3 : x = c
        . rw [dif_neg h1, dif_neg h2, dif_pos h3, h3]
        . by_cases h4 : x = d
          . rw [dif_neg h1, dif_neg h2, dif_neg h3, dif_pos h4, h4]
          . rw [dif_neg h1, dif_neg h2, dif_neg h3, dif_neg h4]
  right_inv p := by
    rcases p with ⟨⟨⟨p1, p2⟩, ⟨p3, p4⟩⟩, pR⟩
    apply Prod.ext
    . apply Prod.ext
      . apply Prod.ext
        . simp
        . simp [hab.symm]
      . apply Prod.ext
        . simp [hac.symm, hbc.symm]
        . simp [had.symm, hbd.symm, hcd.symm]
    . funext x; simp [x.2.1, x.2.2.1, x.2.2.2.1, x.2.2.2.2]
lemma Bd {A B : Type*} [Fintype A] [Fintype B] [DecidableEq A]
    (f : A -> QOmega) (f' : B -> QOmega) (c : QOmega)
    (emb : B -> A) (proj : A -> B)
    (hleft : ∀ q, proj (emb q) = q)
    (hsupp : ∀ p, f p ≠ 0 -> emb (proj p) = p)
    (heval : ∀ q, f (emb q) = c * f' q) :
    ∑ p : A, f p = c * ∑ q : B, f' q := by
  have hemb_inj : Function.Injective emb := fun q1 q2 h => by
    have := congrArg proj h; rwa [hleft, hleft] at this
  have hzero_out : ∀ p : A, p ∉ Finset.univ.image emb -> f p = 0 := by
    intro p hp
    by_contra hne
    exact hp (Finset.mem_image.mpr ⟨proj p, Finset.mem_univ _, hsupp p hne⟩)
  rw [<- Finset.sum_subset (Finset.subset_univ (Finset.univ.image emb))
      (fun p _ hp => hzero_out p hp)]
  rw [Finset.sum_image (fun q1 _ q2 _ h => hemb_inj h)]
  simp_rw [heval, <- Finset.mul_sum]
lemma ω_mul_nat_sub_ω_sq_mul_nat_ne_zero (a b : ℕ) :
    ω * ((a + 1 : ℕ) : QOmega) - ω ^ 2 * ((b + 1 : ℕ) : QOmega) ≠ 0 := by
  intro h
  have hre := congrArg QOmega.re h
  simp only [ω, pow_two, QOmega.sub_re, QOmega.mul_re, QOmega.natCast_re, QOmega.natCast_im, QOmega.zero_re] at hre
  have hb : ((b + 1 : ℕ) : ℚ) > 0 := by positivity
  linarith
lemma Dy {R1 R2 : ℕ}
    (c : QOmega)
    (A : (Fin R1 -> Bool) -> (Fin (R1 + 1) -> Bool) -> (Fin (R1 + 1) -> Bool) -> QOmega)
    (B : (Fin R2 -> Bool) -> (Fin (R2 + 1) -> Bool) -> (Fin (R2 + 1) -> Bool) -> QOmega) :
    (∑ v1 : Fin (R1 + 1) -> Bool, ∑ v2 : Fin (R1 + 1) -> Bool, ∑ v3 : Fin (R2 + 1) -> Bool, ∑ v4 : Fin (R2 + 1) -> Bool, ∑ mh1 : Fin R1 -> Bool, ∑ mh2 : Fin R2 -> Bool,
        if (v1 0 = false /\ v2 0 = false /\ v3 0 = false /\ v4 0 = false) ∧
            v3 (Fin.last R2) = !(v2 (Fin.last R1)) /\ v4 (Fin.last R2) = !(v1 (Fin.last R1)) then
          c * A mh1 v1 v2 * B mh2 v3 v4
        else 0) =
    c * ∑ s1 : Bool, ∑ s2 : Bool,
      (∑ mh1 : Fin R1 -> Bool, ∑ v1 : Fin (R1 + 1) -> Bool, ∑ v2 : Fin (R1 + 1) -> Bool,
        if v1 0 = false /\ v2 0 = false /\ v1 (Fin.last R1) = s1 /\ v2 (Fin.last R1) = s2 then
          A mh1 v1 v2 else 0) * (∑ mh2 : Fin R2 -> Bool, ∑ v3 : Fin (R2 + 1) -> Bool, ∑ v4 : Fin (R2 + 1) -> Bool,
        if v3 0 = false /\ v4 0 = false /\ v3 (Fin.last R2) = !s2 /\ v4 (Fin.last R2) = !s1 then
          B mh2 v3 v4 else 0) := by
  let P1 := (Fin R1 -> Bool) × (Fin (R1 + 1) -> Bool) × (Fin (R1 + 1) -> Bool)
  let P2 := (Fin R2 -> Bool) × (Fin (R2 + 1) -> Bool) × (Fin (R2 + 1) -> Bool)
  have hRHS : (c * ∑ s1 : Bool, ∑ s2 : Bool,
      (∑ mh1 : Fin R1 -> Bool, ∑ v1 : Fin (R1 + 1) -> Bool, ∑ v2 : Fin (R1 + 1) -> Bool,
        if v1 0 = false /\ v2 0 = false /\ v1 (Fin.last R1) = s1 /\ v2 (Fin.last R1) = s2 then
          A mh1 v1 v2 else 0) * (∑ mh2 : Fin R2 -> Bool, ∑ v3 : Fin (R2 + 1) -> Bool, ∑ v4 : Fin (R2 + 1) -> Bool,
        if v3 0 = false /\ v4 0 = false /\ v3 (Fin.last R2) = !s2 /\ v4 (Fin.last R2) = !s1 then
          B mh2 v3 v4 else 0)) =
      ∑ p1 : P1, ∑ p2 : P2,
        c * (∑ s1 : Bool, ∑ s2 : Bool,
          (if p1.2.1 0 = false /\ p1.2.2 0 = false ∧
              p1.2.1 (Fin.last R1) = s1 /\ p1.2.2 (Fin.last R1) = s2 then
            A p1.1 p1.2.1 p1.2.2 else 0) * (if p2.2.1 0 = false /\ p2.2.2 0 = false ∧
              p2.2.1 (Fin.last R2) = !s2 /\ p2.2.2 (Fin.last R2) = !s1 then
            B p2.1 p2.2.1 p2.2.2 else 0)) := by
    have hpack : ∀ s1 s2 : Bool,
        (∑ mh1 : Fin R1 -> Bool, ∑ v1 : Fin (R1 + 1) -> Bool, ∑ v2 : Fin (R1 + 1) -> Bool,
          if v1 0 = false /\ v2 0 = false /\ v1 (Fin.last R1) = s1 /\ v2 (Fin.last R1) = s2 then
            A mh1 v1 v2 else 0) * (∑ mh2 : Fin R2 -> Bool, ∑ v3 : Fin (R2 + 1) -> Bool, ∑ v4 : Fin (R2 + 1) -> Bool,
          if v3 0 = false /\ v4 0 = false /\ v3 (Fin.last R2) = !s2 /\ v4 (Fin.last R2) = !s1 then
            B mh2 v3 v4 else 0) =
        ∑ p1 : P1, ∑ p2 : P2,
          (if p1.2.1 0 = false /\ p1.2.2 0 = false ∧
              p1.2.1 (Fin.last R1) = s1 /\ p1.2.2 (Fin.last R1) = s2 then
            A p1.1 p1.2.1 p1.2.2 else 0) * (if p2.2.1 0 = false /\ p2.2.2 0 = false ∧
              p2.2.1 (Fin.last R2) = !s2 /\ p2.2.2 (Fin.last R2) = !s1 then
            B p2.1 p2.2.1 p2.2.2 else 0) := by
      intro s1 s2
      symm
      dsimp only [P1, P2]
      simp_rw [<- Finset.mul_sum, <- Finset.sum_mul, Fintype.sum_prod_type]
    simp_rw [hpack]
    rw [Finset.mul_sum]
    simp_rw [Finset.mul_sum]
    rw [<- Fintype.sum_prod_type' (f := fun s1 s2 : Bool => _)]
    conv_lhs => arg 2; ext s; rw [<- Fintype.sum_prod_type' (f := fun (p1 : P1) (p2 : P2) => _)]
    rw [Finset.sum_comm]
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun p1 _ => Finset.sum_congr rfl fun p2 _ => ?_
    rw [Fintype.sum_prod_type]
  rw [hRHS]
  have hinner : ∀ (p1 : P1) (p2 : P2),
      c * (∑ s1 : Bool, ∑ s2 : Bool,
        (if p1.2.1 0 = false /\ p1.2.2 0 = false ∧
            p1.2.1 (Fin.last R1) = s1 /\ p1.2.2 (Fin.last R1) = s2 then
          A p1.1 p1.2.1 p1.2.2 else 0) * (if p2.2.1 0 = false /\ p2.2.2 0 = false ∧
            p2.2.1 (Fin.last R2) = !s2 /\ p2.2.2 (Fin.last R2) = !s1 then
          B p2.1 p2.2.1 p2.2.2 else 0)) =
      if (p1.2.1 0 = false /\ p1.2.2 0 = false /\ p2.2.1 0 = false /\ p2.2.2 0 = false) ∧
          p2.2.1 (Fin.last R2) = !(p1.2.2 (Fin.last R1)) ∧
          p2.2.2 (Fin.last R2) = !(p1.2.1 (Fin.last R1)) then
        c * A p1.1 p1.2.1 p1.2.2 * B p2.1 p2.2.1 p2.2.2
      else 0 := by
    intro ⟨mh1, v1, v2⟩ ⟨mh2, v3, v4⟩
    by_cases h0 : v1 0 = false /\ v2 0 = false /\ v3 0 = false /\ v4 0 = false
    . rcases h0 with ⟨h1, h2, h3, h4⟩
      simp only [h1, h2, h3, h4, true_and, Fintype.sum_bool]
      cases v1 (Fin.last R1) <;> cases v2 (Fin.last R1) <;>
        cases v3 (Fin.last R2) <;> cases v4 (Fin.last R2) <;>
        simp [mul_assoc]
    . rw [if_neg (fun hc => h0 hc.1)]
      have hz : ∀ s1 s2 : Bool,
          (if v1 0 = false /\ v2 0 = false /\ v1 (Fin.last R1) = s1 /\ v2 (Fin.last R1) = s2 then
            A mh1 v1 v2 else 0) * (if v3 0 = false /\ v4 0 = false /\ v3 (Fin.last R2) = !s2 /\ v4 (Fin.last R2) = !s1 then
            B mh2 v3 v4 else 0) = 0 := by
        intro s1 s2
        by_cases ha : v1 0 = false /\ v2 0 = false
        . have hb : ¬ (v3 0 = false /\ v4 0 = false) := fun hb => h0 ⟨ha.1, ha.2, hb.1, hb.2⟩
          have h2 : (if v3 0 = false /\ v4 0 = false /\ v3 (Fin.last R2) = !s2 ∧
              v4 (Fin.last R2) = !s1 then B mh2 v3 v4 else 0) = 0 :=
            if_neg (fun hc => hb ⟨hc.1, hc.2.1⟩)
          rw [h2, mul_zero]
        . have h1 : (if v1 0 = false /\ v2 0 = false /\ v1 (Fin.last R1) = s1 ∧
              v2 (Fin.last R1) = s2 then A mh1 v1 v2 else 0) = 0 :=
            if_neg (fun hc => ha ⟨hc.1, hc.2.1⟩)
          rw [h1, zero_mul]
      simp [hz]
  simp_rw [hinner]
  dsimp only [P1, P2]
  simp_rw [Fintype.sum_prod_type]
  symm
  rw [Finset.sum_comm]
  conv_lhs => arg 2; ext v1; rw [Finset.sum_comm]
  conv_lhs => arg 2; ext v1; arg 2; ext v2; rw [Finset.sum_comm]
  conv_lhs =>
    arg 2; ext v1; arg 2; ext v2; arg 2; ext mh2
    rw [Finset.sum_comm]
    arg 2; ext v3; rw [Finset.sum_comm]
  conv_lhs =>
    arg 2; ext v1; arg 2; ext v2
    rw [Finset.sum_comm]
    arg 2; ext v3; rw [Finset.sum_comm]
    arg 2; ext v4; rw [Finset.sum_comm]
lemma F7 {m : ℕ} (x y : Fin m -> QOmega)
    (k : Fin m) (hk : k.1 + 1 < m) :
    (ω * y k - ω ^ 2 * y ⟨k.1 + 1, hk⟩) * Ba m x y =
    (ω * y k - ω ^ 2 * y ⟨k.1 + 1, hk⟩) * Ba m x (y ∘ Equiv.swap k ⟨k.1 + 1, hk⟩) := by
  let k' : Fin m := ⟨k.1 + 1, hk⟩
  let c1 : Fin (2 * m + 1) := ⟨k.1 + 1, by omega⟩
  let c2 : Fin (2 * m + 1) := ⟨2 * m - 1 - k.1, by omega⟩
  let j1 : Fin (2 * m) := ⟨k.1, by omega⟩
  let j2 : Fin (2 * m) := ⟨k.1 + 1, by omega⟩
  let j3 : Fin (2 * m) := ⟨2 * m - 2 - k.1, by omega⟩
  let j4 : Fin (2 * m) := ⟨2 * m - 1 - k.1, by omega⟩
  have hc12 : c1 ≠ c2 := fun h => by have := congrArg Fin.val h; dsimp [c1, c2] at this; omega
  have hj12 : j1 ≠ j2 := fun h => by have := congrArg Fin.val h; dsimp [j1, j2] at this; omega
  have hj13 : j1 ≠ j3 := fun h => by have := congrArg Fin.val h; dsimp [j1, j3] at this; omega
  have hj14 : j1 ≠ j4 := fun h => by have := congrArg Fin.val h; dsimp [j1, j4] at this; omega
  have hj23 : j2 ≠ j3 := fun h => by have := congrArg Fin.val h; dsimp [j2, j3] at this; omega
  have hj24 : j2 ≠ j4 := fun h => by have := congrArg Fin.val h; dsimp [j2, j4] at this; omega
  have hj34 : j3 ≠ j4 := fun h => by have := congrArg Fin.val h; dsimp [j3, j4] at this; omega
  have hc0 : (0 : Fin (2 * m + 1)) ≠ c1 /\ (0 : Fin (2 * m + 1)) ≠ c2 := by
    constructor <;> (intro h; have := congrArg Fin.val h; dsimp [c1, c2] at this; omega)
  have hcL : Fin.last (2 * m) ≠ c1 /\ Fin.last (2 * m) ≠ c2 := by
    constructor <;> (intro h; have := congrArg Fin.val h; dsimp [c1, c2] at this; omega)
  have hj1w : j1.castSucc ≠ c1 /\ j1.castSucc ≠ c2 := by
    constructor <;> (intro h; have := congrArg Fin.val h; dsimp [j1, c1, c2] at this; omega)
  have hj2e : j2.succ ≠ c1 /\ j2.succ ≠ c2 := by
    constructor <;> (intro h; have := congrArg Fin.val h; dsimp [j2, c1, c2] at this; omega)
  have hj3w : j3.castSucc ≠ c1 /\ j3.castSucc ≠ c2 := by
    constructor <;> (intro h; have := congrArg Fin.val h; dsimp [j3, c1, c2] at this; omega)
  have hj4e : j4.succ ≠ c1 /\ j4.succ ≠ c2 := by
    constructor <;> (intro h; have := congrArg Fin.val h; dsimp [j4, c1, c2] at this; omega)
  have hj1e : j1.succ = c1 := by ext; simp [j1, c1]
  have hj2w : j2.castSucc = c1 := by ext; simp [j2, c1]
  have hj3e : j3.succ = c2 := by ext; simp [j3, c2]; omega
  have hj4w : j4.castSucc = c2 := by ext; simp [j4, c2]
  have hj1_rev : j1.rev = j4 := by ext; simp [Fin.val_rev, j1, j4]; omega
  have hj2_rev : j2.rev = j3 := by ext; simp [Fin.val_rev, j2, j3]; omega
  have hj3_rev : j3.rev = j2 := by ext; simp [Fin.val_rev, j2, j3]; omega
  have hj4_rev : j4.rev = j1 := by ext; simp [Fin.val_rev, j1, j4]; omega
  let HRestTy := {c : Fin (2 * m + 1) // c ≠ c1 /\ c ≠ c2} -> Fin m -> Bool
  let VRestTy := {j : Fin (2 * m) // j ≠ j1 /\ j ≠ j2 /\ j ≠ j3 /\ j ≠ j4} -> Fin (m + 1) -> Bool
  let eH : (Fin m -> Fin (2 * m + 1) -> Bool) ≃ ((Fin m -> Bool) × (Fin m -> Bool)) × HRestTy :=
    B8.trans (B9 hc12)
  let eV : (Fin (m + 1) -> Fin (2 * m) -> Bool) ≃
      (((Fin (m + 1) -> Bool) × (Fin (m + 1) -> Bool)) ×
       ((Fin (m + 1) -> Bool) × (Fin (m + 1) -> Bool))) × VRestTy :=
    B8.trans (Bi hj12 hj13 hj14 hj23 hj24 hj34)
  let S4 : Finset (Fin (2 * m)) := {j1, j2, j3, j4}
  let RestBdry (hR : HRestTy) (vR : VRestTy) : Prop :=
    (∀ i : Fin m, hR ⟨0, hc0⟩ i = false /\ hR ⟨Fin.last (2 * m), hcL⟩ i = true) ∧
    (∀ j : {j : Fin (2 * m) // j ≠ j1 /\ j ≠ j2 /\ j ≠ j3 /\ j ≠ j4}, vR j 0 = false) ∧
    (∀ j : {j : Fin (2 * m) // j ≠ j1 /\ j ≠ j2 /\ j ≠ j3 /\ j ≠ j4},
      vR ⟨j.1.rev, by
        refine ⟨fun h => j.2.2.2.2 (by rw [<- Fin.rev_rev j.1, h, hj1_rev]),
                fun h => j.2.2.2.1 (by rw [<- Fin.rev_rev j.1, h, hj2_rev]),
                fun h => j.2.2.1 (by rw [<- Fin.rev_rev j.1, h, hj3_rev]),
                fun h => j.2.1 (by rw [<- Fin.rev_rev j.1, h, hj4_rev])⟩⟩ (Fin.last m) =
        !(vR j (Fin.last m)))
  letI : ∀ hR vR, Decidable (RestBdry hR vR) := fun _ _ => inferInstanceAs (Decidable (_ /\ _ /\ _))
  have hcw_of : ∀ {j : Fin (2 * m)}, j ≠ j1 /\ j ≠ j2 /\ j ≠ j3 /\ j ≠ j4 -> j.castSucc ≠ c1 /\ j.castSucc ≠ c2 := fun {j} hj =>
    ⟨fun hc => hj.2.1 (Fin.ext (by have hv := congrArg Fin.val hc; simp [j2, c1] at hv ⊢; omega)),
     fun hc => hj.2.2.2 (Fin.ext (by have hv := congrArg Fin.val hc; simp [j4, c2] at hv ⊢; omega))⟩
  have hce_of : ∀ {j : Fin (2 * m)}, j ≠ j1 /\ j ≠ j2 /\ j ≠ j3 /\ j ≠ j4 -> j.succ ≠ c1 /\ j.succ ≠ c2 := fun {j} hj =>
    ⟨fun hc => hj.1 (Fin.ext (by have hv := congrArg Fin.val hc; simp [j1, c1] at hv ⊢; omega)),
     fun hc => hj.2.2.1 (Fin.ext (by have hv := congrArg Fin.val hc; simp [j3, c2] at hv ⊢; omega))⟩
  let restProd (y0 : Fin m -> QOmega) (hR : HRestTy) (vR : VRestTy) : QOmega :=
    ∏ j ∈ (Finset.univ : Finset (Fin (2 * m))) \ S4, ∏ i : Fin m,
        if hj : j ≠ j1 /\ j ≠ j2 /\ j ≠ j3 /\ j ≠ j4 then
          W (x i) (Ab y0 j) (hR ⟨j.castSucc, hcw_of hj⟩ i) (hR ⟨j.succ, hce_of hj⟩ i)
            (vR ⟨j, hj⟩ i.castSucc) (vR ⟨j, hj⟩ i.succ)
        else 1
  have hdecomp : ∀ y0 : Fin m -> QOmega,
      Ba m x y0 =
        ∑ hR : HRestTy, ∑ vR : VRestTy,
          if RestBdry hR vR then
            restProd y0 hR vR * (∑ s1 : Bool, ∑ s2 : Bool,
                Au x (y0 k) (y0 k') (hR ⟨j1.castSucc, hj1w⟩) (hR ⟨j2.succ, hj2e⟩)
                  false false s1 s2 * Au x (y0 k') (y0 k) (hR ⟨j3.castSucc, hj3w⟩) (hR ⟨j4.succ, hj4e⟩)
                  false false (!s2) (!s1))
          else 0 := by
    intro y0
    have hy1 : Ab y0 j1 = y0 k := by
      unfold Ab; dsimp [j1]; rw [dif_pos k.2]
    have hy2 : Ab y0 j2 = y0 k' := by
      unfold Ab; dsimp [j2, k']; rw [dif_pos hk]
    have hy3 : Ab y0 j3 = y0 k' := by
      rw [<- hj2_rev, Dr, hy2]
    have hy4 : Ab y0 j4 = y0 k := by
      rw [<- hj1_rev, Dr, hy1]
    unfold Ba
    rw [Fintype.sum_equiv eH _ (fun pH => ∑ v, Aj x y0 (eH.symm pH) v)
      (fun h => by simp)]
    rw [Fintype.sum_prod_type, Finset.sum_comm]
    refine Finset.sum_congr rfl fun hR _ => ?_
    trans (∑ pV, ∑ pM : (Fin m -> Bool) × (Fin m -> Bool),
        Aj x y0 (eH.symm (pM, hR)) (eV.symm pV))
    . rw [Finset.sum_comm]
      refine Fintype.sum_equiv eV _ _ (fun v => by simp)
    rw [Fintype.sum_prod_type, Finset.sum_comm]
    refine Finset.sum_congr rfl fun vR _ => ?_
    have hH_c1 : ∀ mh1 mh2 i, eH.symm ((mh1, mh2), hR) i c1 = mh1 i := fun mh1 mh2 i => by
      simp [eH, B8, B9]
    have hH_c2 : ∀ mh1 mh2 i, eH.symm ((mh1, mh2), hR) i c2 = mh2 i := fun mh1 mh2 i => by
      simp [eH, B8, B9, hc12.symm]
    have hH_R : ∀ mh1 mh2 (c : {c : Fin (2 * m + 1) // c ≠ c1 /\ c ≠ c2}) i,
        eH.symm ((mh1, mh2), hR) i c.1 = hR c i := fun mh1 mh2 c i => by
      simp [eH, B8, B9, c.2.1, c.2.2]
    have hV_1 : ∀ v1 v2 v3 v4 i, eV.symm (((v1, v2), (v3, v4)), vR) i j1 = v1 i := by
      intros; simp [eV, B8, Bi]
    have hV_2 : ∀ v1 v2 v3 v4 i, eV.symm (((v1, v2), (v3, v4)), vR) i j2 = v2 i := by
      intros; simp [eV, B8, Bi, hj12.symm]
    have hV_3 : ∀ v1 v2 v3 v4 i, eV.symm (((v1, v2), (v3, v4)), vR) i j3 = v3 i := by
      intros; simp [eV, B8, Bi, hj13.symm, hj23.symm]
    have hV_4 : ∀ v1 v2 v3 v4 i, eV.symm (((v1, v2), (v3, v4)), vR) i j4 = v4 i := by
      intros; simp [eV, B8, Bi, hj14.symm, hj24.symm, hj34.symm]
    have hV_R : ∀ v1 v2 v3 v4 (j : {j : Fin (2 * m) // j ≠ j1 /\ j ≠ j2 /\ j ≠ j3 /\ j ≠ j4}) i,
        eV.symm (((v1, v2), (v3, v4)), vR) i j.1 = vR j i := fun v1 v2 v3 v4 j i => by
      simp [eV, B8, Bi, j.2.1, j.2.2.1, j.2.2.2.1, j.2.2.2.2]
    have hbdry_iff : ∀ mh1 mh2 v1 v2 v3 v4,
        Bf (eH.symm ((mh1, mh2), hR)) (eV.symm (((v1, v2), (v3, v4)), vR)) ↔ RestBdry hR vR ∧
          (v1 0 = false /\ v2 0 = false /\ v3 0 = false /\ v4 0 = false) ∧
          (v3 (Fin.last m) = !(v2 (Fin.last m)) /\ v4 (Fin.last m) = !(v1 (Fin.last m))) := by
      intro mh1 mh2 v1 v2 v3 v4
      constructor
      . rintro ⟨hbH, hbV0, hbVr⟩
        refine ⟨⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_⟩, ⟨?_, ?_⟩⟩
        . intro i
          have h0 := hbH i
          rwa [hH_R mh1 mh2 ⟨0, hc0⟩ i, hH_R mh1 mh2 ⟨Fin.last (2 * m), hcL⟩ i] at h0
        . intro j; simpa [hV_R] using hbV0 j.1
        . intro j
          have hr := hbVr j.1
          rw [hV_R v1 v2 v3 v4 j (Fin.last m)] at hr
          have hjrev_prop : j.1.rev ≠ j1 /\ j.1.rev ≠ j2 /\ j.1.rev ≠ j3 /\ j.1.rev ≠ j4 :=
            ⟨fun h => j.2.2.2.2 (by rw [<- Fin.rev_rev j.1, h, hj1_rev]),
             fun h => j.2.2.2.1 (by rw [<- Fin.rev_rev j.1, h, hj2_rev]),
             fun h => j.2.2.1 (by rw [<- Fin.rev_rev j.1, h, hj3_rev]),
             fun h => j.2.1 (by rw [<- Fin.rev_rev j.1, h, hj4_rev])⟩
          rwa [hV_R v1 v2 v3 v4 ⟨j.1.rev, hjrev_prop⟩ (Fin.last m)] at hr
        . simpa [hV_1] using hbV0 j1
        . simpa [hV_2] using hbV0 j2
        . simpa [hV_3] using hbV0 j3
        . simpa [hV_4] using hbV0 j4
        . have := hbVr j2; rwa [hj2_rev, hV_3, hV_2] at this
        . have := hbVr j1; rwa [hj1_rev, hV_4, hV_1] at this
      . rintro ⟨⟨hrH, hrV0, hrVr⟩, ⟨hv10, hv20, hv30, hv40⟩, ⟨hv3r, hv4r⟩⟩
        refine ⟨?_, ?_, ?_⟩
        . intro i
          rw [hH_R mh1 mh2 ⟨0, hc0⟩ i, hH_R mh1 mh2 ⟨Fin.last (2 * m), hcL⟩ i]
          exact hrH i
        . intro j
          by_cases h1 : j = j1; · subst h1; simpa [hV_1] using hv10
          by_cases h2 : j = j2; · subst h2; simpa [hV_2] using hv20
          by_cases h3 : j = j3; · subst h3; simpa [hV_3] using hv30
          by_cases h4 : j = j4; · subst h4; simpa [hV_4] using hv40
          rw [hV_R v1 v2 v3 v4 ⟨j, h1, h2, h3, h4⟩ 0]
          exact hrV0 ⟨j, h1, h2, h3, h4⟩
        . intro j
          by_cases h1 : j = j1; · subst h1; rw [hj1_rev, hV_4, hV_1]; exact hv4r
          by_cases h2 : j = j2; · subst h2; rw [hj2_rev, hV_3, hV_2]; exact hv3r
          by_cases h3 : j = j3
          . subst h3; rw [hj3_rev, hV_2, hV_3, hv3r, Bool.not_not]
          by_cases h4 : j = j4
          . subst h4; rw [hj4_rev, hV_1, hV_4, hv4r, Bool.not_not]
          have hjrev_prop : j.rev ≠ j1 /\ j.rev ≠ j2 /\ j.rev ≠ j3 /\ j.rev ≠ j4 :=
            ⟨fun h => h4 (by rw [<- Fin.rev_rev j, h, hj1_rev]),
             fun h => h3 (by rw [<- Fin.rev_rev j, h, hj2_rev]),
             fun h => h2 (by rw [<- Fin.rev_rev j, h, hj3_rev]),
             fun h => h1 (by rw [<- Fin.rev_rev j, h, hj4_rev])⟩
          rw [hV_R v1 v2 v3 v4 ⟨j.rev, hjrev_prop⟩ (Fin.last m), hV_R v1 v2 v3 v4 ⟨j, h1, h2, h3, h4⟩ (Fin.last m)]
          exact hrVr ⟨j, h1, h2, h3, h4⟩
    by_cases hRB : RestBdry hR vR
    . rw [if_pos hRB]
      have hprod_split : ∀ mh1 mh2 v1 v2 v3 v4,
          (∏ i : Fin m, ∏ j : Fin (2 * m),
            W (x i) (Ab y0 j)
              (eH.symm ((mh1, mh2), hR) i j.castSucc) (eH.symm ((mh1, mh2), hR) i j.succ)
              (eV.symm (((v1, v2), (v3, v4)), vR) i.castSucc j)
              (eV.symm (((v1, v2), (v3, v4)), vR) i.succ j)) =
          restProd y0 hR vR * (∏ i : Fin m,
              W (x i) (y0 k) (hR ⟨j1.castSucc, hj1w⟩ i) (mh1 i) (v1 i.castSucc) (v1 i.succ) * W (x i) (y0 k') (mh1 i) (hR ⟨j2.succ, hj2e⟩ i) (v2 i.castSucc) (v2 i.succ)) * (∏ i : Fin m,
              W (x i) (y0 k') (hR ⟨j3.castSucc, hj3w⟩ i) (mh2 i) (v3 i.castSucc) (v3 i.succ) * W (x i) (y0 k) (mh2 i) (hR ⟨j4.succ, hj4e⟩ i) (v4 i.castSucc) (v4 i.succ)) := by
        intro mh1 mh2 v1 v2 v3 v4
        rw [Finset.prod_comm]
        rw [<- Finset.prod_sdiff (Finset.subset_univ S4)]
        have hrest_eq : (∏ j ∈ Finset.univ \ S4, ∏ i : Fin m,
            W (x i) (Ab y0 j)
              (eH.symm ((mh1, mh2), hR) i j.castSucc) (eH.symm ((mh1, mh2), hR) i j.succ)
              (eV.symm (((v1, v2), (v3, v4)), vR) i.castSucc j)
              (eV.symm (((v1, v2), (v3, v4)), vR) i.succ j)) = restProd y0 hR vR := by
          refine Finset.prod_congr rfl fun j hj => Finset.prod_congr rfl fun i _ => ?_
          have hnot : j ≠ j1 /\ j ≠ j2 /\ j ≠ j3 /\ j ≠ j4 := by
            simp only [Finset.mem_sdiff, Finset.mem_univ, true_and, S4, Finset.mem_insert, Finset.mem_singleton, not_or] at hj
            exact ⟨hj.1, hj.2.1, hj.2.2.1, hj.2.2.2⟩
          rw [dif_pos hnot]
          rw [hH_R mh1 mh2 ⟨j.castSucc, _⟩ i, hH_R mh1 mh2 ⟨j.succ, _⟩ i, hV_R v1 v2 v3 v4 ⟨j, hnot⟩ i.castSucc, hV_R v1 v2 v3 v4 ⟨j, hnot⟩ i.succ]
        rw [hrest_eq]
        have hS4_prod : (∏ j ∈ S4, ∏ i : Fin m,
            W (x i) (Ab y0 j)
              (eH.symm ((mh1, mh2), hR) i j.castSucc) (eH.symm ((mh1, mh2), hR) i j.succ)
              (eV.symm (((v1, v2), (v3, v4)), vR) i.castSucc j)
              (eV.symm (((v1, v2), (v3, v4)), vR) i.succ j)) =
            (∏ i : Fin m,
              W (x i) (y0 k) (hR ⟨j1.castSucc, hj1w⟩ i) (mh1 i) (v1 i.castSucc) (v1 i.succ) * W (x i) (y0 k') (mh1 i) (hR ⟨j2.succ, hj2e⟩ i) (v2 i.castSucc) (v2 i.succ)) * (∏ i : Fin m,
              W (x i) (y0 k') (hR ⟨j3.castSucc, hj3w⟩ i) (mh2 i) (v3 i.castSucc) (v3 i.succ) * W (x i) (y0 k) (mh2 i) (hR ⟨j4.succ, hj4e⟩ i) (v4 i.castSucc) (v4 i.succ)) := by
          dsimp only [S4]
          rw [Finset.prod_insert (by simp [hj12, hj13, hj14]),
              Finset.prod_insert (by simp [hj23, hj24]),
              Finset.prod_insert (by simp [hj34]),
              Finset.prod_singleton]
          simp_rw [Finset.prod_mul_distrib]
          simp only [hy1, hy2, hy3, hy4, hj1e, hj2w, hj3e, hj4w, hH_c1, hH_c2, hV_1, hV_2, hV_3, hV_4]
          simp_rw [hH_R mh1 mh2 ⟨j1.castSucc, hj1w⟩, hH_R mh1 mh2 ⟨j2.succ, hj2e⟩, hH_R mh1 mh2 ⟨j3.castSucc, hj3w⟩, hH_R mh1 mh2 ⟨j4.succ, hj4e⟩]
          ring
        rw [hS4_prod, mul_assoc]
      simp_rw [Fintype.sum_prod_type]
      simp only [Aj, hbdry_iff, hRB, true_and]
      simp_rw [hprod_split, Dl]
      exact Dy (restProd y0 hR vR)
        (fun mh1 v1 v2 => ∏ i : Fin m,
          W (x i) (y0 k) (hR ⟨j1.castSucc, hj1w⟩ i) (mh1 i) (v1 i.castSucc) (v1 i.succ) * W (x i) (y0 k') (mh1 i) (hR ⟨j2.succ, hj2e⟩ i) (v2 i.castSucc) (v2 i.succ))
        (fun mh2 v3 v4 => ∏ i : Fin m,
          W (x i) (y0 k') (hR ⟨j3.castSucc, hj3w⟩ i) (mh2 i) (v3 i.castSucc) (v3 i.succ) * W (x i) (y0 k) (mh2 i) (hR ⟨j4.succ, hj4e⟩ i) (v4 i.castSucc) (v4 i.succ))
    . rw [if_neg hRB]
      simp_rw [Fintype.sum_prod_type]
      refine Finset.sum_eq_zero fun v1 _ => Finset.sum_eq_zero fun v2 _ =>
        Finset.sum_eq_zero fun v3 _ => Finset.sum_eq_zero fun v4 _ =>
        Finset.sum_eq_zero fun mh1 _ => Finset.sum_eq_zero fun mh2 _ => ?_
      simp [Aj, hbdry_iff, hRB]
  let y' : Fin m -> QOmega := y ∘ Equiv.swap k k'
  have hy'_k : y' k = y k' := by simp [y']
  have hy'_k' : y' k' = y k := by simp [y']
  have hrest_eq : ∀ hR vR, restProd y' hR vR = restProd y hR vR := by
    intro hR vR
    refine Finset.prod_congr rfl fun j hj => Finset.prod_congr rfl fun i _ => ?_
    split_ifs with hnot
    . have hcol : Ab y' j = Ab y j := by
        unfold Ab
        by_cases hjm : j.1 < m
        . rw [dif_pos hjm, dif_pos hjm]
          have hne1 : (⟨j.1, hjm⟩ : Fin m) ≠ k := fun h =>
            hnot.1 (Fin.ext (by simpa [j1] using congrArg Fin.val h))
          have hne2 : (⟨j.1, hjm⟩ : Fin m) ≠ k' := fun h =>
            hnot.2.1 (Fin.ext (by simpa [j2, k'] using congrArg Fin.val h))
          simp [y', Equiv.swap_apply_of_ne_of_ne hne1 hne2]
        . rw [dif_neg hjm, dif_neg hjm]
          have hne1 : (⟨2 * m - 1 - j.1, by omega⟩ : Fin m) ≠ k := fun h =>
            hnot.2.2.2 (Fin.ext (by have := congrArg Fin.val h; dsimp [j4] at this ⊢; omega))
          have hne2 : (⟨2 * m - 1 - j.1, by omega⟩ : Fin m) ≠ k' := fun h =>
            hnot.2.2.1 (Fin.ext (by have := congrArg Fin.val h; dsimp [j3, k'] at this ⊢; omega))
          simp [y', Equiv.swap_apply_of_ne_of_ne hne1 hne2]
      rw [hcol]
    . rfl
  rw [hdecomp y, hdecomp y', Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun hR _ => ?_
  rw [Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun vR _ => ?_
  split_ifs
  . rw [hrest_eq, hy'_k, hy'_k']
    have hsw := Dt x x (y k) (y k')
      (hR ⟨j1.castSucc, hj1w⟩) (hR ⟨j2.succ, hj2e⟩)
      (hR ⟨j3.castSucc, hj3w⟩) (hR ⟨j4.succ, hj4e⟩)
    rw [<- mul_assoc, mul_comm (ω * y k - ω ^ 2 * y k'), mul_assoc, hsw, <- mul_assoc, mul_comm (restProd y hR vR), mul_assoc]
  . ring
lemma Do {m : ℕ} (x : Fin (m + 1) -> QOmega)
    (f : Fin (m + 1) -> ℕ) (j : Fin (m + 1)) :
    Ba (m + 1) x (fun i => ((f (Equiv.swap 0 j i) + 1 : ℕ) : QOmega)) =
    Ba (m + 1) x (fun i => ((f i + 1 : ℕ) : QOmega)) := by
  have hadj : ∀ (g : Fin (m + 1) -> ℕ) (k : Fin (m + 1)) (hk : k.1 + 1 < m + 1),
      Ba (m + 1) x (fun i => ((g (Equiv.swap k ⟨k.1 + 1, hk⟩ i) + 1 : ℕ) : QOmega)) =
      Ba (m + 1) x (fun i => ((g i + 1 : ℕ) : QOmega)) := by
    intro g k hk
    let y : Fin (m + 1) -> QOmega := fun i => ((g i + 1 : ℕ) : QOmega)
    have hne : ω * y k - ω ^ 2 * y ⟨k.1 + 1, hk⟩ ≠ 0 :=
      ω_mul_nat_sub_ω_sq_mul_nat_ne_zero (g k) (g ⟨k.1 + 1, hk⟩)
    exact (mul_left_cancel₀ hne (F7 x y k hk)).symm
  rcases j with ⟨d, hd⟩
  induction d generalizing f with
  | zero =>
    have h0 : (⟨0, hd⟩ : Fin (m + 1)) = 0 := Fin.ext rfl
    simp [h0]
  | succ d ih =>
    let j' : Fin (m + 1) := ⟨d, by omega⟩
    let j1 : Fin (m + 1) := ⟨d + 1, hd⟩
    by_cases hd0 : d = 0
    . subst hd0
      have hj'0 : j' = 0 := Fin.ext rfl
      simpa [hj'0, j1] using hadj f 0 hd
    . let g1 : Fin (m + 1) -> ℕ := fun i => f (Equiv.swap j' j1 i)
      let g2 : Fin (m + 1) -> ℕ := fun i => g1 (Equiv.swap 0 j' i)
      have hcomp : (fun i => f (Equiv.swap 0 j1 i)) =
          (fun i => g2 (Equiv.swap j' j1 i)) := by
        funext i
        dsimp only [g2, g1]
        congr 1
        have h0j' : (0 : Fin (m + 1)) ≠ j' := fun h => hd0 (congrArg Fin.val h).symm
        have h0j1 : (0 : Fin (m + 1)) ≠ j1 := fun h => by
          have := congrArg Fin.val h; dsimp [j1] at this; omega
        have hj'j1 : j' ≠ j1 := fun h => by
          have := congrArg Fin.val h; dsimp [j', j1] at this; omega
        by_cases hi0 : i = 0
        . subst hi0
          simp [Equiv.swap_apply_of_ne_of_ne h0j' h0j1]
        . by_cases hij1 : i = j1
          . subst hij1
            simp [Equiv.swap_apply_of_ne_of_ne h0j' h0j1]
          . by_cases hij' : i = j'
            . subst hij'
              simp [Equiv.swap_apply_of_ne_of_ne h0j1.symm hj'j1.symm, Equiv.swap_apply_of_ne_of_ne h0j'.symm hj'j1]
            . simp [Equiv.swap_apply_of_ne_of_ne hi0 hij1, Equiv.swap_apply_of_ne_of_ne hij' hij1, Equiv.swap_apply_of_ne_of_ne hi0 hij']
      have hcomp' : (fun i => ((f (Equiv.swap 0 ⟨d + 1, hd⟩ i) + 1 : ℕ) : QOmega)) =
          (fun i => ((g2 (Equiv.swap j' j1 i) + 1 : ℕ) : QOmega)) := by
        funext i; exact congrArg (fun k => ((k + 1 : ℕ) : QOmega)) (congrFun hcomp i)
      rw [hcomp']
      calc Ba (m + 1) x (fun i => ((g2 (Equiv.swap j' j1 i) + 1 : ℕ) : QOmega))
          = Ba (m + 1) x (fun i => ((g2 i + 1 : ℕ) : QOmega)) := hadj g2 j' hd
        _ = Ba (m + 1) x (fun i => ((g1 i + 1 : ℕ) : QOmega)) := ih g1 (by omega)
        _ = Ba (m + 1) x (fun i => ((f i + 1 : ℕ) : QOmega)) := hadj f j' hd
lemma W_corner_ω_sq_ne_zero {y : QOmega} {e s : Bool}
    (h : W (ω ^ 2 * y) y false e false s ≠ 0) : e = true /\ s = true := by
  cases e <;> cases s
  . exfalso; apply h
    simp only [W]
    rw [<- mul_assoc, <- pow_succ', show 1 + 2 = 3 by rfl, ω_cube, one_mul, sub_self]
  . simp [W] at h
  . simp [W] at h
  . exact ⟨rfl, rfl⟩
lemma W_corner_ω_ne_zero {y : QOmega} {w s : Bool}
    (h : W (ω * y) y w true false s ≠ 0) : w = false /\ s = true := by
  cases w <;> cases s
  . simp [W] at h
  . exact ⟨rfl, rfl⟩
  . exfalso; apply h; simp [W]
  . simp [W] at h
lemma Cu {x y : QOmega} {e s : Bool}
    (h : W x y true e false s ≠ 0) : e = true /\ s = false := by
  cases e <;> cases s <;> simp [W] at h ⊢
lemma C6 {x y : QOmega} {e s : Bool}
    (h : W x y false e true s ≠ 0) : e = false /\ s = true := by
  cases e <;> cases s <;> simp [W] at h ⊢
lemma Bp {x y : QOmega} {w n : Bool}
    (h : W x y w true n false ≠ 0) : w = true /\ n = false := by
  cases w <;> cases n <;> simp [W] at h ⊢
lemma Bo {x y : QOmega} {w s : Bool}
    (h : W x y w false false s ≠ 0) : w = false /\ s = false := by
  cases w <;> cases s <;> simp [W] at h ⊢
lemma Cx {x y : QOmega} {w s : Bool}
    (h : W x y w true true s ≠ 0) : w = true /\ s = true := by
  cases w <;> cases s <;> simp [W] at h ⊢
lemma Bh {x y : QOmega} {e n : Bool}
    (h : W x y false e n false ≠ 0) : e = false /\ n = false := by
  cases e <;> cases n <;> simp [W] at h ⊢
lemma C4 {m : ℕ} (y : Fin (m + 1) -> QOmega) (j : Fin (2 * m)) :
    Ab y ⟨j.1 + 1, by omega⟩ = Ab (y ∘ Fin.succ) j := by
  unfold Ab
  by_cases hj : j.1 < m
  . have h1 : j.1 + 1 < m + 1 := by omega
    rw [dif_pos h1, dif_pos hj]; rfl
  . have h1 : ¬ (j.1 + 1 < m + 1) := by omega
    rw [dif_neg h1, dif_neg hj]
    simp only [Function.comp_apply]
    congr 1; ext; dsimp; omega
lemma C7 {m : ℕ} (y : Fin (m + 1) -> QOmega) :
    Ab y 0 = y 0 := by
  unfold Ab; simp
lemma Ch {m : ℕ} (y : Fin (m + 1) -> QOmega) :
    Ab y (Fin.last (2 * m + 1)) = y 0 := by
  have hrev : Fin.last (2 * m + 1) = (0 : Fin (2 * (m + 1))).rev := by
    ext; simp
  rw [hrev, Dr, C7]
def Bj (m : ℕ)
    (p : (Fin (m + 1) -> Fin (2 * (m + 1) + 1) -> Bool) ×
         (Fin (m + 2) -> Fin (2 * (m + 1)) -> Bool)) :
    (Fin m -> Fin (2 * m + 1) -> Bool) × (Fin (m + 1) -> Fin (2 * m) -> Bool) :=
  (fun i j => p.1 i.succ ⟨j.1 + 1, by omega⟩,
   fun i j => p.2 i.succ ⟨j.1 + 1, by omega⟩)
def A5 (m : ℕ) (side : Bool)
    (q : (Fin m -> Fin (2 * m + 1) -> Bool) × (Fin (m + 1) -> Fin (2 * m) -> Bool)) :
    (Fin (m + 1) -> Fin (2 * (m + 1) + 1) -> Bool) ×
    (Fin (m + 2) -> Fin (2 * (m + 1)) -> Bool) :=
  (fun i j =>
    if hi : i.1 = 0 then
      if side then decide (0 < j.1) else decide (j.1 = 2 * m + 2)
    else if hj0 : j.1 = 0 then false
    else if hjL : j.1 = 2 * m + 2 then true
    else q.1 ⟨i.1 - 1, by omega⟩ ⟨j.1 - 1, by omega⟩,
   fun i j =>
    if hi : i.1 = 0 then false
    else if hj0 : j.1 = 0 then side
    else if hjL : j.1 = 2 * m + 1 then !side
    else q.2 ⟨i.1 - 1, by omega⟩ ⟨j.1 - 1, by omega⟩)
lemma Dc (m : ℕ) (side : Bool)
    (q : (Fin m -> Fin (2 * m + 1) -> Bool) × (Fin (m + 1) -> Fin (2 * m) -> Bool)) :
    Bj m (A5 m side q) = q := by
  rcases q with ⟨h', v'⟩
  apply Prod.ext
  . funext i j
    dsimp [Bj, A5]
    split_ifs <;> first | rfl | omega
  . funext i j
    dsimp [Bj, A5]
    split_ifs <;> first | rfl | omega
lemma Ae (m : ℕ) (side : Bool) (h' v') (j : Fin (2 * (m + 1) + 1)) :
    (A5 m side (h', v')).1 0 j =
      if side then decide (0 < j.1) else decide (j.1 = 2 * m + 2) := by
  simp [A5]
lemma Bx (m : ℕ) (side : Bool) (h' v') (i : Fin m) :
    (A5 m side (h', v')).1 i.succ 0 = false := by
  simp [A5]
lemma Bw (m : ℕ) (side : Bool) (h' v') (i : Fin m) :
    (A5 m side (h', v')).1 i.succ (Fin.last (2 * (m + 1))) = true := by
  dsimp [A5]
  split_ifs <;> first | rfl | omega
lemma Ap (m : ℕ) (side : Bool) (h' v') (i : Fin m)
    (j : Fin (2 * m + 1)) :
    (A5 m side (h', v')).1 i.succ ⟨j.1 + 1, by omega⟩ = h' i j := by
  dsimp [A5]
  split_ifs <;> first | rfl | (have := j.2; omega)
lemma B7 (m : ℕ) (side : Bool) (h' v') (j : Fin (2 * (m + 1))) :
    (A5 m side (h', v')).2 0 j = false := by
  simp [A5]
lemma As (m : ℕ) (side : Bool) (h' v') (i : Fin (m + 1)) :
    (A5 m side (h', v')).2 i.succ 0 = side := by
  simp [A5]
lemma Ar (m : ℕ) (side : Bool) (h' v') (i : Fin (m + 1)) :
    (A5 m side (h', v')).2 i.succ (Fin.last (2 * m + 1)) = !side := by
  dsimp [A5]
  split_ifs <;> first | rfl | omega
lemma Ak (m : ℕ) (side : Bool) (h' v') (i : Fin (m + 1))
    (j : Fin (2 * m)) :
    (A5 m side (h', v')).2 i.succ ⟨j.1 + 1, by omega⟩ = v' i j := by
  dsimp [A5]
  split_ifs <;> first | rfl | (have := j.2; omega)
lemma Eh {m : ℕ} (y : Fin m -> QOmega) (f : QOmega -> QOmega) :
    (∏ j : Fin (2 * m), f (Ab y j)) = (∏ k : Fin m, f (y k)) ^ 2 := by
  have hsplit : (∏ j : Fin (2 * m), f (Ab y j)) =
      (∏ j ∈ Finset.univ.filter (fun j : Fin (2 * m) => j.1 < m), f (Ab y j)) * (∏ j ∈ Finset.univ.filter (fun j : Fin (2 * m) => ¬ (j.1 < m)), f (Ab y j)) :=
    (Finset.prod_filter_mul_prod_filter_not Finset.univ (fun j : Fin (2 * m) => j.1 < m) _).symm
  rw [hsplit, sq]
  congr 1
  . refine Finset.prod_bij (fun j hj => ⟨j.1, (Finset.mem_filter.mp hj).2⟩) ?_ ?_ ?_ ?_
    . intro _ _; exact Finset.mem_univ _
    . intro a _ b _ hab; exact Fin.ext (by simpa using congrArg Fin.val hab)
    . intro k _; exact ⟨⟨k.1, by omega⟩, by simp [k.2], by ext; rfl⟩
    . intro j hj; unfold Ab; rw [dif_pos (Finset.mem_filter.mp hj).2]
  . refine Finset.prod_bij (fun j hj => ⟨2 * m - 1 - j.1, by
        have := (Finset.mem_filter.mp hj).2; omega⟩) ?_ ?_ ?_ ?_
    . intro _ _; exact Finset.mem_univ _
    . intro a ha b hb hab
      have h1 := (Finset.mem_filter.mp ha).2
      have h2 := (Finset.mem_filter.mp hb).2
      have hv := congrArg Fin.val hab; dsimp at hv
      exact Fin.ext (by omega)
    . intro k _; exact ⟨⟨2 * m - 1 - k.1, by omega⟩, by simp; omega, by ext; dsimp; omega⟩
    . intro j hj; unfold Ab; rw [dif_neg (Finset.mem_filter.mp hj).2]
lemma Cs {n : ℕ} (f : Fin (n + 2) -> QOmega) :
    (∏ j : Fin (n + 2), f j) =
      f 0 * f (Fin.last (n + 1)) * ∏ j : Fin n, f ⟨j.1 + 1, by omega⟩ := by
  rw [Fin.prod_univ_succ, Fin.prod_univ_castSucc]
  have hl : (Fin.last n).succ = Fin.last (n + 1) := rfl
  have hmid : (∏ j : Fin n, f j.castSucc.succ) = ∏ j : Fin n, f ⟨j.1 + 1, by omega⟩ := by
    refine Finset.prod_congr rfl fun j _ => ?_; rfl
  rw [hl, hmid]; ring
lemma Cb {m : ℕ} (f : Fin (2 * (m + 1)) -> QOmega) :
    (∏ j : Fin (2 * (m + 1)), f j) =
      f 0 * f (Fin.last (2 * m + 1)) * ∏ j : Fin (2 * m), f ⟨j.1 + 1, by omega⟩ :=
  Cs (n := 2 * m) f
lemma D7 (m : ℕ) (side : Bool)
    (h' : Fin m -> Fin (2 * m + 1) -> Bool) (v' : Fin (m + 1) -> Fin (2 * m) -> Bool)
    (hB' : Bf h' v') :
    Bf (A5 m side (h', v')).1 (A5 m side (h', v')).2 := by
  refine ⟨?_, ?_, ?_⟩
  . intro i
    refine Fin.cases ?_ (fun i' => ?_) i
    . constructor
      . rw [Ae]; cases side <;> simp
      . rw [Ae]; cases side <;> simp [Fin.last]; omega
    . exact ⟨Bx m side h' v' i',
             Bw m side h' v' i'⟩
  . intro j; exact B7 m side h' v' j
  . intro j
    have hlast : Fin.last (m + 1) = (Fin.last m).succ := rfl
    rw [hlast]
    by_cases hj0 : j.1 = 0
    . have hj : j = 0 := Fin.ext hj0
      have hrev : j.rev = Fin.last (2 * m + 1) := by ext; simp [hj]
      rw [hrev, hj, Ar, As]
    . by_cases hjL : j.1 = 2 * m + 1
      . have hj : j = Fin.last (2 * m + 1) := Fin.ext hjL
        have hrev : j.rev = 0 := by ext; simp [hj]
        rw [hrev, hj, As, Ar, Bool.not_not]
      . let k : Fin (2 * m) := ⟨j.1 - 1, by omega⟩
        have hj : j = ⟨k.1 + 1, by omega⟩ := by ext; dsimp [k]; omega
        have hrev : j.rev = ⟨k.rev.1 + 1, by omega⟩ := by ext; simp [Fin.val_rev, k]; omega
        have h1 : (A5 m side (h', v')).2 (Fin.last m).succ j = v' (Fin.last m) k := by
          rw [hj, Ak]
        have h2 : (A5 m side (h', v')).2 (Fin.last m).succ j.rev =
            v' (Fin.last m) k.rev := by
          rw [hrev, Ak]
        rw [h1, h2]
        exact hB'.2.2 k
lemma C5 (m : ℕ) (side : Bool)
    (x y : Fin (m + 1) -> QOmega)
    (h' : Fin m -> Fin (2 * m + 1) -> Bool) (v' : Fin (m + 1) -> Fin (2 * m) -> Bool)
    (hB' : ¬ Bf h' v') :
    Aj x y (A5 m side (h', v')).1 (A5 m side (h', v')).2 = 0 := by
  let p := A5 m side (h', v')
  show Aj x y p.1 p.2 = 0
  unfold Aj
  by_cases hB : Bf p.1 p.2
  . rw [if_pos hB]
    by_cases hH : ∀ i : Fin m, h' i 0 = false /\ h' i (Fin.last (2 * m)) = true
    . by_cases hV0 : ∀ j : Fin (2 * m), v' 0 j = false
      . exfalso; apply hB'
        refine ⟨hH, hV0, fun k => ?_⟩
        have hseam := hB.2.2 ⟨k.1 + 1, by omega⟩
        have hlast : Fin.last (m + 1) = (Fin.last m).succ := rfl
        have hrev : (⟨k.1 + 1, by omega⟩ : Fin (2 * (m + 1))).rev = ⟨k.rev.1 + 1, by omega⟩ := by
          ext; simp [Fin.val_rev]; omega
        rw [hlast, hrev, Ak, Ak] at hseam
        exact hseam
      . push Not at hV0
        rcases hV0 with ⟨j0, hj0⟩
        have hv1 : v' 0 j0 = true := by cases hv : v' 0 j0 <;> simp [hv] at hj0 ⊢
        refine Finset.prod_eq_zero (Finset.mem_univ (0 : Fin (m + 1))) ?_
        refine Finset.prod_eq_zero (Finset.mem_univ (⟨j0.1 + 1, by omega⟩ : Fin (2 * (m + 1)))) ?_
        have hcs : (0 : Fin (m + 1)).castSucc = 0 := Fin.castSucc_zero
        have hsc : (0 : Fin (m + 1)).succ = (0 : Fin (m + 1)).succ := rfl
        rw [hcs, Ae, Ae, B7, Ak, hv1]
        have hj1 : ¬ (j0.1 = 2 * m + 1) := by omega
        have hj2 : ¬ (j0.1 = 2 * m) := by omega
        cases side <;> simp [hj1, hj2, W]
    . push Not at hH
      rcases hH with ⟨i0, hi0⟩
      by_cases h0 : h' i0 0 = false
      . have hL : h' i0 (Fin.last (2 * m)) = false := by
          cases hval : h' i0 (Fin.last (2 * m)) <;> simp [h0, hval] at hi0 ⊢
        refine Finset.prod_eq_zero (Finset.mem_univ i0.succ) ?_
        refine Finset.prod_eq_zero (Finset.mem_univ (Fin.last (2 * m + 1))) ?_
        have hlc : (Fin.last (2 * m + 1) : Fin (2 * (m + 1))).castSucc =
            ⟨(Fin.last (2 * m)).1 + 1, by omega⟩ := by ext; simp
        have hls : (Fin.last (2 * m + 1) : Fin (2 * (m + 1))).succ = Fin.last (2 * (m + 1)) := by
          ext; simp; omega
        have hics : i0.succ.castSucc = i0.castSucc.succ := rfl
        rw [hlc, hls, hics, Ap, Bw, Ar, Ar, hL]
        cases side <;> simp [W]
      . have h0t : h' i0 0 = true := by cases hval : h' i0 0 <;> simp [hval] at h0 ⊢
        refine Finset.prod_eq_zero (Finset.mem_univ i0.succ) ?_
        refine Finset.prod_eq_zero (Finset.mem_univ (0 : Fin (2 * (m + 1)))) ?_
        have h0c : (0 : Fin (2 * (m + 1))).castSucc = 0 := Fin.castSucc_zero
        have h0s : (0 : Fin (2 * (m + 1))).succ = ⟨(0 : Fin (2 * m + 1)).1 + 1, by omega⟩ := by
          ext; simp
        have hics : i0.succ.castSucc = i0.castSucc.succ := rfl
        rw [h0c, h0s, hics, Bx, Ap, As, As, h0t]
        cases side <;> simp [W]
  . rw [if_neg hB]
lemma ZEven_freeze_ω_sq {m : ℕ} (x y : Fin (m + 1) -> QOmega)
    (hx0 : x 0 = ω ^ 2 * y 0) :
    Ba (m + 1) x y =
      ((ω - 1) * x 0 * (ω * y 0 - x 0) * (∏ j : Fin m, (ω * y j.succ - x 0) ^ 2) * (∏ i : Fin m, (ω * y 0 - x i.succ) ^ 2)) * Ba m (x ∘ Fin.succ) (y ∘ Fin.succ) := by
  unfold Ba
  rw [<- Fintype.sum_prod_type', <- Fintype.sum_prod_type']
  refine Bd
    (fun p => Aj x y p.1 p.2)
    (fun q => Aj (x ∘ Fin.succ) (y ∘ Fin.succ) q.1 q.2)
    _ (A5 m true) (Bj m)
    (Dc m true) ?_ ?_
  . rintro ⟨h, v⟩ hne
    have hbdry : Bf h v := by
      by_contra hb; exact hne (by simp [Aj, hb])
    have hW_ne : ∀ (i : Fin (m + 1)) (j : Fin (2 * (m + 1))),
        W (x i) (Ab y j) (h i j.castSucc) (h i j.succ) (v i.castSucc j) (v i.succ j) ≠ 0 := by
      intro i j h0
      apply hne
      simp only [Aj, hbdry, ↓reduceIte]
      exact Finset.prod_eq_zero (Finset.mem_univ i)
        (Finset.prod_eq_zero (Finset.mem_univ j) h0)
    have hcorner : h 0 ⟨1, by omega⟩ = true /\ v ⟨1, by omega⟩ ⟨0, by omega⟩ = true := by
      have hw := hW_ne 0 0
      rw [Fin.castSucc_zero, Fin.castSucc_zero, hx0, C7, (hbdry.1 0).1, hbdry.2.1 0] at hw
      exact W_corner_ω_sq_ne_zero hw
    have hrow0 : ∀ (j : ℕ) (hj : j < 2 * m + 2),
        0 < j -> h 0 ⟨j + 1, by omega⟩ = true /\ v ⟨1, by omega⟩ ⟨j, hj⟩ = false := by
      intro j
      induction j with
      | zero => intro _ h0; omega
      | succ j ih =>
        intro hj _
        have hprev : h 0 ⟨j + 1, by omega⟩ = true := by
          cases j with
          | zero => exact hcorner.1
          | succ j' => exact (ih (by omega) (by omega)).1
        have hw := hW_ne 0 ⟨j + 1, hj⟩
        have hcs : (⟨j + 1, hj⟩ : Fin (2 * (m + 1))).castSucc = ⟨j + 1, by omega⟩ := rfl
        have hsc : (⟨j + 1, hj⟩ : Fin (2 * (m + 1))).succ = ⟨j + 2, by omega⟩ := rfl
        rw [Fin.castSucc_zero, hcs, hsc, hprev, hbdry.2.1 ⟨j + 1, hj⟩] at hw
        exact Cu hw
    have hcol0 : ∀ (i : ℕ) (hi : i < m + 1),
        0 < i -> h ⟨i, hi⟩ ⟨1, by omega⟩ = false /\ v ⟨i + 1, by omega⟩ ⟨0, by omega⟩ = true := by
      intro i
      induction i with
      | zero => intro _ h0; omega
      | succ i ih =>
        intro hi _
        have hprev : v ⟨i + 1, by omega⟩ ⟨0, by omega⟩ = true := by
          cases i with
          | zero => exact hcorner.2
          | succ i' => exact (ih (by omega) (by omega)).2
        have hw := hW_ne ⟨i + 1, hi⟩ ⟨0, by omega⟩
        have h0c : (⟨0, by omega⟩ : Fin (2 * (m + 1))).castSucc = 0 := rfl
        have h0s : (⟨0, by omega⟩ : Fin (2 * (m + 1))).succ = ⟨1, by omega⟩ := rfl
        have hic : (⟨i + 1, hi⟩ : Fin (m + 1)).castSucc = ⟨i + 1, by omega⟩ := rfl
        have his : (⟨i + 1, hi⟩ : Fin (m + 1)).succ = ⟨i + 2, by omega⟩ := rfl
        rw [h0c, h0s, hic, his, (hbdry.1 ⟨i + 1, hi⟩).1, hprev] at hw
        exact C6 hw
    have hbotR : v (Fin.last (m + 1)) (Fin.last (2 * m + 1)) = false := by
      have hrev0 : (⟨0, by omega⟩ : Fin (2 * (m + 1))).rev = Fin.last (2 * m + 1) := by
        ext; simp [Fin.val_rev]
      rw [<- hrev0, hbdry.2.2 ⟨0, by omega⟩]
      have hbotL : v (Fin.last (m + 1)) ⟨0, by omega⟩ = true := by
        cases m with
        | zero => exact hcorner.2
        | succ m' => exact (hcol0 (m' + 1) (by omega) (by omega)).2
      rw [hbotL]; rfl
    have hcolR : ∀ (d : ℕ) (hd : d < m),
        h ⟨m - d, by omega⟩ ⟨2 * m + 1, by omega⟩ = true ∧
        v ⟨m - d, by omega⟩ (Fin.last (2 * m + 1)) = false := by
      intro d
      induction d with
      | zero =>
        intro hd
        have hw := hW_ne ⟨m, by omega⟩ (Fin.last (2 * m + 1))
        have hlc : (Fin.last (2 * m + 1) : Fin (2 * (m + 1))).castSucc = ⟨2 * m + 1, by omega⟩ := by
          ext; simp
        have hls : (Fin.last (2 * m + 1) : Fin (2 * (m + 1))).succ = Fin.last (2 * (m + 1)) := by
          ext; simp; omega
        have his : (⟨m, by omega⟩ : Fin (m + 1)).succ = Fin.last (m + 1) := by ext; simp
        rw [hlc, hls, his, (hbdry.1 ⟨m, by omega⟩).2, hbotR] at hw
        exact Bp hw
      | succ d ih =>
        intro hd
        have hprev : v ⟨m - d, by omega⟩ (Fin.last (2 * m + 1)) = false := (ih (by omega)).2
        have hw := hW_ne ⟨m - (d + 1), by omega⟩ (Fin.last (2 * m + 1))
        have hlc : (Fin.last (2 * m + 1) : Fin (2 * (m + 1))).castSucc = ⟨2 * m + 1, by omega⟩ := by
          ext; simp
        have hls : (Fin.last (2 * m + 1) : Fin (2 * (m + 1))).succ = Fin.last (2 * (m + 1)) := by
          ext; simp; omega
        have his : (⟨m - (d + 1), by omega⟩ : Fin (m + 1)).succ = ⟨m - d, by omega⟩ := by
          ext; simp; omega
        rw [hlc, hls, his, (hbdry.1 ⟨m - (d + 1), by omega⟩).2, hprev] at hw
        exact Bp hw
    apply Prod.ext
    . funext i j
      dsimp [A5, Bj]
      by_cases hi : i.1 = 0
      . rw [dif_pos hi]
        have hi0 : i = 0 := Fin.ext hi; rw [hi0]
        by_cases hj0 : j.1 = 0
        . have hj' : j = 0 := Fin.ext hj0; rw [hj', (hbdry.1 0).1]; simp
        . simp only [show 0 < j.1 by omega, decide_true]
          by_cases hj1 : j.1 = 1
          . have hj' : j = ⟨1, by omega⟩ := Fin.ext hj1; rw [hj', hcorner.1]
          . have hj' : j = ⟨(j.1 - 1) + 1, by omega⟩ := Fin.ext (by dsimp; omega)
            rw [hj']; exact (hrow0 (j.1 - 1) (by omega) (by omega)).1.symm
      . rw [dif_neg hi]
        by_cases hj0 : j.1 = 0
        . rw [dif_pos hj0]
          have hj' : j = 0 := Fin.ext hj0; rw [hj', (hbdry.1 i).1]
        . rw [dif_neg hj0]
          by_cases hjL : j.1 = 2 * m + 2
          . rw [dif_pos hjL]
            have hj' : j = Fin.last (2 * (m + 1)) := Fin.ext (by simp; omega)
            rw [hj', (hbdry.1 i).2]
          . rw [dif_neg hjL]
            congr 1 <;> (ext; dsimp; omega)
    . funext i j
      dsimp [A5, Bj]
      by_cases hi : i.1 = 0
      . rw [if_pos hi]
        have hi0 : i = 0 := Fin.ext hi; rw [hi0, hbdry.2.1 j]
      . rw [if_neg hi]
        by_cases hj0 : j.1 = 0
        . rw [dif_pos hj0]
          have hj' : j = ⟨0, by omega⟩ := Fin.ext hj0; rw [hj']
          by_cases hi1 : i.1 = 1
          . have hi' : i = ⟨1, by omega⟩ := Fin.ext hi1; rw [hi', hcorner.2]
          . have hi' : i = ⟨(i.1 - 1) + 1, by omega⟩ := Fin.ext (by dsimp; omega)
            rw [hi']; exact (hcol0 (i.1 - 1) (by omega) (by omega)).2.symm
        . rw [dif_neg hj0]
          by_cases hjL : j.1 = 2 * m + 1
          . rw [dif_pos hjL]
            have hj' : j = Fin.last (2 * m + 1) := Fin.ext hjL; rw [hj']
            by_cases hi1 : i.1 = 1
            . have hi' : i = ⟨1, by omega⟩ := Fin.ext hi1
              have h0 := (hrow0 (2 * m + 1) (by omega) (by omega)).2
              simpa [hi', Fin.last] using h0.symm
            . by_cases hiL : i.1 = m + 1
              . have hi' : i = Fin.last (m + 1) := Fin.ext hiL; rw [hi', hbotR]; rfl
              . have hi' : i = ⟨m - (m - i.1), by omega⟩ := Fin.ext (by dsimp; omega)
                rw [hi']; exact (hcolR (m - i.1) (by omega)).2.symm
          . rw [dif_neg hjL]
            congr 1 <;> (ext; dsimp; omega)
  . rintro ⟨h', v'⟩
    by_cases hB' : Bf h' v'
    . have hB := D7 m true h' v' hB'
      simp only [Aj, hB, hB', ↓reduceIte]
      rw [Fin.prod_univ_succ]
      have hrow0 : (∏ j : Fin (2 * (m + 1)),
          W (x 0) (Ab y j)
            ((A5 m true (h', v')).1 0 j.castSucc)
            ((A5 m true (h', v')).1 0 j.succ)
            ((A5 m true (h', v')).2 (0 : Fin (m + 1)).castSucc j)
            ((A5 m true (h', v')).2 (0 : Fin (m + 1)).succ j)) =
          (ω - 1) * x 0 * (ω * y 0 - x 0) * ∏ j : Fin m, (ω * y j.succ - x 0) ^ 2 := by
        rw [Cb]
        have h0 : W (x 0) (Ab y 0)
            ((A5 m true (h', v')).1 0 (0 : Fin (2 * (m + 1))).castSucc)
            ((A5 m true (h', v')).1 0 (0 : Fin (2 * (m + 1))).succ)
            ((A5 m true (h', v')).2 (0 : Fin (m + 1)).castSucc 0)
            ((A5 m true (h', v')).2 (0 : Fin (m + 1)).succ 0) = (ω - 1) * x 0 := by
          rw [Fin.castSucc_zero, Fin.castSucc_zero, C7, Ae, Ae, B7, As]
          simp [Nat.mod_eq_of_lt (show 1 < 2 * (m + 1) + 1 by omega), W]
        have hL : W (x 0) (Ab y (Fin.last (2 * m + 1)))
            ((A5 m true (h', v')).1 0 (Fin.last (2 * m + 1)).castSucc)
            ((A5 m true (h', v')).1 0 (Fin.last (2 * m + 1)).succ)
            ((A5 m true (h', v')).2 (0 : Fin (m + 1)).castSucc (Fin.last (2 * m + 1)))
            ((A5 m true (h', v')).2 (0 : Fin (m + 1)).succ (Fin.last (2 * m + 1))) =
            ω * y 0 - x 0 := by
          rw [Fin.castSucc_zero, Ch, Ae, Ae, B7, Ar]
          simp [W]
        have hM : (∏ j : Fin (2 * m),
            W (x 0) (Ab y ⟨j.1 + 1, by omega⟩)
              ((A5 m true (h', v')).1 0 (⟨j.1 + 1, by omega⟩ : Fin (2 * (m + 1))).castSucc)
              ((A5 m true (h', v')).1 0 (⟨j.1 + 1, by omega⟩ : Fin (2 * (m + 1))).succ)
              ((A5 m true (h', v')).2 (0 : Fin (m + 1)).castSucc ⟨j.1 + 1, by omega⟩)
              ((A5 m true (h', v')).2 (0 : Fin (m + 1)).succ ⟨j.1 + 1, by omega⟩)) =
            ∏ j : Fin m, (ω * y j.succ - x 0) ^ 2 := by
          have hterm : ∀ j : Fin (2 * m),
              W (x 0) (Ab y ⟨j.1 + 1, by omega⟩)
                ((A5 m true (h', v')).1 0 (⟨j.1 + 1, by omega⟩ : Fin (2 * (m + 1))).castSucc)
                ((A5 m true (h', v')).1 0 (⟨j.1 + 1, by omega⟩ : Fin (2 * (m + 1))).succ)
                ((A5 m true (h', v')).2 (0 : Fin (m + 1)).castSucc ⟨j.1 + 1, by omega⟩)
                ((A5 m true (h', v')).2 (0 : Fin (m + 1)).succ ⟨j.1 + 1, by omega⟩) =
              ω * Ab (y ∘ Fin.succ) j - x 0 := by
            intro j
            rw [Fin.castSucc_zero, C4, Ae, Ae, B7, Ak, hB'.2.1 j]
            simp [W]
          simp_rw [hterm]
          rw [Eh (y ∘ Fin.succ) (fun t => ω * t - x 0), <- Finset.prod_pow]
          rfl
        rw [h0, hL, hM]
      have hrows : (∏ i : Fin m, ∏ j : Fin (2 * (m + 1)),
          W (x i.succ) (Ab y j)
            ((A5 m true (h', v')).1 i.succ j.castSucc)
            ((A5 m true (h', v')).1 i.succ j.succ)
            ((A5 m true (h', v')).2 i.succ.castSucc j)
            ((A5 m true (h', v')).2 i.succ.succ j)) =
          (∏ i : Fin m, (ω * y 0 - x i.succ) ^ 2) * (∏ i : Fin m, ∏ j : Fin (2 * m),
            W ((x ∘ Fin.succ) i) (Ab (y ∘ Fin.succ) j)
              (h' i j.castSucc) (h' i j.succ) (v' i.castSucc j) (v' i.succ j)) := by
        rw [<- Finset.prod_mul_distrib]
        refine Finset.prod_congr rfl fun i _ => ?_
        rw [Cb]
        have hics : i.succ.castSucc = i.castSucc.succ := rfl
        have h0c : (0 : Fin (2 * (m + 1))).castSucc = 0 := Fin.castSucc_zero
        have h0s : (0 : Fin (2 * (m + 1))).succ = ⟨(0 : Fin (2 * m + 1)).1 + 1, by omega⟩ := by
          ext; simp
        have hlc : (Fin.last (2 * m + 1) : Fin (2 * (m + 1))).castSucc =
            ⟨(Fin.last (2 * m)).1 + 1, by omega⟩ := by ext; simp
        have hls : (Fin.last (2 * m + 1) : Fin (2 * (m + 1))).succ = Fin.last (2 * (m + 1)) := by
          ext; simp; omega
        have hL : W (x i.succ) (Ab y 0)
            ((A5 m true (h', v')).1 i.succ (0 : Fin (2 * (m + 1))).castSucc)
            ((A5 m true (h', v')).1 i.succ (0 : Fin (2 * (m + 1))).succ)
            ((A5 m true (h', v')).2 i.succ.castSucc 0)
            ((A5 m true (h', v')).2 i.succ.succ 0) = ω * y 0 - x i.succ := by
          rw [C7, h0c, h0s, hics, Bx, Ap, As, As, (hB'.1 i).1]
          simp [W]
        have hR : W (x i.succ) (Ab y (Fin.last (2 * m + 1)))
            ((A5 m true (h', v')).1 i.succ (Fin.last (2 * m + 1)).castSucc)
            ((A5 m true (h', v')).1 i.succ (Fin.last (2 * m + 1)).succ)
            ((A5 m true (h', v')).2 i.succ.castSucc (Fin.last (2 * m + 1)))
            ((A5 m true (h', v')).2 i.succ.succ (Fin.last (2 * m + 1))) =
            ω * y 0 - x i.succ := by
          rw [Ch, hlc, hls, hics, Ap, Bw, Ar, Ar, (hB'.1 i).2]
          simp [W]
        have hM : (∏ j : Fin (2 * m),
            W (x i.succ) (Ab y ⟨j.1 + 1, by omega⟩)
              ((A5 m true (h', v')).1 i.succ (⟨j.1 + 1, by omega⟩ : Fin (2 * (m + 1))).castSucc)
              ((A5 m true (h', v')).1 i.succ (⟨j.1 + 1, by omega⟩ : Fin (2 * (m + 1))).succ)
              ((A5 m true (h', v')).2 i.succ.castSucc ⟨j.1 + 1, by omega⟩)
              ((A5 m true (h', v')).2 i.succ.succ ⟨j.1 + 1, by omega⟩)) =
            ∏ j : Fin (2 * m),
              W ((x ∘ Fin.succ) i) (Ab (y ∘ Fin.succ) j)
                (h' i j.castSucc) (h' i j.succ) (v' i.castSucc j) (v' i.succ j) := by
          refine Finset.prod_congr rfl fun j _ => ?_
          have h1 : (⟨j.1 + 1, by omega⟩ : Fin (2 * (m + 1))).castSucc =
              ⟨j.castSucc.1 + 1, by omega⟩ := rfl
          have h2 : (⟨j.1 + 1, by omega⟩ : Fin (2 * (m + 1))).succ =
              ⟨j.succ.1 + 1, by omega⟩ := rfl
          rw [C4, h1, h2, hics, Ap, Ap, Ak, Ak]
          rfl
        rw [hL, hR, hM]; ring
      rw [hrow0, hrows]; ring
    . rw [C5 m true x y h' v' hB']
      simp [Aj, hB']
lemma ZEven_freeze_ω {m : ℕ} (x y : Fin (m + 1) -> QOmega)
    (hx0 : x 0 = ω * y 0) :
    Ba (m + 1) x y =
      ((ω - 1) * x 0 * (ω * x 0 - y 0) * (∏ j : Fin m, (ω * x 0 - y j.succ) ^ 2) * (∏ i : Fin m, (ω * x i.succ - y 0) ^ 2)) * Ba m (x ∘ Fin.succ) (y ∘ Fin.succ) := by
  unfold Ba
  rw [<- Fintype.sum_prod_type', <- Fintype.sum_prod_type']
  refine Bd
    (fun p => Aj x y p.1 p.2)
    (fun q => Aj (x ∘ Fin.succ) (y ∘ Fin.succ) q.1 q.2)
    _ (A5 m false) (Bj m)
    (Dc m false) ?_ ?_
  . rintro ⟨h, v⟩ hne
    have hbdry : Bf h v := by
      by_contra hb; exact hne (by simp [Aj, hb])
    have hW_ne : ∀ (i : Fin (m + 1)) (j : Fin (2 * (m + 1))),
        W (x i) (Ab y j) (h i j.castSucc) (h i j.succ) (v i.castSucc j) (v i.succ j) ≠ 0 := by
      intro i j h0
      apply hne
      simp only [Aj, hbdry, ↓reduceIte]
      exact Finset.prod_eq_zero (Finset.mem_univ i)
        (Finset.prod_eq_zero (Finset.mem_univ j) h0)
    have hcorner : h 0 ⟨2 * m + 1, by omega⟩ = false ∧
        v ⟨1, by omega⟩ (Fin.last (2 * m + 1)) = true := by
      have hw := hW_ne 0 (Fin.last (2 * m + 1))
      have hlc : (Fin.last (2 * m + 1) : Fin (2 * (m + 1))).castSucc = ⟨2 * m + 1, by omega⟩ := by
        ext; simp
      have hls : (Fin.last (2 * m + 1) : Fin (2 * (m + 1))).succ = Fin.last (2 * (m + 1)) := by
        ext; simp; omega
      rw [Fin.castSucc_zero, hx0, Ch, hlc, hls, (hbdry.1 0).2, hbdry.2.1 (Fin.last (2 * m + 1))] at hw
      exact W_corner_ω_ne_zero hw
    have hrow0 : ∀ (d : ℕ) (hd : d <= 2 * m),
        h 0 ⟨2 * m - d, by omega⟩ = false ∧
        v ⟨1, by omega⟩ ⟨2 * m - d, by omega⟩ = false := by
      intro d
      induction d with
      | zero =>
        intro hd
        have hw := hW_ne 0 ⟨2 * m, by omega⟩
        have hcs : (⟨2 * m, by omega⟩ : Fin (2 * (m + 1))).castSucc = ⟨2 * m, by omega⟩ := rfl
        have hsc : (⟨2 * m, by omega⟩ : Fin (2 * (m + 1))).succ = ⟨2 * m + 1, by omega⟩ := rfl
        rw [Fin.castSucc_zero, hcs, hsc, hcorner.1, hbdry.2.1 ⟨2 * m, by omega⟩] at hw
        exact Bo hw
      | succ d ih =>
        intro hd
        have hprev : h 0 ⟨2 * m - d, by omega⟩ = false := (ih (by omega)).1
        have hw := hW_ne 0 ⟨2 * m - (d + 1), by omega⟩
        have hcs : (⟨2 * m - (d + 1), by omega⟩ : Fin (2 * (m + 1))).castSucc =
            ⟨2 * m - (d + 1), by omega⟩ := rfl
        have hsc : (⟨2 * m - (d + 1), by omega⟩ : Fin (2 * (m + 1))).succ =
            ⟨2 * m - d, by omega⟩ := by ext; simp; omega
        rw [Fin.castSucc_zero, hcs, hsc, hprev, hbdry.2.1 ⟨2 * m - (d + 1), by omega⟩] at hw
        exact Bo hw
    have hcolR : ∀ (i : ℕ) (hi : i < m + 1),
        0 < i -> h ⟨i, hi⟩ ⟨2 * m + 1, by omega⟩ = true ∧
          v ⟨i + 1, by omega⟩ (Fin.last (2 * m + 1)) = true := by
      intro i
      induction i with
      | zero => intro _ h0; omega
      | succ i ih =>
        intro hi _
        have hprev : v ⟨i + 1, by omega⟩ (Fin.last (2 * m + 1)) = true := by
          cases i with
          | zero => exact hcorner.2
          | succ i' => exact (ih (by omega) (by omega)).2
        have hw := hW_ne ⟨i + 1, hi⟩ (Fin.last (2 * m + 1))
        have hlc : (Fin.last (2 * m + 1) : Fin (2 * (m + 1))).castSucc = ⟨2 * m + 1, by omega⟩ := by
          ext; simp
        have hls : (Fin.last (2 * m + 1) : Fin (2 * (m + 1))).succ = Fin.last (2 * (m + 1)) := by
          ext; simp; omega
        have hic : (⟨i + 1, hi⟩ : Fin (m + 1)).castSucc = ⟨i + 1, by omega⟩ := rfl
        have his : (⟨i + 1, hi⟩ : Fin (m + 1)).succ = ⟨i + 2, by omega⟩ := rfl
        rw [hlc, hls, hic, his, (hbdry.1 ⟨i + 1, hi⟩).2, hprev] at hw
        exact Cx hw
    have hbotL : v (Fin.last (m + 1)) ⟨0, by omega⟩ = false := by
      have hrev : (Fin.last (2 * m + 1) : Fin (2 * (m + 1))).rev = ⟨0, by omega⟩ := by
        ext; simp [Fin.val_rev]
      rw [<- hrev, hbdry.2.2 (Fin.last (2 * m + 1))]
      have hbotR : v (Fin.last (m + 1)) (Fin.last (2 * m + 1)) = true := by
        cases m with
        | zero => exact hcorner.2
        | succ m' => exact (hcolR (m' + 1) (by omega) (by omega)).2
      rw [hbotR]; rfl
    have hcolL : ∀ (d : ℕ) (hd : d < m),
        h ⟨m - d, by omega⟩ ⟨1, by omega⟩ = false ∧
        v ⟨m - d, by omega⟩ ⟨0, by omega⟩ = false := by
      intro d
      induction d with
      | zero =>
        intro hd
        have hw := hW_ne ⟨m, by omega⟩ ⟨0, by omega⟩
        have h0c : (⟨0, by omega⟩ : Fin (2 * (m + 1))).castSucc = 0 := rfl
        have h0s : (⟨0, by omega⟩ : Fin (2 * (m + 1))).succ = ⟨1, by omega⟩ := rfl
        have his : (⟨m, by omega⟩ : Fin (m + 1)).succ = Fin.last (m + 1) := by ext; simp
        rw [h0c, h0s, his, (hbdry.1 ⟨m, by omega⟩).1, hbotL] at hw
        exact Bh hw
      | succ d ih =>
        intro hd
        have hprev : v ⟨m - d, by omega⟩ ⟨0, by omega⟩ = false := (ih (by omega)).2
        have hw := hW_ne ⟨m - (d + 1), by omega⟩ ⟨0, by omega⟩
        have h0c : (⟨0, by omega⟩ : Fin (2 * (m + 1))).castSucc = 0 := rfl
        have h0s : (⟨0, by omega⟩ : Fin (2 * (m + 1))).succ = ⟨1, by omega⟩ := rfl
        have his : (⟨m - (d + 1), by omega⟩ : Fin (m + 1)).succ = ⟨m - d, by omega⟩ := by
          ext; simp; omega
        rw [h0c, h0s, his, (hbdry.1 ⟨m - (d + 1), by omega⟩).1, hprev] at hw
        exact Bh hw
    apply Prod.ext
    . funext i j
      dsimp [A5, Bj]
      by_cases hi : i.1 = 0
      . rw [dif_pos hi]
        have hi0 : i = 0 := Fin.ext hi; rw [hi0]
        by_cases hjL : j.1 = 2 * m + 2
        . simp only [hjL, decide_true]
          have hj' : j = Fin.last (2 * (m + 1)) := Fin.ext (by simp; omega)
          rw [hj', (hbdry.1 0).2]
        . simp only [hjL, decide_false]
          by_cases hj1 : j.1 = 2 * m + 1
          . have hj' : j = ⟨2 * m + 1, by omega⟩ := Fin.ext hj1; rw [hj', hcorner.1]
          . have hj' : j = ⟨2 * m - (2 * m - j.1), by omega⟩ := Fin.ext (by dsimp; omega)
            rw [hj']; exact (hrow0 (2 * m - j.1) (by omega)).1.symm
      . rw [dif_neg hi]
        by_cases hj0 : j.1 = 0
        . rw [dif_pos hj0]
          have hj' : j = 0 := Fin.ext hj0; rw [hj', (hbdry.1 i).1]
        . rw [dif_neg hj0]
          by_cases hjL : j.1 = 2 * m + 2
          . rw [dif_pos hjL]
            have hj' : j = Fin.last (2 * (m + 1)) := Fin.ext (by simp; omega)
            rw [hj', (hbdry.1 i).2]
          . rw [dif_neg hjL]
            congr 1 <;> (ext; dsimp; omega)
    . funext i j
      dsimp [A5, Bj]
      by_cases hi : i.1 = 0
      . rw [if_pos hi]
        have hi0 : i = 0 := Fin.ext hi; rw [hi0, hbdry.2.1 j]
      . rw [if_neg hi]
        by_cases hj0 : j.1 = 0
        . rw [dif_pos hj0]
          have hj' : j = ⟨0, by omega⟩ := Fin.ext hj0; rw [hj']
          by_cases hi1 : i.1 = 1
          . have hi' : i = ⟨1, by omega⟩ := Fin.ext hi1
            have h0 := (hrow0 (2 * m) (le_refl _)).2
            have hz : (⟨2 * m - 2 * m, by omega⟩ : Fin (2 * (m + 1))) = ⟨0, by omega⟩ := by
              ext; simp
            rw [hz] at h0; rw [hi', h0]
          . by_cases hiL : i.1 = m + 1
            . have hi' : i = Fin.last (m + 1) := Fin.ext hiL; rw [hi', hbotL]
            . have hi' : i = ⟨m - (m - i.1), by omega⟩ := Fin.ext (by dsimp; omega)
              rw [hi']; exact (hcolL (m - i.1) (by omega)).2.symm
        . rw [dif_neg hj0]
          by_cases hjL : j.1 = 2 * m + 1
          . rw [dif_pos hjL]
            have hj' : j = Fin.last (2 * m + 1) := Fin.ext hjL; rw [hj']
            by_cases hi1 : i.1 = 1
            . have hi' : i = ⟨1, by omega⟩ := Fin.ext hi1; rw [hi', hcorner.2]; rfl
            . have hi' : i = ⟨(i.1 - 1) + 1, by omega⟩ := Fin.ext (by dsimp; omega)
              rw [hi']; exact (hcolR (i.1 - 1) (by omega) (by omega)).2.symm
          . rw [dif_neg hjL]
            congr 1 <;> (ext; dsimp; omega)
  . rintro ⟨h', v'⟩
    by_cases hB' : Bf h' v'
    . have hB := D7 m false h' v' hB'
      simp only [Aj, hB, hB', ↓reduceIte]
      rw [Fin.prod_univ_succ]
      have hrow0 : (∏ j : Fin (2 * (m + 1)),
          W (x 0) (Ab y j)
            ((A5 m false (h', v')).1 0 j.castSucc)
            ((A5 m false (h', v')).1 0 j.succ)
            ((A5 m false (h', v')).2 (0 : Fin (m + 1)).castSucc j)
            ((A5 m false (h', v')).2 (0 : Fin (m + 1)).succ j)) =
          (ω - 1) * x 0 * (ω * x 0 - y 0) * ∏ j : Fin m, (ω * x 0 - y j.succ) ^ 2 := by
        rw [Cb]
        have h0 : W (x 0) (Ab y 0)
            ((A5 m false (h', v')).1 0 (0 : Fin (2 * (m + 1))).castSucc)
            ((A5 m false (h', v')).1 0 (0 : Fin (2 * (m + 1))).succ)
            ((A5 m false (h', v')).2 (0 : Fin (m + 1)).castSucc 0)
            ((A5 m false (h', v')).2 (0 : Fin (m + 1)).succ 0) = ω * x 0 - y 0 := by
          rw [Fin.castSucc_zero, Fin.castSucc_zero, C7, Ae, Ae, B7, As]
          have hne : ¬ (1 = 2 * m + 2) := by omega
          simp [Nat.mod_eq_of_lt (show 1 < 2 * (m + 1) + 1 by omega), hne, W]
        have hL : W (x 0) (Ab y (Fin.last (2 * m + 1)))
            ((A5 m false (h', v')).1 0 (Fin.last (2 * m + 1)).castSucc)
            ((A5 m false (h', v')).1 0 (Fin.last (2 * m + 1)).succ)
            ((A5 m false (h', v')).2 (0 : Fin (m + 1)).castSucc (Fin.last (2 * m + 1)))
            ((A5 m false (h', v')).2 (0 : Fin (m + 1)).succ (Fin.last (2 * m + 1))) =
            (ω - 1) * x 0 := by
          rw [Fin.castSucc_zero, Ch, Ae, Ae, B7, Ar]
          have hne : ¬ (2 * m + 1 = 2 * m + 2) := by omega
          simp [hne, W]
        have hM : (∏ j : Fin (2 * m),
            W (x 0) (Ab y ⟨j.1 + 1, by omega⟩)
              ((A5 m false (h', v')).1 0 (⟨j.1 + 1, by omega⟩ : Fin (2 * (m + 1))).castSucc)
              ((A5 m false (h', v')).1 0 (⟨j.1 + 1, by omega⟩ : Fin (2 * (m + 1))).succ)
              ((A5 m false (h', v')).2 (0 : Fin (m + 1)).castSucc ⟨j.1 + 1, by omega⟩)
              ((A5 m false (h', v')).2 (0 : Fin (m + 1)).succ ⟨j.1 + 1, by omega⟩)) =
            ∏ j : Fin m, (ω * x 0 - y j.succ) ^ 2 := by
          have hterm : ∀ j : Fin (2 * m),
              W (x 0) (Ab y ⟨j.1 + 1, by omega⟩)
                ((A5 m false (h', v')).1 0 (⟨j.1 + 1, by omega⟩ : Fin (2 * (m + 1))).castSucc)
                ((A5 m false (h', v')).1 0 (⟨j.1 + 1, by omega⟩ : Fin (2 * (m + 1))).succ)
                ((A5 m false (h', v')).2 (0 : Fin (m + 1)).castSucc ⟨j.1 + 1, by omega⟩)
                ((A5 m false (h', v')).2 (0 : Fin (m + 1)).succ ⟨j.1 + 1, by omega⟩) =
              ω * x 0 - Ab (y ∘ Fin.succ) j := by
            intro j
            rw [Fin.castSucc_zero, C4, Ae, Ae, B7, Ak, hB'.2.1 j]
            have hj1 : ¬ (j.1 = 2 * m + 1) := by omega
            have hj2 : ¬ (j.1 = 2 * m) := by omega
            simp [hj1, hj2, W]
          simp_rw [hterm]
          rw [Eh (y ∘ Fin.succ) (fun t => ω * x 0 - t), <- Finset.prod_pow]
          rfl
        rw [h0, hL, hM]; ring
      have hrows : (∏ i : Fin m, ∏ j : Fin (2 * (m + 1)),
          W (x i.succ) (Ab y j)
            ((A5 m false (h', v')).1 i.succ j.castSucc)
            ((A5 m false (h', v')).1 i.succ j.succ)
            ((A5 m false (h', v')).2 i.succ.castSucc j)
            ((A5 m false (h', v')).2 i.succ.succ j)) =
          (∏ i : Fin m, (ω * x i.succ - y 0) ^ 2) * (∏ i : Fin m, ∏ j : Fin (2 * m),
            W ((x ∘ Fin.succ) i) (Ab (y ∘ Fin.succ) j)
              (h' i j.castSucc) (h' i j.succ) (v' i.castSucc j) (v' i.succ j)) := by
        rw [<- Finset.prod_mul_distrib]
        refine Finset.prod_congr rfl fun i _ => ?_
        rw [Cb]
        have hics : i.succ.castSucc = i.castSucc.succ := rfl
        have h0c : (0 : Fin (2 * (m + 1))).castSucc = 0 := Fin.castSucc_zero
        have h0s : (0 : Fin (2 * (m + 1))).succ = ⟨(0 : Fin (2 * m + 1)).1 + 1, by omega⟩ := by
          ext; simp
        have hlc : (Fin.last (2 * m + 1) : Fin (2 * (m + 1))).castSucc =
            ⟨(Fin.last (2 * m)).1 + 1, by omega⟩ := by ext; simp
        have hls : (Fin.last (2 * m + 1) : Fin (2 * (m + 1))).succ = Fin.last (2 * (m + 1)) := by
          ext; simp; omega
        have hL : W (x i.succ) (Ab y 0)
            ((A5 m false (h', v')).1 i.succ (0 : Fin (2 * (m + 1))).castSucc)
            ((A5 m false (h', v')).1 i.succ (0 : Fin (2 * (m + 1))).succ)
            ((A5 m false (h', v')).2 i.succ.castSucc 0)
            ((A5 m false (h', v')).2 i.succ.succ 0) = ω * x i.succ - y 0 := by
          rw [C7, h0c, h0s, hics, Bx, Ap, As, As, (hB'.1 i).1]
          simp [W]
        have hR : W (x i.succ) (Ab y (Fin.last (2 * m + 1)))
            ((A5 m false (h', v')).1 i.succ (Fin.last (2 * m + 1)).castSucc)
            ((A5 m false (h', v')).1 i.succ (Fin.last (2 * m + 1)).succ)
            ((A5 m false (h', v')).2 i.succ.castSucc (Fin.last (2 * m + 1)))
            ((A5 m false (h', v')).2 i.succ.succ (Fin.last (2 * m + 1))) =
            ω * x i.succ - y 0 := by
          rw [Ch, hlc, hls, hics, Ap, Bw, Ar, Ar, (hB'.1 i).2]
          simp [W]
        have hM : (∏ j : Fin (2 * m),
            W (x i.succ) (Ab y ⟨j.1 + 1, by omega⟩)
              ((A5 m false (h', v')).1 i.succ (⟨j.1 + 1, by omega⟩ : Fin (2 * (m + 1))).castSucc)
              ((A5 m false (h', v')).1 i.succ (⟨j.1 + 1, by omega⟩ : Fin (2 * (m + 1))).succ)
              ((A5 m false (h', v')).2 i.succ.castSucc ⟨j.1 + 1, by omega⟩)
              ((A5 m false (h', v')).2 i.succ.succ ⟨j.1 + 1, by omega⟩)) =
            ∏ j : Fin (2 * m),
              W ((x ∘ Fin.succ) i) (Ab (y ∘ Fin.succ) j)
                (h' i j.castSucc) (h' i j.succ) (v' i.castSucc j) (v' i.succ j) := by
          refine Finset.prod_congr rfl fun j _ => ?_
          have h1 : (⟨j.1 + 1, by omega⟩ : Fin (2 * (m + 1))).castSucc =
              ⟨j.castSucc.1 + 1, by omega⟩ := rfl
          have h2 : (⟨j.1 + 1, by omega⟩ : Fin (2 * (m + 1))).succ =
              ⟨j.succ.1 + 1, by omega⟩ := rfl
          rw [C4, h1, h2, hics, Ap, Ap, Ak, Ak]
          rfl
        rw [hL, hR, hM]; ring
      rw [hrow0, hrows]; ring
    . rw [C5 m false x y h' v' hB']
      simp [Aj, hB']
lemma Cw {n : ℕ} (b : Fin (n + 1) -> Bool)
    (h0 : b 0 = false) (hL : b (Fin.last n) = true) :
    ∃ j : Fin n, b j.castSucc = false /\ b j.succ = true := by
  by_contra h
  push Not at h
  have hall : ∀ (k : ℕ) (hk : k <= n), b ⟨k, by omega⟩ = false := by
    intro k
    induction k with
    | zero => intro _; exact h0
    | succ k ih =>
      intro hk
      have hprev := ih (by omega)
      have hstep := h ⟨k, by omega⟩ hprev
      cases hval : b ⟨k + 1, by omega⟩
      . rfl
      . exact absurd hval hstep
  have := hall n (le_refl n)
  rw [show (⟨n, by omega⟩ : Fin (n + 1)) = Fin.last n from rfl, hL] at this
  exact Bool.noConfusion this
lemma Fs {m : ℕ} (x y : Fin (m + 1) -> QOmega) (hx0 : x 0 = 0) :
    Ba (m + 1) x y = 0 := by
  unfold Ba
  refine Finset.sum_eq_zero fun h _ => Finset.sum_eq_zero fun v _ => ?_
  unfold Aj
  split_ifs with hB
  . obtain ⟨j0, hjw, hje⟩ := Cw (h 0) (hB.1 0).1 (hB.1 0).2
    refine Finset.prod_eq_zero (Finset.mem_univ (0 : Fin (m + 1))) ?_
    refine Finset.prod_eq_zero (Finset.mem_univ j0) ?_
    rw [Fin.castSucc_zero, hx0, hjw, hje, hB.2.1 j0]
    cases v (0 : Fin (m + 1)).succ j0 <;> simp [W]
  . rfl
lemma Ef (m : ℕ) (x y : Fin (m + 1) -> QOmega) :
    ∃ p : Polynomial QOmega, p.natDegree <= 2 * (m + 1) ∧
      ∀ t : QOmega, Ba (m + 1) (Function.update x 0 t) y = p.eval t := by
  let termPoly (h : Fin (m + 1) -> Fin (2 * (m + 1) + 1) -> Bool)
      (v : Fin (m + 2) -> Fin (2 * (m + 1)) -> Bool) : Polynomial QOmega :=
    if Bf h v then
      (∏ j : Fin (2 * (m + 1)),
        Dg (Ab y j) (h 0 j.castSucc) (h 0 j.succ) (v 0 j) (v (0 : Fin (m + 1)).succ j)) * Polynomial.C (∏ i : Fin m, ∏ j : Fin (2 * (m + 1)),
        W (x i.succ) (Ab y j) (h i.succ j.castSucc) (h i.succ j.succ)
          (v i.succ.castSucc j) (v i.succ.succ j))
    else 0
  refine ⟨∑ h, ∑ v, termPoly h v, ?_, ?_⟩
  . refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun h _ =>
      Polynomial.natDegree_sum_le_of_forall_le _ _ fun v _ => ?_
    dsimp only [termPoly]
    split_ifs
    . refine le_trans Polynomial.natDegree_mul_le ?_
      rw [Polynomial.natDegree_C, add_zero]
      refine le_trans (Polynomial.natDegree_prod_le _ _) ?_
      have hle : (∑ j : Fin (2 * (m + 1)),
          (Dg (Ab y j) (h 0 j.castSucc) (h 0 j.succ) (v 0 j)
            (v (0 : Fin (m + 1)).succ j)).natDegree) ≤
          ∑ _j : Fin (2 * (m + 1)), 1 :=
        Finset.sum_le_sum fun j _ => Dd _ _ _ _ _
      simpa using hle
    . simp
  . intro t
    unfold Ba
    simp only [Polynomial.eval_finsetSum]
    refine Finset.sum_congr rfl fun h _ => Finset.sum_congr rfl fun v _ => ?_
    dsimp only [Aj, termPoly]
    split_ifs
    . rw [Fin.prod_univ_succ, Polynomial.eval_mul, Polynomial.eval_prod, Polynomial.eval_C]
      refine congrArg₂ (· * ·) ?_ ?_
      . refine Finset.prod_congr rfl fun j _ => ?_
        rw [Fin.castSucc_zero, Function.update_self, E1]
      . refine Finset.prod_congr rfl fun i _ => Finset.prod_congr rfl fun j _ => ?_
        rw [Function.update_of_ne (Fin.succ_ne_zero i)]
    . simp
lemma Em (m : ℕ) (x y : Fin m -> QOmega) (k : Fin m) :
    ∃ p : Polynomial QOmega, ∀ t : QOmega,
      Ba m x (Function.update y k t) = p.eval t := by
  let colPoly (i : Fin m) (j : Fin (2 * m)) (w e n s : Bool) : Polynomial QOmega :=
    if hjm : j.1 < m then
      if (⟨j.1, hjm⟩ : Fin m) = k then Df (x i) w e n s
      else Polynomial.C (W (x i) (y ⟨j.1, hjm⟩) w e n s)
    else
      if (⟨2 * m - 1 - j.1, by omega⟩ : Fin m) = k then Df (x i) w e n s
      else Polynomial.C (W (x i) (y ⟨2 * m - 1 - j.1, by omega⟩) w e n s)
  refine ⟨∑ h, ∑ v, if Bf h v then
      ∏ i : Fin m, ∏ j : Fin (2 * m),
        colPoly i j (h i j.castSucc) (h i j.succ) (v i.castSucc j) (v i.succ j)
    else 0, fun t => ?_⟩
  unfold Ba
  simp only [Polynomial.eval_finset_sum]
  refine Finset.sum_congr rfl fun h _ => Finset.sum_congr rfl fun v _ => ?_
  dsimp only [Aj]
  split_ifs
  . simp only [Polynomial.eval_prod]
    refine Finset.prod_congr rfl fun i _ => Finset.prod_congr rfl fun j _ => ?_
    dsimp only [colPoly, Ab]
    by_cases hjm : j.1 < m
    . rw [dif_pos hjm, dif_pos hjm]
      by_cases hjk : (⟨j.1, hjm⟩ : Fin m) = k
      . rw [if_pos hjk, hjk, Function.update_self, Cl]
      . rw [if_neg hjk, Function.update_of_ne hjk, Polynomial.eval_C]
    . rw [dif_neg hjm, dif_neg hjm]
      by_cases hjk : (⟨2 * m - 1 - j.1, by omega⟩ : Fin m) = k
      . rw [if_pos hjk, hjk, Function.update_self, Cl]
      . rw [if_neg hjk, Function.update_of_ne hjk, Polynomial.eval_C]
  . simp
def Aa {m : ℕ} (x y : Fin m -> QOmega) : Fin (2 * m) -> QOmega :=
  fun k => if h : k.1 < m then x ⟨k.1, h⟩ else y ⟨k.1 - m, by omega⟩
noncomputable def Bc (m : ℕ) (x y : Fin m -> QOmega) : QOmega :=
  (-ω) ^ (m ^ 2) * (3 : QOmega) ^ m * (∏ i : Fin m, x i) * A6 (A4 (2 * m) 1) (Aa x y) * A6 (A4 (2 * m) 2) (Aa x y)
lemma Fe {m : ℕ} (x y : Fin m -> QOmega) (σ : Equiv.Perm (Fin m)) :
    ∃ τ : Equiv.Perm (Fin (2 * m)), Aa x (y ∘ σ) = Aa x y ∘ τ := by
  let τ : Equiv.Perm (Fin (2 * m)) := {
    toFun := fun k => if h : k.1 < m then k else ⟨(σ ⟨k.1 - m, by omega⟩).1 + m, by omega⟩
    invFun := fun k => if h : k.1 < m then k else ⟨(σ.symm ⟨k.1 - m, by omega⟩).1 + m, by omega⟩
    left_inv := fun k => by
      by_cases h : k.1 < m
      . simp [h]
      . have hnot : ¬ ((σ ⟨k.1 - m, by omega⟩).1 + m < m) := by omega
        simp only [dif_neg h, dif_neg hnot]
        ext; dsimp
        have hsub : (σ ⟨k.1 - m, by omega⟩).1 + m - m = (σ ⟨k.1 - m, by omega⟩).1 := by omega
        have heq : (⟨(σ ⟨k.1 - m, by omega⟩).1 + m - m, by omega⟩ : Fin m) =
            σ ⟨k.1 - m, by omega⟩ := Fin.ext hsub
        rw [heq, Equiv.symm_apply_apply]; dsimp; omega
    right_inv := fun k => by
      by_cases h : k.1 < m
      . simp [h]
      . have hnot : ¬ ((σ.symm ⟨k.1 - m, by omega⟩).1 + m < m) := by omega
        simp only [dif_neg h, dif_neg hnot]
        ext; dsimp
        have hsub : (σ.symm ⟨k.1 - m, by omega⟩).1 + m - m =
            (σ.symm ⟨k.1 - m, by omega⟩).1 := by omega
        have heq : (⟨(σ.symm ⟨k.1 - m, by omega⟩).1 + m - m, by omega⟩ : Fin m) =
            σ.symm ⟨k.1 - m, by omega⟩ := Fin.ext hsub
        rw [heq, Equiv.apply_symm_apply]; dsimp; omega
  }
  refine ⟨τ, ?_⟩
  funext k
  by_cases h : k.1 < m
  . simp [Aa, τ, h]
  . have hnot : ¬ ((σ ⟨k.1 - m, by omega⟩).1 + m < m) := by omega
    simp only [Aa, Function.comp_apply, τ, Equiv.coe_fn_mk, dif_neg h, dif_neg hnot]
    congr 1; ext; dsimp; omega
lemma Db {m : ℕ} (x y : Fin m -> QOmega) (σ : Equiv.Perm (Fin m)) :
    Bc m x (y ∘ σ) = Bc m x y := by
  obtain ⟨τ, hτ⟩ := Fe x y σ
  unfold Bc
  rw [hτ, Af, Af]
lemma Da {m : ℕ} (x y : Fin (m + 1) -> QOmega) :
    ∃ τ : Equiv.Perm (Fin (2 * (m + 1))),
      Ax (x 0) (y 0) (Aa (x ∘ Fin.succ) (y ∘ Fin.succ)) = Aa x y ∘ τ := by
  let τ : Equiv.Perm (Fin (2 * (m + 1))) := {
    toFun := fun k =>
      if k.1 = 0 then ⟨0, by omega⟩
      else if k.1 = 1 then ⟨m + 1, by omega⟩
      else if k.1 < m + 2 then ⟨k.1 - 1, by omega⟩
      else k
    invFun := fun k =>
      if k.1 = 0 then ⟨0, by omega⟩
      else if h : k.1 < m + 1 then ⟨k.1 + 1, by omega⟩
      else if k.1 = m + 1 then ⟨1, by omega⟩
      else k
    left_inv := fun k => by
      ext
      have hk := k.2
      by_cases h0 : k.1 = 0
      . simp [h0]
      . by_cases h1 : k.1 = 1
        . simp [h1, Nat.mod_eq_of_lt (show 1 < 2 * (m + 1) by omega)]
        . by_cases h2 : k.1 < m + 2
          . simp only [h0, h1, h2, ↓reduceIte]
            split_ifs <;> dsimp only at * <;> omega
          . simp only [h0, h1, h2, ↓reduceIte]
            split_ifs <;> dsimp only at * <;> omega
    right_inv := fun k => by
      ext
      have hk := k.2
      by_cases h0 : k.1 = 0
      . simp [h0]
      . by_cases h1 : k.1 < m + 1
        . simp only [h0, h1, ↓reduceIte, ↓reduceDIte]
          split_ifs <;> dsimp only at * <;> omega
        . by_cases h2 : k.1 = m + 1
          . simp [h2, Nat.mod_eq_of_lt (show 1 < 2 * (m + 1) by omega)]
          . simp only [h0, h1, h2, ↓reduceIte, ↓reduceDIte]
            split_ifs <;> dsimp only at * <;> omega
  }
  refine ⟨τ, ?_⟩
  funext k
  dsimp only [Ax, Aa, Function.comp_apply, τ, Equiv.coe_fn_mk]
  by_cases h0 : k.1 = 0
  . simp [h0]
  . by_cases h1 : k.1 = 1
    . rw [dif_neg h0, dif_pos h1, if_neg h0, if_pos h1, dif_neg (by simp)]
      congr 1; ext; simp
    . by_cases h2 : k.1 < m + 2
      . rw [dif_neg h0, dif_neg h1, if_neg h0, if_neg h1, if_pos h2]
        have ha : k.1 - 2 < m := by omega
        have hb : k.1 - 1 < m + 1 := by omega
        rw [dif_pos ha, dif_pos hb]
        congr 1; ext; dsimp; omega
      . rw [dif_neg h0, dif_neg h1, if_neg h0, if_neg h1, if_neg h2]
        have ha : ¬ (k.1 - 2 < m) := by omega
        have hb : ¬ (k.1 < m + 1) := by omega
        rw [dif_neg ha, dif_neg hb]
        congr 1; ext; dsimp; omega
lemma Eg {m : ℕ} (x y : Fin m -> QOmega) (f : QOmega -> QOmega) :
    (∏ k : Fin (2 * m), f (Aa x y k)) =
      (∏ i : Fin m, f (x i)) * (∏ j : Fin m, f (y j)) := by
  have hsplit := (Finset.prod_filter_mul_prod_filter_not Finset.univ
    (fun k : Fin (2 * m) => k.1 < m) (fun k => f (Aa x y k))).symm
  rw [hsplit]
  congr 1
  . refine Finset.prod_bij (fun k hk => ⟨k.1, (Finset.mem_filter.mp hk).2⟩) ?_ ?_ ?_ ?_
    . intro _ _; exact Finset.mem_univ _
    . intro a _ b _ hab; exact Fin.ext (by simpa using congrArg Fin.val hab)
    . intro i _; exact ⟨⟨i.1, by omega⟩, by simp [i.2], by ext; rfl⟩
    . intro k hk; unfold Aa; rw [dif_pos (Finset.mem_filter.mp hk).2]
  . refine Finset.prod_bij (fun k hk => ⟨k.1 - m, by omega⟩) ?_ ?_ ?_ ?_
    . intro _ _; exact Finset.mem_univ _
    . intro a ha b hb hab
      have h1 := (Finset.mem_filter.mp ha).2
      have h2 := (Finset.mem_filter.mp hb).2
      have hv := congrArg Fin.val hab; dsimp at hv
      exact Fin.ext (by omega)
    . intro j _; exact ⟨⟨j.1 + m, by omega⟩, by simp, by ext; dsimp; omega⟩
    . intro k hk; unfold Aa; rw [dif_neg (Finset.mem_filter.mp hk).2]
lemma evenRHS_freeze_ω_sq {m : ℕ} (x y : Fin (m + 1) -> QOmega)
    (hx0 : x 0 = ω ^ 2 * y 0) :
    Bc (m + 1) x y =
      ((ω - 1) * x 0 * (ω * y 0 - x 0) * (∏ j : Fin m, (ω * y j.succ - x 0) ^ 2) * (∏ i : Fin m, (ω * y 0 - x i.succ) ^ 2)) * Bc m (x ∘ Fin.succ) (y ∘ Fin.succ) := by
  obtain ⟨τ, hτ⟩ := Da x y
  have hs1 : A6 (A4 (2 * (m + 1)) 1) (Aa x y) =
      (∏ k : Fin (2 * m), (Aa (x ∘ Fin.succ) (y ∘ Fin.succ) k - ω * y 0)) * A6 (A4 (2 * m) 1) (Aa (x ∘ Fin.succ) (y ∘ Fin.succ)) := by
    rw [<- Af _ _ τ, <- hτ, hx0]
    have hred := Av (N := 2 * m) (r := 1) (a := 2)
      (Or.inl rfl) (Or.inr rfl) (y 0) (Aa (x ∘ Fin.succ) (y ∘ Fin.succ))
    simpa [Nat.mul_succ, show 2 * 2 = 4 from rfl, ω_pow_four] using hred
  have hs2 : A6 (A4 (2 * (m + 1)) 2) (Aa x y) =
      (-ω * y 0) * (∏ k : Fin (2 * m), (Aa (x ∘ Fin.succ) (y ∘ Fin.succ) k - ω * y 0)) * A6 (A4 (2 * m) 2) (Aa (x ∘ Fin.succ) (y ∘ Fin.succ)) := by
    rw [<- Af _ _ τ, <- hτ, hx0]
    have hred := Av (N := 2 * m) (r := 2) (a := 2)
      (Or.inr rfl) (Or.inr rfl) (y 0) (Aa (x ∘ Fin.succ) (y ∘ Fin.succ))
    simpa [Nat.mul_succ, show 2 * 2 = 4 from rfl, ω_pow_four] using hred
  unfold Bc
  rw [hs1, hs2, Fin.prod_univ_succ]
  have hprod_sq : (∏ k : Fin (2 * m), (Aa (x ∘ Fin.succ) (y ∘ Fin.succ) k - ω * y 0)) * (∏ k : Fin (2 * m), (Aa (x ∘ Fin.succ) (y ∘ Fin.succ) k - ω * y 0)) =
      (∏ i : Fin m, (ω * y 0 - x i.succ) ^ 2) * (∏ j : Fin m, (y j.succ - ω * y 0) ^ 2) := by
    rw [<- sq, <- Finset.prod_pow, Eg (x ∘ Fin.succ) (y ∘ Fin.succ) (fun t => (t - ω * y 0) ^ 2)]
    congr 1
    refine Finset.prod_congr rfl fun i _ => ?_; dsimp; ring
  have hy_prod : (∏ j : Fin m, (ω * y j.succ - x 0) ^ 2) =
      ω ^ (2 * m) * ∏ j : Fin m, (y j.succ - ω * y 0) ^ 2 := by
    have hterm : ∀ j : Fin m, (ω * y j.succ - x 0) ^ 2 = ω ^ 2 * (y j.succ - ω * y 0) ^ 2 := by
      intro j; rw [hx0]; ring
    simp_rw [hterm, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin, <- pow_mul]
  have hscalar : (-ω) ^ ((m + 1) ^ 2) * (3 : QOmega) ^ (m + 1) * x 0 * (-ω * y 0) =
      ((ω - 1) * x 0 * (ω * y 0 - x 0) * ω ^ (2 * m)) * ((-ω) ^ (m ^ 2) * (3 : QOmega) ^ m) := by
    have hodd : (-ω) ^ (2 * m + 1) = -(ω ^ (2 * m) * ω) := by
      rw [neg_pow, pow_add, pow_one, show (-1 : QOmega) ^ (2 * m) = 1 by rw [pow_mul]; norm_num,
          pow_add, pow_one]
      ring
    have hpow : (-ω) ^ ((m + 1) ^ 2) = (-ω) ^ (m ^ 2) * (-ω) ^ (2 * m + 1) := by
      rw [<- pow_add]; congr 1; ring
    rw [hpow, hodd, pow_succ, hx0]
    have hfront : (ω - 1) * (ω ^ 2 * y 0) * (ω * y 0 - ω ^ 2 * y 0) =
        3 * ω ^ 2 * (ω ^ 2 * y 0) * y 0 := by
      ring_nf; simp only [ω_sq, ω_cube, ω_pow_four, ω_pow_five, ω_pow_six]; ring
    rw [hfront]; ring
  rw [hy_prod]
  calc (-ω) ^ ((m + 1) ^ 2) * 3 ^ (m + 1) * (x 0 * ∏ i : Fin m, x i.succ) *
        ((∏ k : Fin (2 * m), (Aa (x ∘ Fin.succ) (y ∘ Fin.succ) k - ω * y 0)) * A6 (A4 (2 * m) 1) (Aa (x ∘ Fin.succ) (y ∘ Fin.succ))) * (-ω * y 0 * (∏ k : Fin (2 * m), (Aa (x ∘ Fin.succ) (y ∘ Fin.succ) k - ω * y 0)) * A6 (A4 (2 * m) 2) (Aa (x ∘ Fin.succ) (y ∘ Fin.succ)))
      = ((-ω) ^ ((m + 1) ^ 2) * 3 ^ (m + 1) * x 0 * (-ω * y 0)) * ((∏ k : Fin (2 * m), (Aa (x ∘ Fin.succ) (y ∘ Fin.succ) k - ω * y 0)) * (∏ k : Fin (2 * m), (Aa (x ∘ Fin.succ) (y ∘ Fin.succ) k - ω * y 0))) * ((∏ i : Fin m, x i.succ) * A6 (A4 (2 * m) 1) (Aa (x ∘ Fin.succ) (y ∘ Fin.succ)) * A6 (A4 (2 * m) 2) (Aa (x ∘ Fin.succ) (y ∘ Fin.succ))) := by ring
    _ = ((ω - 1) * x 0 * (ω * y 0 - x 0) * ω ^ (2 * m)) *
        ((-ω) ^ (m ^ 2) * 3 ^ m) * ((∏ i : Fin m, (ω * y 0 - x i.succ) ^ 2) * ∏ j : Fin m, (y j.succ - ω * y 0) ^ 2) * ((∏ i : Fin m, x i.succ) * A6 (A4 (2 * m) 1) (Aa (x ∘ Fin.succ) (y ∘ Fin.succ)) * A6 (A4 (2 * m) 2) (Aa (x ∘ Fin.succ) (y ∘ Fin.succ))) := by
        rw [hscalar, hprod_sq]
    _ = _ := by dsimp [Function.comp_apply]; ring
lemma evenRHS_freeze_ω {m : ℕ} (x y : Fin (m + 1) -> QOmega)
    (hx0 : x 0 = ω * y 0) :
    Bc (m + 1) x y =
      ((ω - 1) * x 0 * (ω * x 0 - y 0) * (∏ j : Fin m, (ω * x 0 - y j.succ) ^ 2) * (∏ i : Fin m, (ω * x i.succ - y 0) ^ 2)) * Bc m (x ∘ Fin.succ) (y ∘ Fin.succ) := by
  obtain ⟨τ, hτ⟩ := Da x y
  have hs1 : A6 (A4 (2 * (m + 1)) 1) (Aa x y) =
      (∏ k : Fin (2 * m), (Aa (x ∘ Fin.succ) (y ∘ Fin.succ) k - ω ^ 2 * y 0)) * A6 (A4 (2 * m) 1) (Aa (x ∘ Fin.succ) (y ∘ Fin.succ)) := by
    rw [<- Af _ _ τ, <- hτ, hx0]
    have hred := Av (N := 2 * m) (r := 1) (a := 1)
      (Or.inl rfl) (Or.inl rfl) (y 0) (Aa (x ∘ Fin.succ) (y ∘ Fin.succ))
    simpa [Nat.mul_succ, pow_one] using hred
  have hs2 : A6 (A4 (2 * (m + 1)) 2) (Aa x y) =
      (-(ω ^ 2) * y 0) * (∏ k : Fin (2 * m), (Aa (x ∘ Fin.succ) (y ∘ Fin.succ) k - ω ^ 2 * y 0)) * A6 (A4 (2 * m) 2) (Aa (x ∘ Fin.succ) (y ∘ Fin.succ)) := by
    rw [<- Af _ _ τ, <- hτ, hx0]
    have hred := Av (N := 2 * m) (r := 2) (a := 1)
      (Or.inr rfl) (Or.inl rfl) (y 0) (Aa (x ∘ Fin.succ) (y ∘ Fin.succ))
    simpa [Nat.mul_succ, pow_one] using hred
  unfold Bc
  rw [hs1, hs2, Fin.prod_univ_succ]
  have hprod_sq : (∏ k : Fin (2 * m), (Aa (x ∘ Fin.succ) (y ∘ Fin.succ) k - ω ^ 2 * y 0)) * (∏ k : Fin (2 * m), (Aa (x ∘ Fin.succ) (y ∘ Fin.succ) k - ω ^ 2 * y 0)) =
      (∏ i : Fin m, (x i.succ - ω ^ 2 * y 0) ^ 2) * (∏ j : Fin m, (ω * x 0 - y j.succ) ^ 2) := by
    rw [<- sq, <- Finset.prod_pow, Eg (x ∘ Fin.succ) (y ∘ Fin.succ) (fun t => (t - ω ^ 2 * y 0) ^ 2)]
    congr 1
    refine Finset.prod_congr rfl fun j _ => ?_; dsimp; rw [hx0]; ring
  have hx_prod : (∏ i : Fin m, (ω * x i.succ - y 0) ^ 2) =
      ω ^ (2 * m) * ∏ i : Fin m, (x i.succ - ω ^ 2 * y 0) ^ 2 := by
    have hterm : ∀ i : Fin m, (ω * x i.succ - y 0) ^ 2 = ω ^ 2 * (x i.succ - ω ^ 2 * y 0) ^ 2 := by
      intro i
      ring_nf; simp only [ω_sq, ω_pow_four, ω_pow_six]; ring
    simp_rw [hterm, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin, <- pow_mul]
  have hscalar : (-ω) ^ ((m + 1) ^ 2) * (3 : QOmega) ^ (m + 1) * x 0 * (-(ω ^ 2) * y 0) =
      ((ω - 1) * x 0 * (ω * x 0 - y 0) * ω ^ (2 * m)) * ((-ω) ^ (m ^ 2) * (3 : QOmega) ^ m) := by
    have hodd : (-ω) ^ (2 * m + 1) = -(ω ^ (2 * m) * ω) := by
      rw [neg_pow, pow_add, pow_one, show (-1 : QOmega) ^ (2 * m) = 1 by rw [pow_mul]; norm_num,
          pow_add, pow_one]
      ring
    have hpow : (-ω) ^ ((m + 1) ^ 2) = (-ω) ^ (m ^ 2) * (-ω) ^ (2 * m + 1) := by
      rw [<- pow_add]; congr 1; ring
    rw [hpow, hodd, pow_succ, hx0]
    have hfront : (ω - 1) * (ω * y 0) * (ω * (ω * y 0) - y 0) =
        3 * (ω * y 0) * y 0 := by
      ring_nf; simp only [ω_sq, ω_cube, ω_pow_four, ω_pow_five]; ring
    rw [hfront]
    have h3 : ω * ω ^ 2 = 1 := by rw [<- pow_succ', show 1 + 2 = 3 by rfl, ω_cube]
    calc (-ω) ^ (m ^ 2) * -(ω ^ (2 * m) * ω) * (3 ^ m * 3) * (ω * y 0) * (-ω ^ 2 * y 0)
        = (ω * ω ^ 2) * (3 * (ω * y 0) * y 0 * ω ^ (2 * m) * ((-ω) ^ (m ^ 2) * 3 ^ m)) := by ring
      _ = 3 * (ω * y 0) * y 0 * ω ^ (2 * m) * ((-ω) ^ (m ^ 2) * 3 ^ m) := by rw [h3, one_mul]
  rw [hx_prod]
  calc (-ω) ^ ((m + 1) ^ 2) * 3 ^ (m + 1) * (x 0 * ∏ i : Fin m, x i.succ) *
        ((∏ k : Fin (2 * m), (Aa (x ∘ Fin.succ) (y ∘ Fin.succ) k - ω ^ 2 * y 0)) * A6 (A4 (2 * m) 1) (Aa (x ∘ Fin.succ) (y ∘ Fin.succ))) * (-(ω ^ 2) * y 0 * (∏ k : Fin (2 * m), (Aa (x ∘ Fin.succ) (y ∘ Fin.succ) k - ω ^ 2 * y 0)) * A6 (A4 (2 * m) 2) (Aa (x ∘ Fin.succ) (y ∘ Fin.succ)))
      = ((-ω) ^ ((m + 1) ^ 2) * 3 ^ (m + 1) * x 0 * (-(ω ^ 2) * y 0)) * ((∏ k : Fin (2 * m), (Aa (x ∘ Fin.succ) (y ∘ Fin.succ) k - ω ^ 2 * y 0)) * (∏ k : Fin (2 * m), (Aa (x ∘ Fin.succ) (y ∘ Fin.succ) k - ω ^ 2 * y 0))) * ((∏ i : Fin m, x i.succ) * A6 (A4 (2 * m) 1) (Aa (x ∘ Fin.succ) (y ∘ Fin.succ)) * A6 (A4 (2 * m) 2) (Aa (x ∘ Fin.succ) (y ∘ Fin.succ))) := by ring
    _ = ((ω - 1) * x 0 * (ω * x 0 - y 0) * ω ^ (2 * m)) *
        ((-ω) ^ (m ^ 2) * 3 ^ m) * ((∏ i : Fin m, (x i.succ - ω ^ 2 * y 0) ^ 2) * ∏ j : Fin m, (ω * x 0 - y j.succ) ^ 2) * ((∏ i : Fin m, x i.succ) * A6 (A4 (2 * m) 1) (Aa (x ∘ Fin.succ) (y ∘ Fin.succ)) * A6 (A4 (2 * m) 2) (Aa (x ∘ Fin.succ) (y ∘ Fin.succ))) := by
        rw [hscalar, hprod_sq]
    _ = _ := by dsimp [Function.comp_apply]; ring
lemma E3 (m : ℕ) (x y : Fin (m + 1) -> QOmega) :
    ∃ p : Polynomial QOmega, p.natDegree <= 2 * (m + 1) ∧
      ∀ t : QOmega, Bc (m + 1) (Function.update x 0 t) y = p.eval t := by
  have hjoin : ∀ t : QOmega,
      Aa (Function.update x 0 t) y = Function.update (Aa x y) ⟨0, by omega⟩ t := by
    intro t; funext k; unfold Aa
    by_cases h0 : k.1 = 0
    . have hk : k = ⟨0, Nat.zero_lt_succ _⟩ := Fin.ext h0; rw [hk]; simp
    . have hne : k ≠ ⟨0, by omega⟩ := fun h => h0 (congrArg Fin.val h)
      rw [Function.update_of_ne hne]
      by_cases hk : k.1 < m + 1
      . rw [dif_pos hk, dif_pos hk]
        have hne' : (⟨k.1, hk⟩ : Fin (m + 1)) ≠ 0 := fun h => h0 (congrArg Fin.val h)
        rw [Function.update_of_ne hne']
      . rw [dif_neg hk, dif_neg hk]
  have h1 : ∀ j : Fin (2 * (m + 1)), A4 (2 * (m + 1)) 1 j <= 3 * m + 1 := fun j => by
    unfold A4; split_ifs <;> omega
  have h2 : ∀ j : Fin (2 * (m + 1)), A4 (2 * (m + 1)) 2 j <= 3 * m + 2 := fun j => by
    unfold A4; split_ifs <;> omega
  obtain ⟨q1, hq1_deg, hq1_ev⟩ :=
    Bn (A4 (2 * (m + 1)) 1) (3 * m + 1) h1 (Aa x y) ⟨0, by omega⟩
  obtain ⟨q2, hq2_deg, hq2_ev⟩ :=
    Bn (A4 (2 * (m + 1)) 2) (3 * m + 2) h2 (Aa x y) ⟨0, by omega⟩
  let c : QOmega := (-ω) ^ ((m + 1) ^ 2) * (3 : QOmega) ^ (m + 1) * ∏ i : Fin m, x i.succ
  refine ⟨Polynomial.C c * Polynomial.X * q1 * q2, ?_, ?_⟩
  . refine le_trans Polynomial.natDegree_mul_le ?_
    refine le_trans (Nat.add_le_add_right Polynomial.natDegree_mul_le _) ?_
    refine le_trans (Nat.add_le_add_right (Nat.add_le_add_right (C1 c) _) _) ?_
    omega
  . intro t
    unfold Bc
    rw [hjoin t, hq1_ev t, hq2_ev t, Fin.prod_univ_succ]
    simp only [Function.update_self, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X, c]
    have htail : (∏ i : Fin m, Function.update x 0 t i.succ) = ∏ i : Fin m, x i.succ := by
      refine Finset.prod_congr rfl fun i _ => Function.update_of_ne (Fin.succ_ne_zero i) _ _
    rw [htail]; ring
lemma E6 (m : ℕ) (x y : Fin m -> QOmega) (k : Fin m) :
    ∃ p : Polynomial QOmega, ∀ t : QOmega,
      Bc m x (Function.update y k t) = p.eval t := by
  have hjoin : ∀ t : QOmega,
      Aa x (Function.update y k t) =
        Function.update (Aa x y) ⟨k.1 + m, by omega⟩ t := by
    intro t; funext j; unfold Aa
    by_cases hjm : j.1 < m
    . have hne : j ≠ ⟨k.1 + m, by omega⟩ := fun h => by
        have := congrArg Fin.val h; dsimp at this; omega
      rw [dif_pos hjm, Function.update_of_ne hne, dif_pos hjm]
    . by_cases hjk : j.1 = k.1 + m
      . have hj : j = ⟨k.1 + m, by omega⟩ := Fin.ext hjk
        rw [hj]; simp
      . have hne : j ≠ ⟨k.1 + m, by omega⟩ := fun h => hjk (congrArg Fin.val h)
        have hne' : (⟨j.1 - m, by omega⟩ : Fin m) ≠ k := fun h => by
          have := congrArg Fin.val h; dsimp at this; omega
        rw [dif_neg hjm, Function.update_of_ne hne, dif_neg hjm, Function.update_of_ne hne']
  obtain ⟨q1, hq1⟩ := An (B5 (A4 (2 * m) 1))
    (Aa x y) ⟨k.1 + m, by omega⟩
  obtain ⟨q2, hq2⟩ := An (B5 (A4 (2 * m) 2))
    (Aa x y) ⟨k.1 + m, by omega⟩
  refine ⟨Polynomial.C ((-ω) ^ (m ^ 2) * (3 : QOmega) ^ m * ∏ i : Fin m, x i) * q1 * q2, fun t => ?_⟩
  unfold Bc A6
  rw [hjoin t, hq1 t, hq2 t]
  simp only [Polynomial.eval_mul, Polynomial.eval_C]
lemma card_rootSet_ω {n : ℕ} (f : Fin n -> ℕ) (hf : Function.Injective f) :
    let y : Fin n -> QOmega := fun j => ((f j + 1 : ℕ) : QOmega)
    let S1 : Finset QOmega := Finset.univ.image (fun j => ω * y j)
    let S2 : Finset QOmega := Finset.univ.image (fun j => ω ^ 2 * y j)
    (insert (0 : QOmega) (S1 ∪ S2)).card = 2 * n + 1 := by
  intro y S1 S2
  have hre_y : ∀ j, (y j).re = ((f j + 1 : ℕ) : ℚ) /\ (y j).im = 0 := fun j => by
    simp [y]
  have hre1 : ∀ j, (ω * y j).re = 0 /\ (ω * y j).im = ((f j + 1 : ℕ) : ℚ) := fun j => by
    simp [ω, y]
  have hre2 : ∀ j, (ω ^ 2 * y j).re = -((f j + 1 : ℕ) : ℚ) ∧
      (ω ^ 2 * y j).im = -((f j + 1 : ℕ) : ℚ) := fun j => by
    simp [ω, pow_two, y]
  have h01 : (0 : QOmega) ∉ S1 := by
    intro h0; rcases Finset.mem_image.mp h0 with ⟨j, _, hj⟩
    have him := congrArg QOmega.im hj
    rw [(hre1 j).2] at him; simp only [QOmega.zero_im] at him
    have : ((f j + 1 : ℕ) : ℚ) > 0 := by positivity
    linarith
  have h02 : (0 : QOmega) ∉ S2 := by
    intro h0; rcases Finset.mem_image.mp h0 with ⟨j, _, hj⟩
    have hre := congrArg QOmega.re hj
    rw [(hre2 j).1] at hre; simp only [QOmega.zero_re] at hre
    have : ((f j + 1 : ℕ) : ℚ) > 0 := by positivity
    linarith
  have hdisj : Disjoint S1 S2 := by
    rw [Finset.disjoint_left]
    intro z h1 h2
    rcases Finset.mem_image.mp h1 with ⟨j1, _, rfl⟩
    rcases Finset.mem_image.mp h2 with ⟨j2, _, hj⟩
    have hre := congrArg QOmega.re hj
    rw [(hre1 j1).1, (hre2 j2).1] at hre
    have : ((f j2 + 1 : ℕ) : ℚ) > 0 := by positivity
    linarith
  have hc1 : S1.card = n := by
    rw [Finset.card_image_of_injective]
    . simp
    . intro a b hab
      have him := congrArg QOmega.im hab
      rw [(hre1 a).2, (hre1 b).2] at him
      have hnat : f a + 1 = f b + 1 := Nat.cast_injective him
      exact hf (by omega)
  have hc2 : S2.card = n := by
    rw [Finset.card_image_of_injective]
    . simp
    . intro a b hab
      have hre := congrArg QOmega.re hab
      rw [(hre2 a).1, (hre2 b).1] at hre
      have hnat : f a + 1 = f b + 1 := Nat.cast_injective (neg_inj.mp hre)
      exact hf (by omega)
  rw [Finset.card_insert_of_notMem (by simp [h01, h02]),
      Finset.card_union_of_disjoint hdisj, hc1, hc2]
  omega
theorem Fl (m : ℕ) :
    ∀ x y : Fin m -> QOmega, Ba m x y = Bc m x y := by
  induction m with
  | zero =>
    intro x y
    unfold Ba Bc
    have h1 : (∑ h : Fin 0 -> Fin 1 -> Bool, ∑ v : Fin 1 -> Fin 0 -> Bool, Aj x y h v) = 1 := by
      rw [Fintype.sum_unique, Fintype.sum_unique]
      unfold Aj
      split_ifs with h
      . simp
      . exact absurd ⟨fun i => Fin.elim0 i, fun j => Fin.elim0 j, fun j => Fin.elim0 j⟩ h
    have hs : ∀ r, A6 (A4 0 r) (Aa x y) = 1 := fun r => by
      have hv : (Matrix.vandermonde (Aa x y)).det = 1 := by
        simp [Matrix.det_isEmpty]
      have hdet : (B4 (A4 0 r) (Aa x y)).det = 1 := by
        simp [Matrix.det_isEmpty]
      have hmul := B3 (A4 0 r) (Aa x y)
      rw [hv, hdet, one_mul] at hmul
      exact hmul
    rw [h1, hs 1, hs 2]; simp
  | succ m ih =>
    intro x y
    suffices hdiff : (fun y0 : Fin (m + 1) -> QOmega => Ba (m + 1) x y0 - Bc (m + 1) x y0) y = 0 by
      exact sub_eq_zero.mp hdiff
    apply Aw
      (fun y0 => Ba (m + 1) x y0 - Bc (m + 1) x y0)
    . intro y0 k
      obtain ⟨p1, hp1⟩ := Em (m + 1) x y0 k
      obtain ⟨p2, hp2⟩ := E6 (m + 1) x y0 k
      exact ⟨p1 - p2, fun t => by simp [hp1 t, hp2 t]⟩
    . intro f hf
      let y0 : Fin (m + 1) -> QOmega := fun j => ((f j + 1 : ℕ) : QOmega)
      obtain ⟨pL, hpL_deg, hpL_ev⟩ := Ef m x y0
      obtain ⟨pR, hpR_deg, hpR_ev⟩ := E3 m x y0
      let p : Polynomial QOmega := pL - pR
      have hp_ev : ∀ t : QOmega,
          Ba (m + 1) (Function.update x 0 t) y0 - Bc (m + 1) (Function.update x 0 t) y0 = p.eval t := fun t => by
        simp [p, hpL_ev t, hpR_ev t]
      have hp_deg : p.natDegree <= 2 * (m + 1) :=
        le_trans (Polynomial.natDegree_sub_le _ _) (max_le hpL_deg hpR_deg)
      let S1 : Finset QOmega := Finset.univ.image (fun j => ω * y0 j)
      let S2 : Finset QOmega := Finset.univ.image (fun j => ω ^ 2 * y0 j)
      let S : Finset QOmega := insert (0 : QOmega) (S1 ∪ S2)
      have hcard : S.card = 2 * (m + 1) + 1 := card_rootSet_ω f hf
      have hp0 : p = 0 := by
        apply D8 p S (by omega)
        intro r hr
        rw [<- hp_ev r]
        rcases Finset.mem_insert.mp hr with rfl | h12
        . rw [Fs _ _ (Function.update_self 0 0 x)]
          unfold Bc
          rw [Fin.prod_univ_succ, Function.update_self]; ring
        . rcases Finset.mem_union.mp h12 with h1 | h2
          . rcases Finset.mem_image.mp h1 with ⟨j, _, rfl⟩
            let σ := Equiv.swap (0 : Fin (m + 1)) j
            let y1 : Fin (m + 1) -> QOmega := y0 ∘ σ
            have hswL : Ba (m + 1) (Function.update x 0 (ω * y0 j)) y0 =
                Ba (m + 1) (Function.update x 0 (ω * y0 j)) y1 :=
              (Do (Function.update x 0 (ω * y0 j)) f j).symm
            have hswR : Bc (m + 1) (Function.update x 0 (ω * y0 j)) y0 =
                Bc (m + 1) (Function.update x 0 (ω * y0 j)) y1 :=
              (Db _ y0 σ).symm
            have hy10 : y1 0 = y0 j := by simp [y1, σ]
            have hx0 : Function.update x 0 (ω * y0 j) 0 = ω * y1 0 := by simp [hy10]
            rw [hswL, hswR, ZEven_freeze_ω _ y1 hx0, evenRHS_freeze_ω _ y1 hx0, ih]
            ring
          . rcases Finset.mem_image.mp h2 with ⟨j, _, rfl⟩
            let σ := Equiv.swap (0 : Fin (m + 1)) j
            let y1 : Fin (m + 1) -> QOmega := y0 ∘ σ
            have hswL : Ba (m + 1) (Function.update x 0 (ω ^ 2 * y0 j)) y0 =
                Ba (m + 1) (Function.update x 0 (ω ^ 2 * y0 j)) y1 :=
              (Do (Function.update x 0 (ω ^ 2 * y0 j)) f j).symm
            have hswR : Bc (m + 1) (Function.update x 0 (ω ^ 2 * y0 j)) y0 =
                Bc (m + 1) (Function.update x 0 (ω ^ 2 * y0 j)) y1 :=
              (Db _ y0 σ).symm
            have hy10 : y1 0 = y0 j := by simp [y1, σ]
            have hx0 : Function.update x 0 (ω ^ 2 * y0 j) 0 = ω ^ 2 * y1 0 := by simp [hy10]
            rw [hswL, hswR, ZEven_freeze_ω_sq _ y1 hx0, evenRHS_freeze_ω_sq _ y1 hx0, ih]
            ring
      have hupd : Function.update x 0 (x 0) = x := Function.update_eq_self 0 x
      rw [<- hupd, hp_ev, hp0, Polynomial.eval_zero]
theorem Cr (m : ℕ) :
    (3 : QOmega) ^ (m * (m - 1)) * (a (2 * m) : QOmega) =
      A6 (A4 (2 * m) 1) (fun _ => 1) * A6 (A4 (2 * m) 2) (fun _ => 1) := by
  have h1 := Fl m (fun _ => 1) (fun _ => 1)
  rw [G1] at h1
  unfold Bc at h1
  have hjoin : Aa (fun _ : Fin m => (1 : QOmega)) (fun _ : Fin m => (1 : QOmega)) =
      fun _ => 1 := by
    funext k; unfold Aa; split_ifs <;> rfl
  rw [hjoin, Finset.prod_const_one, mul_one] at h1
  have hpow : (ω - 1) ^ (2 * m ^ 2) = (-ω) ^ (m ^ 2) * (3 : QOmega) ^ (m ^ 2) := by
    rw [pow_mul, ω_sub_one_sq, show -(3 : QOmega) * ω = (-ω) * (3 : QOmega) by ring, mul_pow]
  rw [hpow] at h1
  have hneω : (-ω) ^ (m ^ 2) ≠ 0 := pow_ne_zero _ (neg_ne_zero.mpr ω_ne_zero)
  have h2 : (3 : QOmega) ^ (m ^ 2) * (a (2 * m) : QOmega) =
      (3 : QOmega) ^ m * A6 (A4 (2 * m) 1) (fun _ => 1) * A6 (A4 (2 * m) 2) (fun _ => 1) := by
    apply mul_left_cancel₀ hneω
    calc (-ω) ^ (m ^ 2) * ((3 : QOmega) ^ (m ^ 2) * (a (2 * m) : QOmega))
        = (-ω) ^ (m ^ 2) * (3 : QOmega) ^ (m ^ 2) * (a (2 * m) : QOmega) := by ring
      _ = (-ω) ^ (m ^ 2) * (3 : QOmega) ^ m *
            A6 (A4 (2 * m) 1) (fun _ => 1) * A6 (A4 (2 * m) 2) (fun _ => 1) := h1
      _ = (-ω) ^ (m ^ 2) * ((3 : QOmega) ^ m *
            A6 (A4 (2 * m) 1) (fun _ => 1) * A6 (A4 (2 * m) 2) (fun _ => 1)) := by ring
  have hne3 : (3 : QOmega) ^ m ≠ 0 := pow_ne_zero _ (by norm_num)
  have hexp : m ^ 2 = m + m * (m - 1) := by
    cases m with
    | zero => simp
    | succ m' => simp; ring
  apply mul_left_cancel₀ hne3
  rw [<- mul_assoc, <- pow_add, <- hexp, h2]; ring
def A7 {m : ℕ} (y : Fin m -> QOmega) (z : QOmega) (j : Fin (2 * m + 1)) : QOmega :=
  if h1 : j.1 < m then y ⟨j.1, h1⟩
  else if h2 : j.1 = m then z
  else y ⟨2 * m - j.1, by omega⟩
lemma E0 {m : ℕ} (y : Fin m -> QOmega) (z : QOmega) (j : Fin (2 * m + 1)) :
    A7 y z j.rev = A7 y z j := by
  unfold A7
  simp only [Fin.val_rev]
  by_cases h1 : j.1 < m
  . have ha : ¬ (2 * m + 1 - (j.1 + 1) < m) := by omega
    have hb : ¬ (2 * m + 1 - (j.1 + 1) = m) := by omega
    rw [dif_pos h1, dif_neg ha, dif_neg hb]
    congr 1; ext; dsimp; omega
  . by_cases h2 : j.1 = m
    . have ha : ¬ (2 * m + 1 - (j.1 + 1) < m) := by omega
      have hb : 2 * m + 1 - (j.1 + 1) = m := by omega
      rw [dif_neg h1, dif_pos h2, dif_neg ha, dif_pos hb]
    . have ha : 2 * m + 1 - (j.1 + 1) < m := by omega
      rw [dif_neg h1, dif_neg h2, dif_pos ha]
      congr 1; ext; dsimp; omega
lemma Ce {m : ℕ} (y : Fin (m + 1) -> QOmega) (z : QOmega) :
    A7 y z 0 = y 0 := by
  unfold A7; simp
lemma Cp {m : ℕ} (y : Fin (m + 1) -> QOmega) (z : QOmega) :
    A7 y z (Fin.last (2 * (m + 1))) = y 0 := by
  have hrev : Fin.last (2 * (m + 1)) = (0 : Fin (2 * (m + 1) + 1)).rev := by
    ext; simp
  rw [hrev, E0, Ce]
lemma C8 {m : ℕ} (y : Fin (m + 1) -> QOmega) (z : QOmega)
    (j : Fin (2 * m + 1)) :
    A7 y z ⟨j.1 + 1, by omega⟩ = A7 (y ∘ Fin.succ) z j := by
  unfold A7
  by_cases h1 : j.1 < m
  . have h1' : j.1 + 1 < m + 1 := by omega
    rw [dif_pos h1', dif_pos h1]; rfl
  . by_cases h2 : j.1 = m
    . have h1' : ¬ (j.1 + 1 < m + 1) := by omega
      have h2' : j.1 + 1 = m + 1 := by omega
      rw [dif_neg h1', dif_pos h2', dif_neg h1, dif_pos h2]
    . have h1' : ¬ (j.1 + 1 < m + 1) := by omega
      have h2' : ¬ (j.1 + 1 = m + 1) := by omega
      rw [dif_neg h1', dif_neg h2', dif_neg h1, dif_neg h2]
      simp only [Function.comp_apply]
      congr 1; ext; dsimp; omega
lemma Eq {m : ℕ} (y : Fin m -> QOmega) (z : QOmega) (f : QOmega -> QOmega) :
    (∏ j : Fin (2 * m + 1), f (A7 y z j)) = f z * (∏ k : Fin m, f (y k)) ^ 2 := by
  have hmid : (⟨m, by omega⟩ : Fin (2 * m + 1)) ∈ (Finset.univ : Finset (Fin (2 * m + 1))) :=
    Finset.mem_univ _
  rw [<- Finset.mul_prod_erase _ _ hmid]
  have hfmid : f (A7 y z ⟨m, by omega⟩) = f z := by
    unfold A7; simp
  rw [hfmid, sq]
  congr 1
  have hsplit := (Finset.prod_filter_mul_prod_filter_not
    (Finset.univ.erase (⟨m, by omega⟩ : Fin (2 * m + 1)))
    (fun j : Fin (2 * m + 1) => j.1 < m) (fun j => f (A7 y z j))).symm
  rw [hsplit]
  congr 1
  . refine Finset.prod_bij (fun j hj => ⟨j.1, (Finset.mem_filter.mp hj).2⟩) ?_ ?_ ?_ ?_
    . intro _ _; exact Finset.mem_univ _
    . intro a _ b _ hab; exact Fin.ext (by simpa using congrArg Fin.val hab)
    . intro k _
      refine ⟨⟨k.1, by omega⟩, ?_, by ext; rfl⟩
      simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, and_true]
      exact ⟨fun h => by have := congrArg Fin.val h; dsimp at this; omega, k.2⟩
    . intro j hj; unfold A7; rw [dif_pos (Finset.mem_filter.mp hj).2]
  . refine Finset.prod_bij (fun j hj => ⟨2 * m - j.1, by
        have h1 := (Finset.mem_filter.mp hj).1
        have h2 := (Finset.mem_filter.mp hj).2
        have hne : j.1 ≠ m := fun h => (Finset.mem_erase.mp h1).1 (Fin.ext h)
        omega⟩) ?_ ?_ ?_ ?_
    . intro _ _; exact Finset.mem_univ _
    . intro a ha b hb hab
      have h1 := (Finset.mem_filter.mp ha).2
      have h2 := (Finset.mem_filter.mp hb).2
      have hv := congrArg Fin.val hab; dsimp at hv
      exact Fin.ext (by omega)
    . intro k _
      refine ⟨⟨2 * m - k.1, by omega⟩, ?_, by ext; dsimp; omega⟩
      simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, and_true]
      exact ⟨fun h => by have := congrArg Fin.val h; dsimp at this; omega, by omega⟩
    . intro j hj
      have h1 := (Finset.mem_filter.mp hj).1
      have h2 := (Finset.mem_filter.mp hj).2
      have hne : j.1 ≠ m := fun h => (Finset.mem_erase.mp h1).1 (Fin.ext h)
      unfold A7; rw [dif_neg h2, dif_neg hne]
def Aq {m : ℕ}
    (hT : Fin m -> Fin (2 * m + 2) -> Bool)
    (hM : Fin (m + 1) -> Bool)
    (vT : Fin (m + 1) -> Fin (2 * m + 1) -> Bool)
    (vM : Fin m -> Bool) : Prop :=
  (∀ i : Fin m, hT i 0 = false /\ hT i (Fin.last (2 * m + 1)) = true) ∧
  (hM 0 = false) ∧
  (∀ j : Fin (2 * m + 1), vT 0 j = false) ∧
  (hM (Fin.last m) = vT (Fin.last m) ⟨m, by omega⟩) ∧
  (∀ j : Fin m, vT (Fin.last m) ⟨2 * m - j.1, by omega⟩ = !(vM j))
instance {m : ℕ} (hT : Fin m -> Fin (2 * m + 2) -> Bool) (hM : Fin (m + 1) -> Bool)
    (vT : Fin (m + 1) -> Fin (2 * m + 1) -> Bool) (vM : Fin m -> Bool) :
    Decidable (Aq hT hM vT vM) :=
  inferInstanceAs (Decidable (_ /\ _ /\ _ /\ _ /\ _))
def Cd {m : ℕ}
    (hT : Fin m -> Fin (2 * m + 2) -> Bool)
    (hM : Fin (m + 1) -> Bool)
    (vT : Fin (m + 1) -> Fin (2 * m + 1) -> Bool)
    (vM : Fin m -> Bool) : Prop :=
  (∀ (i : Fin m) (j : Fin (2 * m + 1)),
    Bq (hT i j.castSucc) (hT i j.succ) (vT i.castSucc j) (vT i.succ j)) ∧
  (∀ j : Fin m,
    Bq (hM j.castSucc) (hM j.succ) (vT (Fin.last m) ⟨j.1, by omega⟩) (vM j))
instance {m : ℕ} (hT : Fin m -> Fin (2 * m + 2) -> Bool) (hM : Fin (m + 1) -> Bool)
    (vT : Fin (m + 1) -> Fin (2 * m + 1) -> Bool) (vM : Fin m -> Bool) :
    Decidable (Cd hT hM vT vM) :=
  inferInstanceAs (Decidable (_ /\ _))
def Ac {m : ℕ} (x y : Fin m -> QOmega) (z : QOmega)
    (hT : Fin m -> Fin (2 * m + 2) -> Bool) (hM : Fin (m + 1) -> Bool)
    (vT : Fin (m + 1) -> Fin (2 * m + 1) -> Bool) (vM : Fin m -> Bool) : QOmega :=
  if Aq hT hM vT vM then
    (∏ i : Fin m, ∏ j : Fin (2 * m + 1),
      W (x i) (A7 y z j) (hT i j.castSucc) (hT i j.succ) (vT i.castSucc j) (vT i.succ j)) * (∏ j : Fin m,
      W z (y j) (hM j.castSucc) (hM j.succ) (vT (Fin.last m) ⟨j.1, by omega⟩) (vM j))
  else 0
def At (m : ℕ) (x y : Fin m -> QOmega) (z : QOmega) : QOmega :=
  ∑ hT : Fin m -> Fin (2 * m + 2) -> Bool, ∑ hM : Fin (m + 1) -> Bool, ∑ vT : Fin (m + 1) -> Fin (2 * m + 1) -> Bool, ∑ vM : Fin m -> Bool, Ac x y z hT hM vT vM
def Cg (m : ℕ)
    (M : { M : Matrix (Fin (2 * m + 1)) (Fin (2 * m + 1)) ℤ // IsHalfTurnASM M }) :
    { p : ((Fin m -> Fin (2 * m + 2) -> Bool) × (Fin (m + 1) -> Bool)) ×
          ((Fin (m + 1) -> Fin (2 * m + 1) -> Bool) × (Fin m -> Bool)) //
      Aq p.1.1 p.1.2 p.2.1 p.2.2 /\ Cd p.1.1 p.1.2 p.2.1 p.2.2 } :=
    let hT : Fin m -> Fin (2 * m + 2) -> Bool := fun i j =>
      decide ((∑ k ∈ Finset.univ.filter (fun k : Fin (2 * m + 1) => k.1 < j.1),
        M.1 ⟨i.1, by omega⟩ k) = 1)
    let hM : Fin (m + 1) -> Bool := fun j =>
      decide ((∑ k ∈ Finset.univ.filter (fun k : Fin (2 * m + 1) => k.1 < j.1),
        M.1 ⟨m, by omega⟩ k) = 1)
    let vT : Fin (m + 1) -> Fin (2 * m + 1) -> Bool := fun i j =>
      decide ((∑ k ∈ Finset.univ.filter (fun k : Fin (2 * m + 1) => k.1 < i.1),
        M.1 k j) = 1)
    let vM : Fin m -> Bool := fun j =>
      decide ((∑ k ∈ Finset.univ.filter (fun k : Fin (2 * m + 1) => k.1 < m + 1),
        M.1 k ⟨j.1, by omega⟩) = 1)
    have hpref_row : ∀ (i : Fin (2 * m + 1)) (j : Fin (2 * m + 2)),
        let s := ∑ k ∈ Finset.univ.filter (fun k : Fin (2 * m + 1) => k.1 < j.1), M.1 i k
        s = 0 \/ s = 1 := by
      intro i j; rcases j with ⟨j, hj⟩
      cases j with
      | zero => left; simp
      | succ j' =>
        have hlt : j' < 2 * m + 1 := by omega
        have heq := Ah (⟨j', hlt⟩ : Fin (2 * m + 1))
        change (∑ k ∈ Finset.univ.filter (fun k : Fin (2 * m + 1) =>
            k.1 < (⟨j', hlt⟩ : Fin (2 * m + 1)).succ.1), M.1 i k) = 0 ∨
          (∑ k ∈ Finset.univ.filter (fun k : Fin (2 * m + 1) =>
            k.1 < (⟨j', hlt⟩ : Fin (2 * m + 1)).succ.1), M.1 i k) = 1
        rw [<- heq]; exact M.2.2.2.2.1 i ⟨j', hlt⟩
    have hpref_col : ∀ (i : Fin (2 * m + 2)) (j : Fin (2 * m + 1)),
        let s := ∑ k ∈ Finset.univ.filter (fun k : Fin (2 * m + 1) => k.1 < i.1), M.1 k j
        s = 0 \/ s = 1 := by
      intro i j; rcases i with ⟨i, hi⟩
      cases i with
      | zero => left; simp
      | succ i' =>
        have hlt : i' < 2 * m + 1 := by omega
        have heq := Ah (⟨i', hlt⟩ : Fin (2 * m + 1))
        change (∑ k ∈ Finset.univ.filter (fun k : Fin (2 * m + 1) =>
            k.1 < (⟨i', hlt⟩ : Fin (2 * m + 1)).succ.1), M.1 k j) = 0 ∨
          (∑ k ∈ Finset.univ.filter (fun k : Fin (2 * m + 1) =>
            k.1 < (⟨i', hlt⟩ : Fin (2 * m + 1)).succ.1), M.1 k j) = 1
        rw [<- heq]; exact M.2.2.2.2.2.1 j ⟨i', hlt⟩
    have hhT_int : ∀ (i : Fin m) (j : Fin (2 * m + 2)),
        A0 (hT i j) =
          ∑ k ∈ Finset.univ.filter (fun k : Fin (2 * m + 1) => k.1 < j.1), M.1 ⟨i.1, by omega⟩ k := by
      intro i j; rcases hpref_row ⟨i.1, by omega⟩ j with h0 | h1
      . simp [hT, A0, h0]
      . simp [hT, A0, h1]
    have hhM_int : ∀ (j : Fin (m + 1)),
        A0 (hM j) =
          ∑ k ∈ Finset.univ.filter (fun k : Fin (2 * m + 1) => k.1 < j.1), M.1 ⟨m, by omega⟩ k := by
      intro j; rcases hpref_row ⟨m, by omega⟩ ⟨j.1, by omega⟩ with h0 | h1
      . simp [hM, A0, h0]
      . simp [hM, A0, h1]
    have hvT_int : ∀ (i : Fin (m + 1)) (j : Fin (2 * m + 1)),
        A0 (vT i j) =
          ∑ k ∈ Finset.univ.filter (fun k : Fin (2 * m + 1) => k.1 < i.1), M.1 k j := by
      intro i j; rcases hpref_col ⟨i.1, by omega⟩ j with h0 | h1
      . simp [vT, A0, h0]
      . simp [vT, A0, h1]
    have hvM_int : ∀ (j : Fin m),
        A0 (vM j) =
          ∑ k ∈ Finset.univ.filter (fun k : Fin (2 * m + 1) => k.1 < m + 1),
            M.1 k ⟨j.1, by omega⟩ := by
      intro j; rcases hpref_col ⟨m + 1, by omega⟩ ⟨j.1, by omega⟩ with h0 | h1
      . dsimp only at h0; dsimp only [vM]; rw [h0]; rfl
      . dsimp only at h1; dsimp only [vM]; rw [h1]; rfl
    ⟨((hT, hM), (vT, vM)), by
      refine ⟨⟨?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_⟩⟩
      . intro i
        constructor
        . simp [hT]
        . have hf : Finset.univ.filter (fun k : Fin (2 * m + 1) =>
              k.1 < (Fin.last (2 * m + 1)).1) = Finset.univ := B1
          dsimp only [hT]; rw [hf, M.2.2.1]; rfl
      . simp [hM]
      . intro j; simp [vT]
      ·
        apply Cm
        rw [hhM_int, hvT_int]
        have hmrev : (⟨m, by omega⟩ : Fin (2 * m + 1)).rev = ⟨m, by omega⟩ := by
          ext; simp [Fin.val_rev]; omega
        have hrow_eq : (∑ k ∈ Finset.univ.filter (fun k : Fin (2 * m + 1) => k.1 < m),
            M.1 ⟨m, by omega⟩ k.rev) =
            ∑ k ∈ Finset.univ.filter (fun k : Fin (2 * m + 1) => k.1 < m),
              M.1 ⟨m, by omega⟩ k := by
          refine Finset.sum_congr rfl fun k _ => ?_
          have hsym := M.2.2.2.2.2.2 ⟨m, by omega⟩ k
          rwa [hmrev] at hsym
        have hcol_eq : (∑ k ∈ Finset.univ.filter (fun k : Fin (2 * m + 1) => k.1 < m),
            M.1 k.rev ⟨m, by omega⟩) =
            ∑ k ∈ Finset.univ.filter (fun k : Fin (2 * m + 1) => k.1 < m),
              M.1 k ⟨m, by omega⟩ := by
          refine Finset.sum_congr rfl fun k _ => ?_
          have hsym := M.2.2.2.2.2.2 k ⟨m, by omega⟩
          rwa [hmrev] at hsym
        have haddR := Bl (fun k : Fin (2 * m + 1) => M.1 ⟨m, by omega⟩ k)
          ⟨m, by omega⟩
        have haddC := Bl (fun k : Fin (2 * m + 1) => M.1 k ⟨m, by omega⟩)
          ⟨m, by omega⟩
        have hrev_m : (⟨m, by omega⟩ : Fin (2 * m + 2)).rev = ⟨m + 1, by omega⟩ := by
          ext; simp [Fin.val_rev]; omega
        rw [hrev_m, M.2.2.1 ⟨m, by omega⟩, hrow_eq] at haddR
        rw [hrev_m, M.2.2.2.1 ⟨m, by omega⟩, hcol_eq] at haddC
        have hstepR := Ai (fun k : Fin (2 * m + 1) => M.1 ⟨m, by omega⟩ k)
          ⟨m, by omega⟩
        have hstepC := Ai (fun k : Fin (2 * m + 1) => M.1 k ⟨m, by omega⟩)
          ⟨m, by omega⟩
        dsimp only [Fin.val_succ, Fin.val_castSucc] at haddR haddC hstepR hstepC
        change (∑ k ∈ Finset.univ.filter (fun k : Fin (2 * m + 1) => k.1 < m),
            M.1 ⟨m, by omega⟩ k) =
          ∑ k ∈ Finset.univ.filter (fun k : Fin (2 * m + 1) => k.1 < m), M.1 k ⟨m, by omega⟩
        linarith
      ·
        intro j
        apply Cm
        rw [Ci, hvT_int, hvM_int]
        have hjrev : (⟨j.1, by omega⟩ : Fin (2 * m + 1)).rev = ⟨2 * m - j.1, by omega⟩ := by
          ext; simp [Fin.val_rev]
        have hrev_eq : (∑ k ∈ Finset.univ.filter (fun k : Fin (2 * m + 1) => k.1 < m),
            M.1 k ⟨2 * m - j.1, by omega⟩) =
            ∑ k ∈ Finset.univ.filter (fun k : Fin (2 * m + 1) => k.1 < m),
              M.1 k.rev ⟨j.1, by omega⟩ := by
          refine Finset.sum_congr rfl fun k _ => ?_
          rw [<- hjrev]
          simpa [Fin.rev_rev] using M.2.2.2.2.2.2 k.rev ⟨j.1, by omega⟩
        have hadd := Bl (fun k : Fin (2 * m + 1) => M.1 k ⟨j.1, by omega⟩)
          ⟨m, by omega⟩
        have hrev_m : (⟨m, by omega⟩ : Fin (2 * m + 2)).rev = ⟨m + 1, by omega⟩ := by
          ext; simp [Fin.val_rev]; omega
        rw [hrev_m, M.2.2.2.1 ⟨j.1, by omega⟩] at hadd
        change (∑ k ∈ Finset.univ.filter (fun k : Fin (2 * m + 1) => k.1 < m),
            M.1 k ⟨2 * m - j.1, by omega⟩) =
          1 - ∑ k ∈ Finset.univ.filter (fun k : Fin (2 * m + 1) => k.1 < m + 1),
            M.1 k ⟨j.1, by omega⟩
        rw [hrev_eq]
        linarith
      . intro i j
        rw [Be, hhT_int, hhT_int, hvT_int, hvT_int]
        have hrow := Ai (fun k : Fin (2 * m + 1) => M.1 ⟨i.1, by omega⟩ k) j
        have hcol := Ai (fun k : Fin (2 * m + 1) => M.1 k j) ⟨i.1, by omega⟩
        change (∑ k ∈ Finset.univ.filter (fun k : Fin (2 * m + 1) => k.1 < j.succ.1),
            M.1 ⟨i.1, by omega⟩ k) - (∑ k ∈ Finset.univ.filter (fun k : Fin (2 * m + 1) => k.1 < j.castSucc.1),
            M.1 ⟨i.1, by omega⟩ k) =
          (∑ k ∈ Finset.univ.filter (fun k : Fin (2 * m + 1) =>
            k.1 < (⟨i.1, by omega⟩ : Fin (2 * m + 1)).succ.1), M.1 k j) - (∑ k ∈ Finset.univ.filter (fun k : Fin (2 * m + 1) =>
            k.1 < (⟨i.1, by omega⟩ : Fin (2 * m + 1)).castSucc.1), M.1 k j)
        rw [hrow, hcol]
      . intro j
        rw [Be, hhM_int, hhM_int, hvT_int, hvM_int]
        have hrow := Ai (fun k : Fin (2 * m + 1) => M.1 ⟨m, by omega⟩ k)
          ⟨j.1, by omega⟩
        have hcol := Ai (fun k : Fin (2 * m + 1) => M.1 k ⟨j.1, by omega⟩)
          ⟨m, by omega⟩
        change (∑ k ∈ Finset.univ.filter (fun k : Fin (2 * m + 1) =>
            k.1 < (⟨j.1, by omega⟩ : Fin (2 * m + 1)).succ.1), M.1 ⟨m, by omega⟩ k) - (∑ k ∈ Finset.univ.filter (fun k : Fin (2 * m + 1) =>
            k.1 < (⟨j.1, by omega⟩ : Fin (2 * m + 1)).castSucc.1), M.1 ⟨m, by omega⟩ k) =
          (∑ k ∈ Finset.univ.filter (fun k : Fin (2 * m + 1) =>
            k.1 < (⟨m, by omega⟩ : Fin (2 * m + 1)).succ.1), M.1 k ⟨j.1, by omega⟩) - (∑ k ∈ Finset.univ.filter (fun k : Fin (2 * m + 1) =>
            k.1 < (⟨m, by omega⟩ : Fin (2 * m + 1)).castSucc.1), M.1 k ⟨j.1, by omega⟩)
        rw [hrow, hcol]⟩
def Cf (m : ℕ)
    (p : { p : ((Fin m -> Fin (2 * m + 2) -> Bool) × (Fin (m + 1) -> Bool)) ×
          ((Fin (m + 1) -> Fin (2 * m + 1) -> Bool) × (Fin m -> Bool)) //
      Aq p.1.1 p.1.2 p.2.1 p.2.2 /\ Cd p.1.1 p.1.2 p.2.1 p.2.2 }) :
    { M : Matrix (Fin (2 * m + 1)) (Fin (2 * m + 1)) ℤ // IsHalfTurnASM M } :=
    let hT := p.1.1.1
    let hM := p.1.1.2
    let vT := p.1.2.1
    let vM := p.1.2.2
    have hhT0 : ∀ i : Fin m, hT i 0 = false := fun i => (p.2.1.1 i).1
    have hhTL : ∀ i : Fin m, hT i (Fin.last (2 * m + 1)) = true := fun i => (p.2.1.1 i).2
    have hhM0 : hM 0 = false := p.2.1.2.1
    have hvT0 : ∀ j : Fin (2 * m + 1), vT 0 j = false := p.2.1.2.2.1
    have hturn : hM (Fin.last m) = vT (Fin.last m) ⟨m, by omega⟩ := p.2.1.2.2.2.1
    have hseam : ∀ j : Fin m, vT (Fin.last m) ⟨2 * m - j.1, by omega⟩ = !(vM j) := p.2.1.2.2.2.2
    let M : Matrix (Fin (2 * m + 1)) (Fin (2 * m + 1)) ℤ := Matrix.of fun i j =>
      if hi : i.1 < m then
        A0 (hT ⟨i.1, hi⟩ j.succ) - A0 (hT ⟨i.1, hi⟩ j.castSucc)
      else if hi' : i.1 = m then
        if hj : j.1 < m then
          A0 (hM ⟨j.1 + 1, by omega⟩) - A0 (hM ⟨j.1, by omega⟩)
        else if hj' : j.1 = m then
          1 - 2 * A0 (hM (Fin.last m))
        else
          A0 (hM ⟨2 * m - j.1 + 1, by omega⟩) - A0 (hM ⟨2 * m - j.1, by omega⟩)
      else
        A0 (hT ⟨2 * m - i.1, by omega⟩ j.rev.succ) - A0 (hT ⟨2 * m - i.1, by omega⟩ j.rev.castSucc)
    have hM_ht : ∀ i j : Fin (2 * m + 1), M i.rev j.rev = M i j := by
      intro i j
      simp only [M, Matrix.of_apply, Fin.val_rev, Fin.rev_rev]
      by_cases hi : i.1 < m
      . have h1 : ¬ (2 * m + 1 - (i.1 + 1) < m) := by omega
        have h2 : ¬ (2 * m + 1 - (i.1 + 1) = m) := by omega
        rw [dif_pos hi, dif_neg h1, dif_neg h2]
        have hidx : (⟨2 * m - (2 * m + 1 - (i.1 + 1)), by omega⟩ : Fin m) = ⟨i.1, hi⟩ := by
          ext; dsimp; omega
        rw [hidx]
      . by_cases hi' : i.1 = m
        . have h1 : ¬ (2 * m + 1 - (i.1 + 1) < m) := by omega
          have h2 : 2 * m + 1 - (i.1 + 1) = m := by omega
          rw [dif_neg hi, dif_pos hi', dif_neg h1, dif_pos h2]
          by_cases hj : j.1 < m
          . have hj1 : ¬ (2 * m + 1 - (j.1 + 1) < m) := by omega
            have hj2 : ¬ (2 * m + 1 - (j.1 + 1) = m) := by omega
            rw [dif_pos hj, dif_neg hj1, dif_neg hj2]
            congr 2 <;> (congr 1; ext; dsimp; omega)
          . by_cases hj' : j.1 = m
            . have hj1 : ¬ (2 * m + 1 - (j.1 + 1) < m) := by omega
              have hj2 : 2 * m + 1 - (j.1 + 1) = m := by omega
              rw [dif_neg hj, dif_pos hj', dif_neg hj1, dif_pos hj2]
            . have hj1 : 2 * m + 1 - (j.1 + 1) < m := by omega
              rw [dif_neg hj, dif_neg hj', dif_pos hj1]
              congr 2 <;> (congr 1; ext; dsimp; omega)
        . have h1 : 2 * m + 1 - (i.1 + 1) < m := by omega
          rw [dif_neg hi, dif_neg hi', dif_pos h1]
          have hidx : (⟨2 * m + 1 - (i.1 + 1), h1⟩ : Fin m) = ⟨2 * m - i.1, by omega⟩ := by
            ext; dsimp; omega
          rw [hidx]
    have hM_col_top : ∀ (i : Fin m) (j : Fin (2 * m + 1)),
        M ⟨i.1, by omega⟩ j = A0 (vT i.succ j) - A0 (vT i.castSucc j) := by
      intro i j
      simp only [M, Matrix.of_apply, i.2, ↓reduceDIte]
      exact (Be _ _ _ _).mp (p.2.2.1 i j)
    have hM_mid_left : ∀ j : Fin m,
        M ⟨m, by omega⟩ ⟨j.1, by omega⟩ =
          A0 (vM j) - A0 (vT (Fin.last m) ⟨j.1, by omega⟩) := by
      intro j
      have h1 : ¬ (m < m) := lt_irrefl m
      simp only [M, Matrix.of_apply, h1, ↓reduceDIte, j.2]
      exact (Be _ _ _ _).mp (p.2.2.2 j)
    have hmid_row_pref : ∀ r : Fin (2 * m + 2),
        (∑ j ∈ Finset.univ.filter (fun j : Fin (2 * m + 1) => j.1 < r.1),
          M ⟨m, by omega⟩ j) =
          if hr : r.1 <= m then A0 (hM ⟨r.1, by omega⟩)
          else 1 - A0 (hM ⟨2 * m + 1 - r.1, by omega⟩) := by
      intro r
      have htop_seg : ∀ (u : Fin (m + 1)),
          (∑ j ∈ Finset.univ.filter (fun j : Fin (2 * m + 1) => j.1 < u.1),
            M ⟨m, by omega⟩ j) = A0 (hM u) := by
        intro u
        have hsub : (∑ j ∈ Finset.univ.filter (fun j : Fin (2 * m + 1) => j.1 < u.1),
            M ⟨m, by omega⟩ j) =
            ∑ j ∈ Finset.univ.filter (fun j : Fin m => j.1 < u.1),
              (A0 (hM j.succ) - A0 (hM j.castSucc)) := by
          refine Finset.sum_bij (fun j hj => ⟨j.1, by
            have := (Finset.mem_filter.mp hj).2; omega⟩) ?_ ?_ ?_ ?_
          . intro j hj; simp [(Finset.mem_filter.mp hj).2]
          . intro a _ b _ hab; exact Fin.ext (by simpa using congrArg Fin.val hab)
          . intro j hj; exact ⟨⟨j.1, by omega⟩, by simp [(Finset.mem_filter.mp hj).2], by ext; rfl⟩
          . intro j hj
            have hjm : j.1 < m := by have := (Finset.mem_filter.mp hj).2; omega
            have hnm : ¬ (m < m) := lt_irrefl m
            simp only [M, Matrix.of_apply, hnm, ↓reduceDIte, hjm]; rfl
        rw [hsub, A9 hM u, hhM0]; simp [A0]
      by_cases hr : r.1 <= m
      . rw [dif_pos hr]; exact htop_seg ⟨r.1, by omega⟩
      . rw [dif_neg hr]
        have hpart : (∑ j ∈ Finset.univ.filter (fun j : Fin (2 * m + 1) => j.1 < r.1),
            M ⟨m, by omega⟩ j) =
            (∑ j ∈ Finset.univ.filter (fun j : Fin (2 * m + 1) => j.1 < m), M ⟨m, by omega⟩ j) + M ⟨m, by omega⟩ ⟨m, by omega⟩ + (∑ j ∈ Finset.univ.filter (fun j : Fin (2 * m + 1) => m < j.1 /\ j.1 < r.1),
              M ⟨m, by omega⟩ j) := by
          have h1 : Finset.univ.filter (fun j : Fin (2 * m + 1) => j.1 < r.1) =
              insert ⟨m, by omega⟩
                ((Finset.univ.filter (fun j : Fin (2 * m + 1) => j.1 < m)) ∪
                 (Finset.univ.filter (fun j : Fin (2 * m + 1) => m < j.1 /\ j.1 < r.1))) := by
            ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Finset.mem_union]
            constructor
            . intro h; by_cases hm : j.1 = m
              . left; exact Fin.ext hm
              . right; omega
            . rintro (rfl | h | h) <;> (try dsimp) <;> omega
          rw [h1, Finset.sum_insert (by simp), Finset.sum_union]
          . ring
          . rw [Finset.disjoint_left]; intro j h1 h2
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2; omega
        have htop_m := htop_seg (Fin.last m)
        simp only [Fin.val_last] at htop_m
        rw [hpart, htop_m]
        have hcenter : M ⟨m, by omega⟩ ⟨m, by omega⟩ = 1 - 2 * A0 (hM (Fin.last m)) := by
          simp [M]
        have hright : (∑ j ∈ Finset.univ.filter (fun j : Fin (2 * m + 1) => m < j.1 /\ j.1 < r.1),
            M ⟨m, by omega⟩ j) =
            A0 (hM (Fin.last m)) - A0 (hM ⟨2 * m + 1 - r.1, by omega⟩) := by
          have hbij : (∑ j ∈ Finset.univ.filter (fun j : Fin (2 * m + 1) => m < j.1 /\ j.1 < r.1),
              M ⟨m, by omega⟩ j) =
              ∑ k ∈ Finset.univ.filter (fun k : Fin m => 2 * m + 1 - r.1 <= k.1),
                (A0 (hM k.succ) - A0 (hM k.castSucc)) := by
            refine Finset.sum_bij (fun j hj => ⟨2 * m - j.1, by
              have := (Finset.mem_filter.mp hj).2; omega⟩) ?_ ?_ ?_ ?_
            . intro j hj; have := (Finset.mem_filter.mp hj).2; simp; omega
            . intro a ha b hb hab
              have := (Finset.mem_filter.mp ha).2; have := (Finset.mem_filter.mp hb).2
              have hv := congrArg Fin.val hab; dsimp at hv; exact Fin.ext (by omega)
            . intro k hk
              have hk' := (Finset.mem_filter.mp hk).2
              refine ⟨⟨2 * m - k.1, by omega⟩, ?_, by ext; dsimp; omega⟩
              simp; omega
            . intro j hj
              have hj' := (Finset.mem_filter.mp hj).2
              have hnm : ¬ (m < m) := lt_irrefl m
              have hnj : ¬ (j.1 < m) := by omega
              have hnej : ¬ (j.1 = m) := by omega
              simp only [M, Matrix.of_apply, hnm, ↓reduceDIte, hnj, hnej]; rfl
          rw [hbij]
          have hadd := Finset.sum_filter_add_sum_filter_not Finset.univ
            (fun k : Fin m => k.1 < 2 * m + 1 - r.1)
            (fun k : Fin m => A0 (hM k.succ) - A0 (hM k.castSucc))
          have hcompl : Finset.univ.filter (fun k : Fin m => ¬ (k.1 < 2 * m + 1 - r.1)) =
              Finset.univ.filter (fun k : Fin m => 2 * m + 1 - r.1 <= k.1) := by ext k; simp
          rw [hcompl] at hadd
          have htot : (∑ k : Fin m, (A0 (hM k.succ) - A0 (hM k.castSucc))) =
              A0 (hM (Fin.last m)) - A0 (hM 0) := by
            rw [<- B1, A9 hM (Fin.last m)]
          have hpre := A9 hM ⟨2 * m + 1 - r.1, by omega⟩
          linarith
        rw [hcenter, hright]; ring
    have hcol_pref : ∀ (j : Fin (2 * m + 1)) (r : Fin (2 * m + 2)),
        (∑ i ∈ Finset.univ.filter (fun i : Fin (2 * m + 1) => i.1 < r.1), M i j) =
          if hr : r.1 <= m then A0 (vT ⟨r.1, by omega⟩ j)
          else 1 - A0 (vT ⟨2 * m + 1 - r.1, by omega⟩ j.rev) := by
      intro j r
      have htop_seg : ∀ (j' : Fin (2 * m + 1)) (u : Fin (m + 1)),
          (∑ i ∈ Finset.univ.filter (fun i : Fin (2 * m + 1) => i.1 < u.1), M i j') =
            A0 (vT u j') := by
        intro j' u
        have hsub : (∑ i ∈ Finset.univ.filter (fun i : Fin (2 * m + 1) => i.1 < u.1), M i j') =
            ∑ i ∈ Finset.univ.filter (fun i : Fin m => i.1 < u.1),
              (A0 (vT i.succ j') - A0 (vT i.castSucc j')) := by
          refine Finset.sum_bij (fun i hi => ⟨i.1, by
            have := (Finset.mem_filter.mp hi).2; omega⟩) ?_ ?_ ?_ ?_
          . intro i hi; simp [(Finset.mem_filter.mp hi).2]
          . intro a _ b _ hab; exact Fin.ext (by simpa using congrArg Fin.val hab)
          . intro i hi; exact ⟨⟨i.1, by omega⟩, by simp [(Finset.mem_filter.mp hi).2], by ext; rfl⟩
          . intro i hi; exact hM_col_top ⟨i.1, by have := (Finset.mem_filter.mp hi).2; omega⟩ j'
        rw [hsub, A9 (fun k : Fin (m + 1) => vT k j') u, hvT0 j']
        simp [A0]
      by_cases hr : r.1 <= m
      . rw [dif_pos hr]; exact htop_seg j ⟨r.1, by omega⟩
      . rw [dif_neg hr]
        have hpart : (∑ i ∈ Finset.univ.filter (fun i : Fin (2 * m + 1) => i.1 < r.1), M i j) =
            (∑ i ∈ Finset.univ.filter (fun i : Fin (2 * m + 1) => i.1 < m), M i j) + M ⟨m, by omega⟩ j + (∑ i ∈ Finset.univ.filter (fun i : Fin (2 * m + 1) => m < i.1 /\ i.1 < r.1), M i j) := by
          have h1 : Finset.univ.filter (fun i : Fin (2 * m + 1) => i.1 < r.1) =
              insert ⟨m, by omega⟩
                ((Finset.univ.filter (fun i : Fin (2 * m + 1) => i.1 < m)) ∪
                 (Finset.univ.filter (fun i : Fin (2 * m + 1) => m < i.1 /\ i.1 < r.1))) := by
            ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Finset.mem_union]
            constructor
            . intro h; by_cases hm : i.1 = m
              . left; exact Fin.ext hm
              . right; omega
            . rintro (rfl | h | h) <;> (try dsimp) <;> omega
          rw [h1, Finset.sum_insert (by simp), Finset.sum_union]
          . ring
          . rw [Finset.disjoint_left]; intro i h1 h2
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2; omega
        have hbot : (∑ i ∈ Finset.univ.filter (fun i : Fin (2 * m + 1) => m < i.1 /\ i.1 < r.1),
            M i j) =
            A0 (vT (Fin.last m) j.rev) - A0 (vT ⟨2 * m + 1 - r.1, by omega⟩ j.rev) := by
          have hbij : (∑ i ∈ Finset.univ.filter (fun i : Fin (2 * m + 1) => m < i.1 /\ i.1 < r.1),
              M i j) =
              ∑ k ∈ Finset.univ.filter (fun k : Fin m => 2 * m + 1 - r.1 <= k.1),
                (A0 (vT k.succ j.rev) - A0 (vT k.castSucc j.rev)) := by
            refine Finset.sum_bij (fun i hi => ⟨2 * m - i.1, by
              have := (Finset.mem_filter.mp hi).2; omega⟩) ?_ ?_ ?_ ?_
            . intro i hi; have := (Finset.mem_filter.mp hi).2; simp; omega
            . intro a ha b hb hab
              have := (Finset.mem_filter.mp ha).2; have := (Finset.mem_filter.mp hb).2
              have hv := congrArg Fin.val hab; dsimp at hv; exact Fin.ext (by omega)
            . intro k hk
              have hk' := (Finset.mem_filter.mp hk).2
              refine ⟨⟨2 * m - k.1, by omega⟩, ?_, by ext; dsimp; omega⟩
              simp; omega
            . intro i hi
              have hi' := (Finset.mem_filter.mp hi).2
              have hrev : i.rev = ⟨2 * m - i.1, by omega⟩ := by ext; simp [Fin.val_rev]
              rw [<- hM_ht i j, hrev]
              exact hM_col_top ⟨2 * m - i.1, by omega⟩ j.rev
          rw [hbij]
          have hadd := Finset.sum_filter_add_sum_filter_not Finset.univ
            (fun k : Fin m => k.1 < 2 * m + 1 - r.1)
            (fun k : Fin m => A0 (vT k.succ j.rev) - A0 (vT k.castSucc j.rev))
          have hcompl : Finset.univ.filter (fun k : Fin m => ¬ (k.1 < 2 * m + 1 - r.1)) =
              Finset.univ.filter (fun k : Fin m => 2 * m + 1 - r.1 <= k.1) := by ext k; simp
          rw [hcompl] at hadd
          have htot : (∑ k : Fin m, (A0 (vT k.succ j.rev) - A0 (vT k.castSucc j.rev))) =
              A0 (vT (Fin.last m) j.rev) - A0 (vT 0 j.rev) := by
            rw [<- B1, A9 (fun k : Fin (m + 1) => vT k j.rev) (Fin.last m)]
          have hpre := A9 (fun k : Fin (m + 1) => vT k j.rev)
            ⟨2 * m + 1 - r.1, by omega⟩
          linarith
        have hmid_sum : A0 (vT (Fin.last m) j) + M ⟨m, by omega⟩ j + A0 (vT (Fin.last m) j.rev) = 1 := by
          by_cases hj : j.1 < m
          . have hrev : j.rev = ⟨2 * m - j.1, by omega⟩ := by ext; simp [Fin.val_rev]
            rw [hrev, hseam ⟨j.1, hj⟩, Ci]
            have hm := hM_mid_left ⟨j.1, hj⟩
            change A0 (vT (Fin.last m) ⟨j.1, by omega⟩) + M ⟨m, by omega⟩ ⟨j.1, by omega⟩ + (1 - A0 (vM ⟨j.1, hj⟩)) = 1
            linarith
          . by_cases hj' : j.1 = m
            . have hjm : j = ⟨m, by omega⟩ := Fin.ext hj'
              have hrev : j.rev = ⟨m, by omega⟩ := by ext; simp [Fin.val_rev, hj']; omega
              rw [hrev]
              have hv_eq : vT (Fin.last m) j = vT (Fin.last m) ⟨m, by omega⟩ := congrArg _ hjm
              have hM_eq : M ⟨m, by omega⟩ j = M ⟨m, by omega⟩ ⟨m, by omega⟩ := congrArg _ hjm
              rw [hv_eq, hM_eq]
              have hcenter : M ⟨m, by omega⟩ ⟨m, by omega⟩ =
                  1 - 2 * A0 (hM (Fin.last m)) := by simp [M]
              rw [hcenter, hturn]; ring
            . have hrev_lt : j.rev.1 < m := by simp [Fin.val_rev]; omega
              have hj_eq : j = ⟨2 * m - j.rev.1, by omega⟩ := by ext; simp [Fin.val_rev]; omega
              have hsym : M ⟨m, by omega⟩ j = M ⟨m, by omega⟩ j.rev := by
                have hmrev : (⟨m, by omega⟩ : Fin (2 * m + 1)).rev = ⟨m, by omega⟩ := by
                  ext; simp [Fin.val_rev]; omega
                have hs := hM_ht ⟨m, by omega⟩ j
                rw [hmrev] at hs
                exact hs.symm
              have hseam_j : vT (Fin.last m) j = !(vM ⟨j.rev.1, hrev_lt⟩) :=
                (congrArg (vT (Fin.last m)) hj_eq).trans (hseam ⟨j.rev.1, hrev_lt⟩)
              have hm : M ⟨m, by omega⟩ j.rev =
                  A0 (vM ⟨j.rev.1, hrev_lt⟩) - A0 (vT (Fin.last m) j.rev) :=
                hM_mid_left ⟨j.rev.1, hrev_lt⟩
              rw [hseam_j, Ci, hsym, hm]; ring
        have htop_m := htop_seg j (Fin.last m)
        simp only [Fin.val_last] at htop_m
        rw [hpart, htop_m, hbot]
        linarith
    ⟨M, by
      refine ⟨?_, ?_, ?_, ?_, ?_, hM_ht⟩
      . intro i j
        simp only [M, Matrix.of_apply]
        split_ifs
        . exact C0 _ _
        . exact C0 _ _
        . cases hM (Fin.last m) <;> simp [A0]
        . exact C0 _ _
        . exact C0 _ _
      . intro i
        by_cases hi : i.1 < m
        . have hrow : ∀ j : Fin (2 * m + 1), M i j =
              A0 (hT ⟨i.1, hi⟩ j.succ) - A0 (hT ⟨i.1, hi⟩ j.castSucc) := fun j => by
            simp only [M, Matrix.of_apply, hi, ↓reduceDIte]
          simp_rw [hrow]
          rw [<- B1, A9, hhT0 ⟨i.1, hi⟩, hhTL ⟨i.1, hi⟩]
          simp [A0]
        . by_cases hi' : i.1 = m
          . have him : i = ⟨m, by omega⟩ := Fin.ext hi'
            rw [him, <- B1, hmid_row_pref (Fin.last (2 * m + 1))]
            have hnot : ¬ ((Fin.last (2 * m + 1)).1 <= m) := by simp; omega
            rw [dif_neg hnot]
            have hz : (⟨2 * m + 1 - (Fin.last (2 * m + 1)).1, by omega⟩ : Fin (m + 1)) = 0 := by
              ext; simp
            rw [hz, hhM0]; simp [A0]
          . have hrev : i.rev.1 < m := by simp [Fin.val_rev]; omega
            have hsum : (∑ j : Fin (2 * m + 1), M i j) = ∑ j : Fin (2 * m + 1), M i.rev j := by
              refine Finset.sum_bij (fun j _ => j.rev) (fun _ _ => Finset.mem_univ _)
                (fun _ _ _ _ h => Fin.rev_injective h)
                (fun j _ => ⟨j.rev, Finset.mem_univ _, Fin.rev_rev j⟩)
                (fun j _ => (hM_ht i j).symm)
            rw [hsum]
            have hrow : ∀ j : Fin (2 * m + 1), M i.rev j =
                A0 (hT ⟨i.rev.1, hrev⟩ j.succ) - A0 (hT ⟨i.rev.1, hrev⟩ j.castSucc) :=
              fun j => by simp only [M, Matrix.of_apply, hrev, ↓reduceDIte]
            simp_rw [hrow]
            rw [<- B1, A9, hhT0 ⟨i.rev.1, hrev⟩, hhTL ⟨i.rev.1, hrev⟩]
            simp [A0]
      . intro j
        rw [<- B1, hcol_pref j (Fin.last (2 * m + 1))]
        have hnot : ¬ ((Fin.last (2 * m + 1)).1 <= m) := by simp; omega
        rw [dif_neg hnot]
        have hz : (⟨2 * m + 1 - (Fin.last (2 * m + 1)).1, by omega⟩ : Fin (m + 1)) = 0 := by
          ext; simp
        rw [hz, hvT0 j.rev]; simp [A0]
      . intro i k
        rw [Ah]
        by_cases hi : i.1 < m
        . have hrow : ∀ j : Fin (2 * m + 1), M i j =
              A0 (hT ⟨i.1, hi⟩ j.succ) - A0 (hT ⟨i.1, hi⟩ j.castSucc) := fun j => by
            simp only [M, Matrix.of_apply, hi, ↓reduceDIte]
          simp_rw [hrow]
          rw [A9, hhT0 ⟨i.1, hi⟩]
          cases hT ⟨i.1, hi⟩ k.succ <;> simp [A0]
        . by_cases hi' : i.1 = m
          . have him : i = ⟨m, by omega⟩ := Fin.ext hi'
            rw [him, hmid_row_pref k.succ]
            split_ifs
            . cases hM ⟨k.succ.1, by omega⟩ <;> simp [A0]
            . cases hM ⟨2 * m + 1 - k.succ.1, by omega⟩ <;> simp [A0]
          . have hrev : i.rev.1 < m := by simp [Fin.val_rev]; omega
            have hrow : ∀ j : Fin (2 * m + 1), M i j = M i.rev j.rev := fun j => (hM_ht i j).symm
            simp_rw [hrow]
            have hadd := Bl (fun j : Fin (2 * m + 1) => M i.rev j) k.succ
            have htot : ∑ j : Fin (2 * m + 1), M i.rev j = 1 := by
              have hrow' : ∀ j : Fin (2 * m + 1), M i.rev j =
                  A0 (hT ⟨i.rev.1, hrev⟩ j.succ) - A0 (hT ⟨i.rev.1, hrev⟩ j.castSucc) :=
                fun j => by simp only [M, Matrix.of_apply, hrev, ↓reduceDIte]
              simp_rw [hrow']
              rw [<- B1, A9, hhT0 ⟨i.rev.1, hrev⟩, hhTL ⟨i.rev.1, hrev⟩]
              simp [A0]
            have hother : (∑ j ∈ Finset.univ.filter (fun j : Fin (2 * m + 1) => j.1 < k.succ.rev.1),
                M i.rev j) = A0 (hT ⟨i.rev.1, hrev⟩ k.succ.rev) := by
              have hrow' : ∀ j : Fin (2 * m + 1), M i.rev j =
                  A0 (hT ⟨i.rev.1, hrev⟩ j.succ) - A0 (hT ⟨i.rev.1, hrev⟩ j.castSucc) :=
                fun j => by simp only [M, Matrix.of_apply, hrev, ↓reduceDIte]
              simp_rw [hrow']
              rw [A9, hhT0 ⟨i.rev.1, hrev⟩]
              simp [A0]
            rw [htot, hother] at hadd
            cases hT ⟨i.rev.1, hrev⟩ k.succ.rev <;> simp [A0] at hadd ⊢ <;> omega
      . intro j k
        rw [Ah, hcol_pref j k.succ]
        split_ifs
        . cases vT ⟨k.succ.1, by omega⟩ j <;> simp [A0]
        . cases vT ⟨2 * m + 1 - k.succ.1, by omega⟩ j.rev <;> simp [A0]⟩
lemma E2 (m : ℕ)
    (M : { M : Matrix (Fin (2 * m + 1)) (Fin (2 * m + 1)) ℤ // IsHalfTurnASM M }) :
    Cf m (Cg m M) = M := by
    ext i j
    dsimp only [Cf, Cg]
    have hpref_row : ∀ (r : Fin (2 * m + 1)) (c : Fin (2 * m + 2)),
        let s := ∑ k ∈ Finset.univ.filter (fun k : Fin (2 * m + 1) => k.1 < c.1), M.1 r k
        s = 0 \/ s = 1 := by
      intro r c; rcases c with ⟨c, hc⟩
      cases c with
      | zero => left; simp
      | succ c' =>
        have hlt : c' < 2 * m + 1 := by omega
        have heq := Ah (⟨c', hlt⟩ : Fin (2 * m + 1))
        change (∑ k ∈ Finset.univ.filter (fun k : Fin (2 * m + 1) =>
            k.1 < (⟨c', hlt⟩ : Fin (2 * m + 1)).succ.1), M.1 r k) = 0 ∨
          (∑ k ∈ Finset.univ.filter (fun k : Fin (2 * m + 1) =>
            k.1 < (⟨c', hlt⟩ : Fin (2 * m + 1)).succ.1), M.1 r k) = 1
        rw [<- heq]; exact M.2.2.2.2.1 r ⟨c', hlt⟩
    have hh_int : ∀ (r : Fin (2 * m + 1)) (c : Fin (2 * m + 2)),
        A0 (decide ((∑ k ∈ Finset.univ.filter (fun k : Fin (2 * m + 1) => k.1 < c.1),
          M.1 r k) = 1)) =
        ∑ k ∈ Finset.univ.filter (fun k : Fin (2 * m + 1) => k.1 < c.1), M.1 r k := by
      intro r c; rcases hpref_row r c with h0 | h1
      . simp [A0, h0]
      . simp [A0, h1]
    simp only [Matrix.of_apply]
    by_cases hi : i.1 < m
    . rw [dif_pos hi, hh_int, hh_int, Ai]
    . by_cases hi' : i.1 = m
      . rw [dif_neg hi, dif_pos hi']
        have him : i = ⟨m, by omega⟩ := Fin.ext hi'
        rw [him]
        by_cases hj : j.1 < m
        . rw [dif_pos hj, hh_int ⟨m, by omega⟩ ⟨j.1 + 1, by omega⟩, hh_int ⟨m, by omega⟩ ⟨j.1, by omega⟩]
          simpa using Ai (fun k : Fin (2 * m + 1) => M.1 ⟨m, by omega⟩ k) j
        . by_cases hj' : j.1 = m
          . rw [dif_neg hj, dif_pos hj']
            have hh_m := hh_int ⟨m, by omega⟩ ⟨m, by omega⟩
            dsimp only at hh_m
            simp only [Fin.val_last]
            rw [hh_m]
            have hjm : j = ⟨m, by omega⟩ := Fin.ext hj'
            have hMj : M.1 ⟨m, by omega⟩ j = M.1 ⟨m, by omega⟩ ⟨m, by omega⟩ :=
              congrArg (M.1 ⟨m, by omega⟩) hjm
            rw [hMj]
            have hmrev : (⟨m, by omega⟩ : Fin (2 * m + 1)).rev = ⟨m, by omega⟩ := by
              ext; simp [Fin.val_rev]; omega
            have hrow_eq : (∑ k ∈ Finset.univ.filter (fun k : Fin (2 * m + 1) => k.1 < m),
                M.1 ⟨m, by omega⟩ k.rev) =
                ∑ k ∈ Finset.univ.filter (fun k : Fin (2 * m + 1) => k.1 < m),
                  M.1 ⟨m, by omega⟩ k := by
              refine Finset.sum_congr rfl fun k _ => ?_
              have hsym := M.2.2.2.2.2.2 ⟨m, by omega⟩ k; rwa [hmrev] at hsym
            have hadd := Bl (fun k : Fin (2 * m + 1) => M.1 ⟨m, by omega⟩ k)
              ⟨m, by omega⟩
            have hrev_m : (⟨m, by omega⟩ : Fin (2 * m + 2)).rev = ⟨m + 1, by omega⟩ := by
              ext; simp [Fin.val_rev]; omega
            rw [hrev_m, M.2.2.1 ⟨m, by omega⟩, hrow_eq] at hadd
            have hstep := Ai (fun k : Fin (2 * m + 1) => M.1 ⟨m, by omega⟩ k)
              ⟨m, by omega⟩
            dsimp only [Fin.val_succ, Fin.val_castSucc] at hstep hadd ⊢; linarith
          . rw [dif_neg hj, dif_neg hj', hh_int ⟨m, by omega⟩ ⟨2 * m - j.1 + 1, by omega⟩, hh_int ⟨m, by omega⟩ ⟨2 * m - j.1, by omega⟩]
            have hrev : j.rev = ⟨2 * m - j.1, by omega⟩ := by ext; simp [Fin.val_rev]
            have hsub := Ai (fun k : Fin (2 * m + 1) => M.1 ⟨m, by omega⟩ k) j.rev
            have hsym := M.2.2.2.2.2.2 ⟨m, by omega⟩ j
            have hmrev : (⟨m, by omega⟩ : Fin (2 * m + 1)).rev = ⟨m, by omega⟩ := by
              ext; simp [Fin.val_rev]; omega
            rw [hmrev] at hsym
            rw [<- hsym]
            simpa [hrev] using hsub
      . rw [dif_neg hi, dif_neg hi', hh_int, hh_int, Ai]
        have hrev : i.rev = ⟨2 * m - i.1, by omega⟩ := by ext; simp [Fin.val_rev]
        rw [<- hrev]
        exact M.2.2.2.2.2.2 i j
lemma Dw (m : ℕ)
    (p : { p : ((Fin m -> Fin (2 * m + 2) -> Bool) × (Fin (m + 1) -> Bool)) ×
          ((Fin (m + 1) -> Fin (2 * m + 1) -> Bool) × (Fin m -> Bool)) //
      Aq p.1.1 p.1.2 p.2.1 p.2.2 /\ Cd p.1.1 p.1.2 p.2.1 p.2.2 }) :
    Cg m (Cf m p) = p := by
    apply Subtype.ext
    dsimp only [Cg, Cf]
    apply Prod.ext
    . apply Prod.ext
      . funext i j
        dsimp only
        simp only [Matrix.of_apply]
        have hrow : ∀ k : Fin (2 * m + 1),
            (if hi : i.1 < m then
              A0 (p.1.1.1 ⟨i.1, hi⟩ k.succ) - A0 (p.1.1.1 ⟨i.1, hi⟩ k.castSucc)
            else if hi' : i.1 = m then
              if hj : k.1 < m then
                A0 (p.1.1.2 ⟨k.1 + 1, by omega⟩) - A0 (p.1.1.2 ⟨k.1, by omega⟩)
              else if hj' : k.1 = m then 1 - 2 * A0 (p.1.1.2 (Fin.last m))
              else A0 (p.1.1.2 ⟨2 * m - k.1 + 1, by omega⟩) - A0 (p.1.1.2 ⟨2 * m - k.1, by omega⟩)
            else
              A0 (p.1.1.1 ⟨2 * m - i.1, by omega⟩ k.rev.succ) - A0 (p.1.1.1 ⟨2 * m - i.1, by omega⟩ k.rev.castSucc)) =
            A0 (p.1.1.1 i k.succ) - A0 (p.1.1.1 i k.castSucc) := fun k => by
          rw [dif_pos i.2]
        have hval : (∑ k ∈ Finset.univ.filter (fun k : Fin (2 * m + 1) => k.1 < j.1),
            (if hi : i.1 < m then
              A0 (p.1.1.1 ⟨i.1, hi⟩ k.succ) - A0 (p.1.1.1 ⟨i.1, hi⟩ k.castSucc)
            else if hi' : i.1 = m then
              if hj : k.1 < m then
                A0 (p.1.1.2 ⟨k.1 + 1, by omega⟩) - A0 (p.1.1.2 ⟨k.1, by omega⟩)
              else if hj' : k.1 = m then 1 - 2 * A0 (p.1.1.2 (Fin.last m))
              else A0 (p.1.1.2 ⟨2 * m - k.1 + 1, by omega⟩) - A0 (p.1.1.2 ⟨2 * m - k.1, by omega⟩)
            else
              A0 (p.1.1.1 ⟨2 * m - i.1, by omega⟩ k.rev.succ) - A0 (p.1.1.1 ⟨2 * m - i.1, by omega⟩ k.rev.castSucc))) =
            A0 (p.1.1.1 i j) := by
          simp_rw [hrow, A9, (p.2.1.1 i).1]; simp [A0]
        simp only [hval]; cases p.1.1.1 i j <;> simp [A0]
      . funext j
        dsimp only
        simp only [Matrix.of_apply, lt_irrefl, ↓reduceDIte]
        have hsum : (∑ k ∈ Finset.univ.filter (fun k : Fin (2 * m + 1) => k.1 < j.1),
            (if hj : k.1 < m then
              A0 (p.1.1.2 ⟨k.1 + 1, by omega⟩) - A0 (p.1.1.2 ⟨k.1, by omega⟩)
            else if hj' : k.1 = m then 1 - 2 * A0 (p.1.1.2 (Fin.last m))
            else A0 (p.1.1.2 ⟨2 * m - k.1 + 1, by omega⟩) - A0 (p.1.1.2 ⟨2 * m - k.1, by omega⟩))) =
            A0 (p.1.1.2 j) := by
          have hbij : (∑ k ∈ Finset.univ.filter (fun k : Fin (2 * m + 1) => k.1 < j.1),
              (if hj : k.1 < m then
                A0 (p.1.1.2 ⟨k.1 + 1, by omega⟩) - A0 (p.1.1.2 ⟨k.1, by omega⟩)
              else if hj' : k.1 = m then 1 - 2 * A0 (p.1.1.2 (Fin.last m))
              else A0 (p.1.1.2 ⟨2 * m - k.1 + 1, by omega⟩) - A0 (p.1.1.2 ⟨2 * m - k.1, by omega⟩))) =
              ∑ k ∈ Finset.univ.filter (fun k : Fin m => k.1 < j.1),
                (A0 (p.1.1.2 k.succ) - A0 (p.1.1.2 k.castSucc)) := by
            refine Finset.sum_bij (fun k hk => ⟨k.1, by
              have := (Finset.mem_filter.mp hk).2; omega⟩) ?_ ?_ ?_ ?_
            . intro k hk; simp [(Finset.mem_filter.mp hk).2]
            . intro a _ b _ hab; exact Fin.ext (by simpa using congrArg Fin.val hab)
            . intro k hk; exact ⟨⟨k.1, by omega⟩, by simp [(Finset.mem_filter.mp hk).2], by ext; rfl⟩
            . intro k hk
              have hkm : k.1 < m := by have := (Finset.mem_filter.mp hk).2; omega
              rw [dif_pos hkm]; rfl
          rw [hbij, A9 p.1.1.2 j, p.2.1.2.1]; simp [A0]
        have hdec : ∀ (n : ℤ) (b : Bool), n = A0 b -> decide (n = 1) = b := by
          intro n b h; subst h; cases b <;> rfl
        exact hdec _ _ hsum
    . apply Prod.ext
      . funext i j
        dsimp only
        simp only [Matrix.of_apply]
        have hsum : (∑ k ∈ Finset.univ.filter (fun k : Fin (2 * m + 1) => k.1 < i.1),
            (if hi : k.1 < m then
              A0 (p.1.1.1 ⟨k.1, hi⟩ j.succ) - A0 (p.1.1.1 ⟨k.1, hi⟩ j.castSucc)
            else if hi' : k.1 = m then
              if hj : j.1 < m then
                A0 (p.1.1.2 ⟨j.1 + 1, by omega⟩) - A0 (p.1.1.2 ⟨j.1, by omega⟩)
              else if hj' : j.1 = m then 1 - 2 * A0 (p.1.1.2 (Fin.last m))
              else A0 (p.1.1.2 ⟨2 * m - j.1 + 1, by omega⟩) - A0 (p.1.1.2 ⟨2 * m - j.1, by omega⟩)
            else
              A0 (p.1.1.1 ⟨2 * m - k.1, by omega⟩ j.rev.succ) - A0 (p.1.1.1 ⟨2 * m - k.1, by omega⟩ j.rev.castSucc))) =
            A0 (p.1.2.1 i j) := by
          have hbij : (∑ k ∈ Finset.univ.filter (fun k : Fin (2 * m + 1) => k.1 < i.1),
              (if hi : k.1 < m then
                A0 (p.1.1.1 ⟨k.1, hi⟩ j.succ) - A0 (p.1.1.1 ⟨k.1, hi⟩ j.castSucc)
              else if hi' : k.1 = m then
                if hj : j.1 < m then
                  A0 (p.1.1.2 ⟨j.1 + 1, by omega⟩) - A0 (p.1.1.2 ⟨j.1, by omega⟩)
                else if hj' : j.1 = m then 1 - 2 * A0 (p.1.1.2 (Fin.last m))
                else A0 (p.1.1.2 ⟨2 * m - j.1 + 1, by omega⟩) - A0 (p.1.1.2 ⟨2 * m - j.1, by omega⟩)
              else
                A0 (p.1.1.1 ⟨2 * m - k.1, by omega⟩ j.rev.succ) - A0 (p.1.1.1 ⟨2 * m - k.1, by omega⟩ j.rev.castSucc))) =
              ∑ k ∈ Finset.univ.filter (fun k : Fin m => k.1 < i.1),
                (A0 (p.1.2.1 k.succ j) - A0 (p.1.2.1 k.castSucc j)) := by
            refine Finset.sum_bij (fun k hk => ⟨k.1, by
              have := (Finset.mem_filter.mp hk).2; omega⟩) ?_ ?_ ?_ ?_
            . intro k hk; simp [(Finset.mem_filter.mp hk).2]
            . intro a _ b _ hab; exact Fin.ext (by simpa using congrArg Fin.val hab)
            . intro k hk; exact ⟨⟨k.1, by omega⟩, by simp [(Finset.mem_filter.mp hk).2], by ext; rfl⟩
            . intro k hk
              have hkm : k.1 < m := by have := (Finset.mem_filter.mp hk).2; omega
              rw [dif_pos hkm]
              exact (Be _ _ _ _).mp (p.2.2.1 ⟨k.1, hkm⟩ j)
          rw [hbij, A9 (fun k : Fin (m + 1) => p.1.2.1 k j) i, p.2.1.2.2.1 j]
          simp [A0]
        simp only [hsum]; cases p.1.2.1 i j <;> simp [A0]
      . funext j
        dsimp only
        simp only [Matrix.of_apply]
        have hsum : (∑ k ∈ Finset.univ.filter (fun k : Fin (2 * m + 1) => k.1 < m + 1),
            (if hi : k.1 < m then
              A0 (p.1.1.1 ⟨k.1, hi⟩ (⟨j.1, by omega⟩ : Fin (2 * m + 1)).succ) - A0 (p.1.1.1 ⟨k.1, hi⟩ (⟨j.1, by omega⟩ : Fin (2 * m + 1)).castSucc)
            else if hi' : k.1 = m then
              if hj : j.1 < m then
                A0 (p.1.1.2 ⟨j.1 + 1, by omega⟩) - A0 (p.1.1.2 ⟨j.1, by omega⟩)
              else if hj' : j.1 = m then 1 - 2 * A0 (p.1.1.2 (Fin.last m))
              else A0 (p.1.1.2 ⟨2 * m - j.1 + 1, by omega⟩) - A0 (p.1.1.2 ⟨2 * m - j.1, by omega⟩)
            else
              A0 (p.1.1.1 ⟨2 * m - k.1, by omega⟩ (⟨j.1, by omega⟩ : Fin (2 * m + 1)).rev.succ) - A0 (p.1.1.1 ⟨2 * m - k.1, by omega⟩ (⟨j.1, by omega⟩ : Fin (2 * m + 1)).rev.castSucc))) =
            A0 (p.1.2.2 j) := by
          have hsplit : Finset.univ.filter (fun k : Fin (2 * m + 1) => k.1 < m + 1) =
              insert ⟨m, by omega⟩
                (Finset.univ.filter (fun k : Fin (2 * m + 1) => k.1 < m)) := by
            ext k; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
            constructor
            . intro hk; by_cases hm : k.1 = m
              . left; exact Fin.ext hm
              . right; omega
            . rintro (rfl | hk) <;> (try dsimp) <;> omega
          rw [hsplit, Finset.sum_insert (by simp)]
          have htop : (∑ k ∈ Finset.univ.filter (fun k : Fin (2 * m + 1) => k.1 < m),
              (if hi : k.1 < m then
                A0 (p.1.1.1 ⟨k.1, hi⟩ (⟨j.1, by omega⟩ : Fin (2 * m + 1)).succ) - A0 (p.1.1.1 ⟨k.1, hi⟩ (⟨j.1, by omega⟩ : Fin (2 * m + 1)).castSucc)
              else if hi' : k.1 = m then
                if hj : j.1 < m then
                  A0 (p.1.1.2 ⟨j.1 + 1, by omega⟩) - A0 (p.1.1.2 ⟨j.1, by omega⟩)
                else if hj' : j.1 = m then 1 - 2 * A0 (p.1.1.2 (Fin.last m))
                else A0 (p.1.1.2 ⟨2 * m - j.1 + 1, by omega⟩) - A0 (p.1.1.2 ⟨2 * m - j.1, by omega⟩)
              else
                A0 (p.1.1.1 ⟨2 * m - k.1, by omega⟩ (⟨j.1, by omega⟩ : Fin (2 * m + 1)).rev.succ) - A0 (p.1.1.1 ⟨2 * m - k.1, by omega⟩ (⟨j.1, by omega⟩ : Fin (2 * m + 1)).rev.castSucc))) =
              A0 (p.1.2.1 (Fin.last m) ⟨j.1, by omega⟩) := by
            have hbij : (∑ k ∈ Finset.univ.filter (fun k : Fin (2 * m + 1) => k.1 < m),
                (if hi : k.1 < m then
                  A0 (p.1.1.1 ⟨k.1, hi⟩ (⟨j.1, by omega⟩ : Fin (2 * m + 1)).succ) - A0 (p.1.1.1 ⟨k.1, hi⟩ (⟨j.1, by omega⟩ : Fin (2 * m + 1)).castSucc)
                else if hi' : k.1 = m then
                  if hj : j.1 < m then
                    A0 (p.1.1.2 ⟨j.1 + 1, by omega⟩) - A0 (p.1.1.2 ⟨j.1, by omega⟩)
                  else if hj' : j.1 = m then 1 - 2 * A0 (p.1.1.2 (Fin.last m))
                  else A0 (p.1.1.2 ⟨2 * m - j.1 + 1, by omega⟩) - A0 (p.1.1.2 ⟨2 * m - j.1, by omega⟩)
                else
                  A0 (p.1.1.1 ⟨2 * m - k.1, by omega⟩ (⟨j.1, by omega⟩ : Fin (2 * m + 1)).rev.succ) - A0 (p.1.1.1 ⟨2 * m - k.1, by omega⟩ (⟨j.1, by omega⟩ : Fin (2 * m + 1)).rev.castSucc))) =
                ∑ k ∈ Finset.univ.filter (fun k : Fin m => k.1 < (Fin.last m).1),
                  (A0 (p.1.2.1 k.succ ⟨j.1, by omega⟩) - A0 (p.1.2.1 k.castSucc ⟨j.1, by omega⟩)) := by
              refine Finset.sum_bij (fun k hk => ⟨k.1, (Finset.mem_filter.mp hk).2⟩) ?_ ?_ ?_ ?_
              . intro _ _; simp
              . intro a _ b _ hab; exact Fin.ext (by simpa using congrArg Fin.val hab)
              . intro k _; exact ⟨⟨k.1, by omega⟩, by simp [k.2], by ext; rfl⟩
              . intro k hk
                have hkm : k.1 < m := (Finset.mem_filter.mp hk).2
                rw [dif_pos hkm]
                exact (Be _ _ _ _).mp (p.2.2.1 ⟨k.1, hkm⟩ ⟨j.1, by omega⟩)
            rw [hbij, A9 (fun k : Fin (m + 1) =>
              p.1.2.1 k ⟨j.1, by omega⟩) (Fin.last m), p.2.1.2.2.1 ⟨j.1, by omega⟩]
            simp [A0]
          rw [htop, dif_neg (lt_irrefl m), dif_pos rfl, dif_pos j.2]
          have hice := (Be _ _ _ _).mp (p.2.2.2 j)
          change (A0 (p.1.1.2 j.succ) - A0 (p.1.1.2 j.castSucc)) + A0 (p.1.2.1 (Fin.last m) ⟨j.1, by omega⟩) = A0 (p.1.2.2 j)
          linarith
        simp only [hsum]; cases p.1.2.2 j <;> simp [A0]
def Fq (m : ℕ) :
    { M : Matrix (Fin (2 * m + 1)) (Fin (2 * m + 1)) ℤ // IsHalfTurnASM M } ≃
    { p : ((Fin m -> Fin (2 * m + 2) -> Bool) × (Fin (m + 1) -> Bool)) ×
          ((Fin (m + 1) -> Fin (2 * m + 1) -> Bool) × (Fin m -> Bool)) //
      Aq p.1.1 p.1.2 p.2.1 p.2.2 /\ Cd p.1.1 p.1.2 p.2.1 p.2.2 } where
  toFun := Cg m
  invFun := Cf m
  left_inv := E2 m
  right_inv := Dw m
lemma G4 (m : ℕ) :
    At m (fun _ => 1) (fun _ => 1) 1 =
      (ω - 1) ^ (2 * m * (m + 1)) * (a (2 * m + 1) : QOmega) := by
  have hcol1 : ∀ j : Fin (2 * m + 1), A7 (fun _ : Fin m => (1 : QOmega)) 1 j = 1 := fun j => by
    unfold A7; split_ifs <;> rfl
  have hwt : ∀ hT hM vT vM,
      Ac (fun _ : Fin m => (1 : QOmega)) (fun _ : Fin m => (1 : QOmega)) 1 hT hM vT vM =
        if Aq hT hM vT vM /\ Cd hT hM vT vM then (ω - 1) ^ (2 * m * (m + 1)) else 0 := by
    intro hT hM vT vM
    unfold Ac
    simp_rw [hcol1, Fm]
    by_cases hb : Aq hT hM vT vM
    . rw [if_pos hb]
      by_cases hi : Cd hT hM vT vM
      . rw [if_pos ⟨hb, hi⟩]
        have h1 : ∀ (i : Fin m) (j : Fin (2 * m + 1)),
            (if Bq (hT i j.castSucc) (hT i j.succ) (vT i.castSucc j) (vT i.succ j) then
              ω - 1 else 0) = ω - 1 := fun i j => if_pos (hi.1 i j)
        have h2 : ∀ j : Fin m,
            (if Bq (hM j.castSucc) (hM j.succ) (vT (Fin.last m) ⟨j.1, by omega⟩) (vM j) then
              ω - 1 else 0) = ω - 1 := fun j => if_pos (hi.2 j)
        simp_rw [h1, h2, Finset.prod_const, Finset.card_univ, Fintype.card_fin, <- pow_mul, <- pow_add]
        congr 1; ring
      . rw [if_neg (fun hc => hi hc.2)]
        unfold Cd at hi
        push Not at hi
        by_cases h1 : ∀ (i : Fin m) (j : Fin (2 * m + 1)),
            Bq (hT i j.castSucc) (hT i j.succ) (vT i.castSucc j) (vT i.succ j)
        . rcases hi h1 with ⟨j0, hj0⟩
          have hz : (∏ j : Fin m, if Bq (hM j.castSucc) (hM j.succ)
              (vT (Fin.last m) ⟨j.1, by omega⟩) (vM j) then ω - 1 else 0) = 0 :=
            Finset.prod_eq_zero (Finset.mem_univ j0) (if_neg hj0)
          rw [hz, mul_zero]
        . push Not at h1
          rcases h1 with ⟨i0, j0, hij0⟩
          rw [Finset.prod_eq_zero (Finset.mem_univ i0)
            (Finset.prod_eq_zero (Finset.mem_univ j0) (if_neg hij0)), zero_mul]
    . rw [if_neg hb, if_neg (fun hc => hb hc.1)]
  unfold At
  simp_rw [hwt]
  let A := (Fin m -> Fin (2 * m + 2) -> Bool) × (Fin (m + 1) -> Bool)
  let B := (Fin (m + 1) -> Fin (2 * m + 1) -> Bool) × (Fin m -> Bool)
  have hpack : (∑ hT : Fin m -> Fin (2 * m + 2) -> Bool, ∑ hM : Fin (m + 1) -> Bool, ∑ vT : Fin (m + 1) -> Fin (2 * m + 1) -> Bool, ∑ vM : Fin m -> Bool,
        if Aq hT hM vT vM /\ Cd hT hM vT vM then (ω - 1) ^ (2 * m * (m + 1)) else 0) =
      ∑ p : A × B,
        if Aq p.1.1 p.1.2 p.2.1 p.2.2 /\ Cd p.1.1 p.1.2 p.2.1 p.2.2 then
          (ω - 1) ^ (2 * m * (m + 1)) else 0 := by
    symm
    dsimp only [A, B]
    simp_rw [Fintype.sum_prod_type]
  rw [hpack]
  simp only [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul]
  rw [mul_comm]
  congr 1
  have hcard_sub : (Finset.univ.filter (fun p : A × B =>
      Aq p.1.1 p.1.2 p.2.1 p.2.2 /\ Cd p.1.1 p.1.2 p.2.1 p.2.2)).card =
      Fintype.card { p : A × B //
        Aq p.1.1 p.1.2 p.2.1 p.2.2 /\ Cd p.1.1 p.1.2 p.2.1 p.2.2 } :=
    (Fintype.card_subtype _).symm
  have hcard_eq : Fintype.card { p : A × B //
      Aq p.1.1 p.1.2 p.2.1 p.2.2 /\ Cd p.1.1 p.1.2 p.2.1 p.2.2 } =
      a (2 * m + 1) := by
    unfold a
    rw [<- Nat.card_eq_fintype_card, <- Nat.card_congr (Fq m)]
    exact Nat.card_coe_set_eq
      { M : Matrix (Fin (2 * m + 1)) (Fin (2 * m + 1)) ℤ | IsHalfTurnASM M }
  rw [hcard_sub, hcard_eq]
lemma Cq (m : ℕ) (x y : Fin m -> QOmega) (z : QOmega) (k : Fin m) :
    ∃ p : Polynomial QOmega, p.natDegree <= 2 * m + 1 ∧
      ∀ t : QOmega, At m (Function.update x k t) y z = p.eval t := by
  let termPoly (hT : Fin m -> Fin (2 * m + 2) -> Bool) (hM : Fin (m + 1) -> Bool)
      (vT : Fin (m + 1) -> Fin (2 * m + 1) -> Bool) (vM : Fin m -> Bool) : Polynomial QOmega :=
    if Aq hT hM vT vM then
      (∏ j : Fin (2 * m + 1),
        Dg (A7 y z j) (hT k j.castSucc) (hT k j.succ) (vT k.castSucc j) (vT k.succ j)) * Polynomial.C
        ((∏ i ∈ Finset.univ.erase k, ∏ j : Fin (2 * m + 1),
          W (x i) (A7 y z j) (hT i j.castSucc) (hT i j.succ) (vT i.castSucc j) (vT i.succ j)) * (∏ j : Fin m,
          W z (y j) (hM j.castSucc) (hM j.succ) (vT (Fin.last m) ⟨j.1, by omega⟩) (vM j)))
    else 0
  refine ⟨∑ hT, ∑ hM, ∑ vT, ∑ vM, termPoly hT hM vT vM, ?_, ?_⟩
  . refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun hT _ =>
      Polynomial.natDegree_sum_le_of_forall_le _ _ fun hM _ =>
      Polynomial.natDegree_sum_le_of_forall_le _ _ fun vT _ =>
      Polynomial.natDegree_sum_le_of_forall_le _ _ fun vM _ => ?_
    dsimp only [termPoly]
    split_ifs
    . refine le_trans Polynomial.natDegree_mul_le ?_
      rw [Polynomial.natDegree_C, add_zero]
      refine le_trans (Polynomial.natDegree_prod_le _ _) ?_
      have hle : (∑ j : Fin (2 * m + 1),
          (Dg (A7 y z j) (hT k j.castSucc) (hT k j.succ)
            (vT k.castSucc j) (vT k.succ j)).natDegree) <= ∑ _j : Fin (2 * m + 1), 1 :=
        Finset.sum_le_sum fun j _ => Dd _ _ _ _ _
      simpa using hle
    . simp
  . intro t
    unfold At
    simp only [Polynomial.eval_finsetSum]
    refine Finset.sum_congr rfl fun hT _ => Finset.sum_congr rfl fun hM _ =>
      Finset.sum_congr rfl fun vT _ => Finset.sum_congr rfl fun vM _ => ?_
    dsimp only [Ac, termPoly]
    split_ifs
    . rw [<- Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ k), Polynomial.eval_mul, Polynomial.eval_prod, Polynomial.eval_C, mul_assoc]
      refine congrArg₂ (· * ·) ?_ ?_
      . refine Finset.prod_congr rfl fun j _ => ?_
        rw [Function.update_self, E1]
      . refine congrArg₂ (· * ·) ?_ rfl
        refine Finset.prod_congr rfl fun i hi => Finset.prod_congr rfl fun j _ => ?_
        rw [Function.update_of_ne (Finset.ne_of_mem_erase hi)]
    . simp
lemma Eu (m : ℕ) (x y : Fin m -> QOmega) (z : QOmega) (k : Fin m) :
    ∃ p : Polynomial QOmega, ∀ t : QOmega,
      At m x (Function.update y k t) z = p.eval t := by
  let colPoly (i : Fin m) (j : Fin (2 * m + 1)) (w e n s : Bool) : Polynomial QOmega :=
    if h1 : j.1 < m then
      if (⟨j.1, h1⟩ : Fin m) = k then Df (x i) w e n s
      else Polynomial.C (W (x i) (y ⟨j.1, h1⟩) w e n s)
    else if h2 : j.1 = m then Polynomial.C (W (x i) z w e n s)
    else
      if (⟨2 * m - j.1, by omega⟩ : Fin m) = k then Df (x i) w e n s
      else Polynomial.C (W (x i) (y ⟨2 * m - j.1, by omega⟩) w e n s)
  let midPoly (j : Fin m) (w e n s : Bool) : Polynomial QOmega :=
    if j = k then Df z w e n s else Polynomial.C (W z (y j) w e n s)
  refine ⟨∑ hT, ∑ hM, ∑ vT, ∑ vM, if Aq hT hM vT vM then
      (∏ i : Fin m, ∏ j : Fin (2 * m + 1),
        colPoly i j (hT i j.castSucc) (hT i j.succ) (vT i.castSucc j) (vT i.succ j)) * (∏ j : Fin m,
        midPoly j (hM j.castSucc) (hM j.succ) (vT (Fin.last m) ⟨j.1, by omega⟩) (vM j))
    else 0, fun t => ?_⟩
  unfold At
  simp only [Polynomial.eval_finsetSum]
  refine Finset.sum_congr rfl fun hT _ => Finset.sum_congr rfl fun hM _ =>
    Finset.sum_congr rfl fun vT _ => Finset.sum_congr rfl fun vM _ => ?_
  dsimp only [Ac]
  split_ifs
  . simp only [Polynomial.eval_mul, Polynomial.eval_prod]
    refine congrArg₂ (· * ·) ?_ ?_
    . refine Finset.prod_congr rfl fun i _ => Finset.prod_congr rfl fun j _ => ?_
      dsimp only [colPoly, A7]
      by_cases h1 : j.1 < m
      . rw [dif_pos h1, dif_pos h1]
        by_cases hjk : (⟨j.1, h1⟩ : Fin m) = k
        . rw [if_pos hjk, hjk, Function.update_self, Cl]
        . rw [if_neg hjk, Function.update_of_ne hjk, Polynomial.eval_C]
      . by_cases h2 : j.1 = m
        . rw [dif_neg h1, dif_pos h2, dif_neg h1, dif_pos h2, Polynomial.eval_C]
        . rw [dif_neg h1, dif_neg h2, dif_neg h1, dif_neg h2]
          by_cases hjk : (⟨2 * m - j.1, by omega⟩ : Fin m) = k
          . rw [if_pos hjk, hjk, Function.update_self, Cl]
          . rw [if_neg hjk, Function.update_of_ne hjk, Polynomial.eval_C]
    . refine Finset.prod_congr rfl fun j _ => ?_
      dsimp only [midPoly]
      by_cases hjk : j = k
      . rw [if_pos hjk, hjk, Function.update_self, Cl]
      . rw [if_neg hjk, Function.update_of_ne hjk, Polynomial.eval_C]
  . simp
lemma Et (m : ℕ) (x y : Fin m -> QOmega) :
    ∃ p : Polynomial QOmega, ∀ t : QOmega, At m x y t = p.eval t := by
  let colPoly (i : Fin m) (j : Fin (2 * m + 1)) (w e n s : Bool) : Polynomial QOmega :=
    if h1 : j.1 < m then Polynomial.C (W (x i) (y ⟨j.1, h1⟩) w e n s)
    else if h2 : j.1 = m then Df (x i) w e n s
    else Polynomial.C (W (x i) (y ⟨2 * m - j.1, by omega⟩) w e n s)
  refine ⟨∑ hT, ∑ hM, ∑ vT, ∑ vM, if Aq hT hM vT vM then
      (∏ i : Fin m, ∏ j : Fin (2 * m + 1),
        colPoly i j (hT i j.castSucc) (hT i j.succ) (vT i.castSucc j) (vT i.succ j)) * (∏ j : Fin m,
        Dg (y j) (hM j.castSucc) (hM j.succ) (vT (Fin.last m) ⟨j.1, by omega⟩) (vM j))
    else 0, fun t => ?_⟩
  unfold At
  simp only [Polynomial.eval_finsetSum]
  refine Finset.sum_congr rfl fun hT _ => Finset.sum_congr rfl fun hM _ =>
    Finset.sum_congr rfl fun vT _ => Finset.sum_congr rfl fun vM _ => ?_
  dsimp only [Ac]
  split_ifs
  . simp only [Polynomial.eval_mul, Polynomial.eval_prod]
    refine congrArg₂ (· * ·) ?_ ?_
    . refine Finset.prod_congr rfl fun i _ => Finset.prod_congr rfl fun j _ => ?_
      dsimp only [colPoly, A7]
      by_cases h1 : j.1 < m
      . rw [dif_pos h1, dif_pos h1, Polynomial.eval_C]
      . by_cases h2 : j.1 = m
        . rw [dif_neg h1, dif_pos h2, dif_neg h1, dif_pos h2, Cl]
        . rw [dif_neg h1, dif_neg h2, dif_neg h1, dif_neg h2, Polynomial.eval_C]
    . refine Finset.prod_congr rfl fun j _ => by rw [E1]
  . simp
lemma El {m : ℕ} (x y : Fin m -> QOmega) (z : QOmega)
    (k : Fin m) (hk : k.1 + 1 < m) :
    (ω * x ⟨k.1 + 1, hk⟩ - ω ^ 2 * x k) * At m x y z =
    (ω * x ⟨k.1 + 1, hk⟩ - ω ^ 2 * x k) * At m (x ∘ Equiv.swap k ⟨k.1 + 1, hk⟩) y z := by
  let k' : Fin m := ⟨k.1 + 1, hk⟩
  let r1 : Fin (m + 1) := ⟨k.1 + 1, by omega⟩
  have hkk' : k ≠ k' := fun h => by have := congrArg Fin.val h; dsimp [k'] at this; omega
  have hr1_ne0 : r1 ≠ 0 := fun h => by have := congrArg Fin.val h; dsimp [r1] at this; omega
  have hr1_neL : r1 ≠ Fin.last m := fun h => by
    have := congrArg Fin.val h; dsimp [r1] at this; omega
  have hk_cs_ne : k.castSucc ≠ r1 := fun h => by
    have := congrArg Fin.val h; dsimp [r1] at this; simp at this
  have hk'_sc_ne : k'.succ ≠ r1 := fun h => by
    have := congrArg Fin.val h; dsimp [k', r1] at this; simp at this
  have hk_sc : k.succ = r1 := by ext; simp [r1]
  have hk'_cs : k'.castSucc = r1 := by ext; simp [k', r1]
  let HTRest := {i : Fin m // i ≠ k /\ i ≠ k'} -> Fin (2 * m + 2) -> Bool
  let VTRest := {r : Fin (m + 1) // r ≠ r1} -> Fin (2 * m + 1) -> Bool
  let eH : (Fin m -> Fin (2 * m + 2) -> Bool) ≃
      ((Fin (2 * m + 2) -> Bool) × (Fin (2 * m + 2) -> Bool)) × HTRest := B9 hkk'
  let eV : (Fin (m + 1) -> Fin (2 * m + 1) -> Bool) ≃
      (Fin (2 * m + 1) -> Bool) × VTRest := Ck r1
  let S2 : Finset (Fin m) := {k, k'}
  let RestBdry (hTR : HTRest) (hM : Fin (m + 1) -> Bool) (vTR : VTRest) (vM : Fin m -> Bool) : Prop :=
    (∀ i : {i : Fin m // i ≠ k /\ i ≠ k'},
      hTR i 0 = false /\ hTR i (Fin.last (2 * m + 1)) = true) ∧
    (hM 0 = false) ∧
    (∀ j : Fin (2 * m + 1), vTR ⟨0, hr1_ne0.symm⟩ j = false) ∧
    (hM (Fin.last m) = vTR ⟨Fin.last m, hr1_neL.symm⟩ ⟨m, by omega⟩) ∧
    (∀ j : Fin m, vTR ⟨Fin.last m, hr1_neL.symm⟩ ⟨2 * m - j.1, by omega⟩ = !(vM j))
  let : ∀ hTR hM vTR vM, Decidable (RestBdry hTR hM vTR vM) :=
    fun _ _ _ _ => inferInstanceAs (Decidable (_ /\ _ /\ _ /\ _ /\ _))
  have hcs_ne : ∀ {i : Fin m}, i ≠ k /\ i ≠ k' -> i.castSucc ≠ r1 := fun {i} hi h =>
    hi.2 (Fin.ext (by have := congrArg Fin.val h; dsimp [r1, k'] at this ⊢; omega))
  have hsc_ne : ∀ {i : Fin m}, i ≠ k /\ i ≠ k' -> i.succ ≠ r1 := fun {i} hi h =>
    hi.1 (Fin.ext (by have := congrArg Fin.val h; dsimp [r1] at this; simp at this; omega))
  let restProd (x0 : Fin m -> QOmega) (hTR : HTRest) (hM : Fin (m + 1) -> Bool)
      (vTR : VTRest) (vM : Fin m -> Bool) : QOmega :=
    (∏ i ∈ (Finset.univ : Finset (Fin m)) \ S2,
      if hi : i ≠ k /\ i ≠ k' then
        ∏ j : Fin (2 * m + 1),
          W (x0 i) (A7 y z j) (hTR ⟨i, hi⟩ j.castSucc) (hTR ⟨i, hi⟩ j.succ)
            (vTR ⟨i.castSucc, hcs_ne hi⟩ j) (vTR ⟨i.succ, hsc_ne hi⟩ j)
      else 1) * (∏ j : Fin m,
      W z (y j) (hM j.castSucc) (hM j.succ) (vTR ⟨Fin.last m, hr1_neL.symm⟩ ⟨j.1, by omega⟩) (vM j))
  have hdecomp : ∀ x0 : Fin m -> QOmega,
      At m x0 y z =
        ∑ hTR : HTRest, ∑ hM : Fin (m + 1) -> Bool, ∑ vTR : VTRest, ∑ vM : Fin m -> Bool,
          if RestBdry hTR hM vTR vM then
            restProd x0 hTR hM vTR vM * Bb (x0 k') (x0 k) (A7 y z)
                (vTR ⟨k.castSucc, hk_cs_ne⟩) (vTR ⟨k'.succ, hk'_sc_ne⟩) false false true true
          else 0 := by
    intro x0
    unfold At
    rw [Fintype.sum_equiv eH _ (fun pH => ∑ hM, ∑ vT, ∑ vM, Ac x0 y z (eH.symm pH) hM vT vM)
      (fun hT => by simp)]
    rw [Fintype.sum_prod_type, Finset.sum_comm]
    refine Finset.sum_congr rfl fun hTR _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun hM _ => ?_
    trans (∑ pV, ∑ pM : (Fin (2 * m + 2) -> Bool) × (Fin (2 * m + 2) -> Bool), ∑ vM,
        Ac x0 y z (eH.symm (pM, hTR)) hM (eV.symm pV) vM)
    . rw [Finset.sum_comm]
      refine Fintype.sum_equiv eV _ _ (fun vT => by simp)
    rw [Fintype.sum_prod_type, Finset.sum_comm]
    refine Finset.sum_congr rfl fun vTR _ => ?_
    conv_lhs => arg 2; ext mv; rw [Finset.sum_comm]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun vM _ => ?_
    have hHk : ∀ h2 h1, eH.symm ((h2, h1), hTR) k = h2 := fun _ _ => by simp [eH, B9]
    have hHk' : ∀ h2 h1, eH.symm ((h2, h1), hTR) k' = h1 := fun _ _ => by
      simp [eH, B9, hkk'.symm]
    have hHR : ∀ h2 h1 (i : {i : Fin m // i ≠ k /\ i ≠ k'}),
        eH.symm ((h2, h1), hTR) i.1 = hTR i := fun _ _ i => by
      simp [eH, B9, i.2.1, i.2.2]
    have hVr1 : ∀ mv, eV.symm (mv, vTR) r1 = mv := fun _ => by simp [eV, Ck]
    have hVR : ∀ mv (r : {r : Fin (m + 1) // r ≠ r1}), eV.symm (mv, vTR) r.1 = vTR r := fun _ r => by
      simp [eV, Ck, r.2]
    have hbdry_iff : ∀ h2 h1 mv,
        Aq (eH.symm ((h2, h1), hTR)) hM (eV.symm (mv, vTR)) vM ↔ RestBdry hTR hM vTR vM ∧
          (h1 0 = false /\ h2 0 = false /\ h1 (Fin.last (2 * m + 1)) = true ∧
            h2 (Fin.last (2 * m + 1)) = true) := by
      intro h2 h1 mv
      constructor
      . rintro ⟨hbH, hbM, hbV0, hbT, hbS⟩
        refine ⟨⟨?_, hbM, ?_, ?_, ?_⟩, ?_, ?_, ?_, ?_⟩
        . intro i; simpa [hHR] using hbH i.1
        . intro j; simpa [hVR mv ⟨0, hr1_ne0.symm⟩] using hbV0 j
        . simpa [hVR mv ⟨Fin.last m, hr1_neL.symm⟩] using hbT
        . intro j; simpa [hVR mv ⟨Fin.last m, hr1_neL.symm⟩] using hbS j
        . simpa [hHk'] using (hbH k').1
        . simpa [hHk] using (hbH k).1
        . simpa [hHk'] using (hbH k').2
        . simpa [hHk] using (hbH k).2
      . rintro ⟨⟨hrH, hrM, hrV0, hrT, hrS⟩, hh10, hh20, hh1L, hh2L⟩
        refine ⟨?_, hrM, ?_, ?_, ?_⟩
        . intro i
          by_cases h1' : i = k; · subst h1'; rw [hHk]; exact ⟨hh20, hh2L⟩
          by_cases h2' : i = k'; · subst h2'; rw [hHk']; exact ⟨hh10, hh1L⟩
          rw [hHR h2 h1 ⟨i, h1', h2'⟩]; exact hrH ⟨i, h1', h2'⟩
        . intro j; rw [hVR mv ⟨0, hr1_ne0.symm⟩]; exact hrV0 j
        . rw [hVR mv ⟨Fin.last m, hr1_neL.symm⟩]; exact hrT
        . intro j; rw [hVR mv ⟨Fin.last m, hr1_neL.symm⟩]; exact hrS j
    by_cases hRB : RestBdry hTR hM vTR vM
    . rw [if_pos hRB, F1, Finset.mul_sum]
      simp_rw [Finset.mul_sum, mul_ite, mul_zero, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun mv _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun h1 _ => Finset.sum_congr rfl fun h2 _ => ?_
      simp only [Ac, hbdry_iff, hRB, true_and]
      split_ifs
      . rw [<- Finset.prod_sdiff (Finset.subset_univ S2)]
        have hS2 : (∏ i ∈ S2, ∏ j : Fin (2 * m + 1),
            W (x0 i) (A7 y z j)
              (eH.symm ((h2, h1), hTR) i j.castSucc) (eH.symm ((h2, h1), hTR) i j.succ)
              (eV.symm (mv, vTR) i.castSucc j) (eV.symm (mv, vTR) i.succ j)) =
            ∏ j : Fin (2 * m + 1),
              W (x0 k') (A7 y z j) (h1 j.castSucc) (h1 j.succ) (mv j)
                (vTR ⟨k'.succ, hk'_sc_ne⟩ j) * W (x0 k) (A7 y z j) (h2 j.castSucc) (h2 j.succ)
                (vTR ⟨k.castSucc, hk_cs_ne⟩ j) (mv j) := by
          dsimp only [S2]
          rw [Finset.prod_insert (by simp [hkk']), Finset.prod_singleton,
              Finset.prod_mul_distrib, mul_comm]
          simp only [hHk, hHk', hk_sc, hk'_cs, hVr1, hVR mv ⟨k.castSucc, hk_cs_ne⟩, hVR mv ⟨k'.succ, hk'_sc_ne⟩]
        have hRest : (∏ i ∈ Finset.univ \ S2, ∏ j : Fin (2 * m + 1),
            W (x0 i) (A7 y z j)
              (eH.symm ((h2, h1), hTR) i j.castSucc) (eH.symm ((h2, h1), hTR) i j.succ)
              (eV.symm (mv, vTR) i.castSucc j) (eV.symm (mv, vTR) i.succ j)) * (∏ j : Fin m, W z (y j) (hM j.castSucc) (hM j.succ)
              (eV.symm (mv, vTR) (Fin.last m) ⟨j.1, by omega⟩) (vM j)) =
            restProd x0 hTR hM vTR vM := by
          dsimp only [restProd]
          refine congrArg₂ (· * ·) ?_ ?_
          . refine Finset.prod_congr rfl fun i hi => ?_
            have hnot : i ≠ k /\ i ≠ k' := by
              simp only [Finset.mem_sdiff, Finset.mem_univ, true_and, S2, Finset.mem_insert, Finset.mem_singleton, not_or] at hi
              exact hi
            rw [dif_pos hnot]
            refine Finset.prod_congr rfl fun j _ => ?_
            rw [hHR h2 h1 ⟨i, hnot⟩, hVR mv ⟨i.castSucc, hcs_ne hnot⟩, hVR mv ⟨i.succ, hsc_ne hnot⟩]
          . refine Finset.prod_congr rfl fun j _ => ?_
            rw [hVR mv ⟨Fin.last m, hr1_neL.symm⟩]
        rw [mul_assoc, mul_comm (∏ i ∈ S2, _), <- mul_assoc, hRest, hS2]
      . rfl
    . rw [if_neg hRB]
      simp_rw [Fintype.sum_prod_type]
      refine Finset.sum_eq_zero fun mv _ => Finset.sum_eq_zero fun h2 _ =>
        Finset.sum_eq_zero fun h1 _ => ?_
      simp [Ac, hbdry_iff, hRB]
  let x' : Fin m -> QOmega := x ∘ Equiv.swap k k'
  have hx'_k : x' k = x k' := by simp [x']
  have hx'_k' : x' k' = x k := by simp [x']
  have hrest_eq : ∀ hTR hM vTR vM, restProd x' hTR hM vTR vM = restProd x hTR hM vTR vM := by
    intro hTR hM vTR vM
    dsimp only [restProd]
    refine congrArg₂ (· * ·) (Finset.prod_congr rfl fun i _ => ?_) rfl
    split_ifs with hnot
    . refine Finset.prod_congr rfl fun j _ => ?_
      simp [x', Equiv.swap_apply_of_ne_of_ne hnot.1 hnot.2]
    . rfl
  rw [hdecomp x, hdecomp x', Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun hTR _ => ?_
  rw [Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun hM _ => ?_
  rw [Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun vTR _ => ?_
  rw [Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun vM _ => ?_
  split_ifs
  . rw [hrest_eq, hx'_k, hx'_k']
    have hsw := Fh (x k') (x k) (A7 y z)
      (vTR ⟨k.castSucc, hk_cs_ne⟩) (vTR ⟨k'.succ, hk'_sc_ne⟩)
    rw [<- mul_assoc, mul_comm (ω * x k' - ω ^ 2 * x k), mul_assoc, hsw, <- mul_assoc, mul_comm (restProd x hTR hM vTR vM), mul_assoc]
  . ring
lemma D4 {m : ℕ} (x y : Fin m -> QOmega) (z : QOmega)
    (k : Fin m) (hk : k.1 + 1 < m) :
    At m (x ∘ Equiv.swap k ⟨k.1 + 1, hk⟩) y z = At m x y z := by
  let k' : Fin m := ⟨k.1 + 1, hk⟩
  obtain ⟨p1, _, hp1⟩ := Cq m x y z k
  have hupd_swap : ∀ t : QOmega,
      (Function.update x k t) ∘ Equiv.swap k k' =
        Function.update (x ∘ Equiv.swap k k') k' t := by
    intro t; funext i
    by_cases hi : i = k'
    . subst hi; simp
    . have hne : Equiv.swap k k' i ≠ k := fun h => hi (by
        have := congrArg (Equiv.swap k k') h; simpa using this)
      simp [hi, hne]
  obtain ⟨p2, _, hp2⟩ := Cq m (x ∘ Equiv.swap k k') y z k'
  let p : Polynomial QOmega := p2 - p1
  have hp_ev : ∀ t : QOmega,
      At m ((Function.update x k t) ∘ Equiv.swap k k') y z - At m (Function.update x k t) y z = p.eval t := fun t => by
    rw [hupd_swap t, hp2 t, hp1 t]; simp [p]
  let N : ℕ := Nat.ceil (ω ^ 2 * x k').re + 1
  have hp0 : p = 0 := by
    apply Ca p N
    intro n hn
    rw [<- hp_ev ((n : ℕ) : QOmega)]
    have hkk' : k' ≠ k := fun h => by have := congrArg Fin.val h; dsimp [k'] at this; omega
    have hupd_k' : Function.update x k ((n : ℕ) : QOmega) k' = x k' :=
      Function.update_of_ne hkk' _ _
    have hfac_ne : ω * x k' - ω ^ 2 * ((n : ℕ) : QOmega) ≠ 0 := by
      intro h0
      have hmul := congrArg (ω * ·) (sub_eq_zero.mp h0)
      rw [<- mul_assoc, <- mul_assoc, <- sq, <- pow_succ', show 1 + 2 = 3 by rfl, ω_cube, one_mul] at hmul
      have hre := congrArg QOmega.re hmul
      simp only [QOmega.natCast_re] at hre
      have hle : (ω ^ 2 * x k').re <= (Nat.ceil (ω ^ 2 * x k').re : ℚ) := Nat.le_ceil _
      have hlt : (Nat.ceil (ω ^ 2 * x k').re : ℚ) < (n : ℚ) := by
        exact_mod_cast (show Nat.ceil (ω ^ 2 * x k').re < n by omega)
      linarith
    have heq := El (Function.update x k ((n : ℕ) : QOmega)) y z k hk
    rw [hupd_k', Function.update_self] at heq
    exact sub_eq_zero.mpr (mul_left_cancel₀ hfac_ne heq).symm
  have hself : Function.update x k (x k) = x := Function.update_eq_self k x
  have h0 := hp_ev (x k)
  rw [hself, hp0, Polynomial.eval_zero] at h0
  exact sub_eq_zero.mp h0
lemma F6 {m : ℕ} (x y : Fin (m + 1) -> QOmega) (z : QOmega)
    (i : Fin (m + 1)) :
    At (m + 1) (x ∘ Equiv.swap 0 i) y z = At (m + 1) x y z := by
  rcases i with ⟨d, hd⟩
  induction d generalizing x with
  | zero =>
    have h0 : (⟨0, hd⟩ : Fin (m + 1)) = 0 := Fin.ext rfl
    simp [h0]
  | succ d ih =>
    let j' : Fin (m + 1) := ⟨d, by omega⟩
    let j1 : Fin (m + 1) := ⟨d + 1, hd⟩
    by_cases hd0 : d = 0
    . subst hd0
      have hj'0 : j' = 0 := Fin.ext rfl
      simpa [hj'0, j1] using D4 x y z 0 hd
    . let x1 : Fin (m + 1) -> QOmega := x ∘ Equiv.swap j' j1
      let x2 : Fin (m + 1) -> QOmega := x1 ∘ Equiv.swap 0 j'
      have hcomp : x ∘ Equiv.swap 0 ⟨d + 1, hd⟩ = x2 ∘ Equiv.swap j' j1 := by
        funext a
        dsimp only [x2, x1, Function.comp_apply]
        congr 1
        have h0j' : (0 : Fin (m + 1)) ≠ j' := fun h => hd0 (congrArg Fin.val h).symm
        have h0j1 : (0 : Fin (m + 1)) ≠ j1 := fun h => by
          have := congrArg Fin.val h; dsimp [j1] at this; omega
        have hj'j1 : j' ≠ j1 := fun h => by
          have := congrArg Fin.val h; dsimp [j', j1] at this; omega
        change Equiv.swap 0 j1 a = Equiv.swap j' j1 (Equiv.swap 0 j' (Equiv.swap j' j1 a))
        by_cases ha0 : a = 0
        . subst ha0; simp [Equiv.swap_apply_of_ne_of_ne h0j' h0j1]
        . by_cases haj1 : a = j1
          . subst haj1; simp [Equiv.swap_apply_of_ne_of_ne h0j' h0j1]
          . by_cases haj' : a = j'
            . subst haj'
              simp [Equiv.swap_apply_of_ne_of_ne h0j1.symm hj'j1.symm, Equiv.swap_apply_of_ne_of_ne h0j'.symm hj'j1]
            . simp [Equiv.swap_apply_of_ne_of_ne ha0 haj1, Equiv.swap_apply_of_ne_of_ne haj' haj1, Equiv.swap_apply_of_ne_of_ne ha0 haj']
      rw [hcomp]
      calc At (m + 1) (x2 ∘ Equiv.swap j' j1) y z
          = At (m + 1) x2 y z := D4 x2 y z j' hd
        _ = At (m + 1) x1 y z := ih x1 (by omega)
        _ = At (m + 1) x y z := D4 x y z j' hd
def Al (n : ℕ) {β : Type*} : (Fin n -> β) × β ≃ (Fin (n + 1) -> β) where
  toFun p := Fin.snoc p.1 p.2
  invFun f := (fun i => f i.castSucc, f (Fin.last n))
  left_inv p := by
    rcases p with ⟨f, b⟩
    apply Prod.ext
    . funext i; simp [Fin.snoc_castSucc]
    . simp [Fin.snoc_last]
  right_inv f := by
    funext i
    refine Fin.lastCases (by simp [Fin.snoc_last]) (fun j => by simp [Fin.snoc_castSucc]) i
lemma Fg {m : ℕ} (x y : Fin m -> QOmega) (z : QOmega)
    (k : Fin m) (hk : k.1 + 1 < m) :
    (ω * y k - ω ^ 2 * y ⟨k.1 + 1, hk⟩) * At m x y z =
    (ω * y k - ω ^ 2 * y ⟨k.1 + 1, hk⟩) * At m x (y ∘ Equiv.swap k ⟨k.1 + 1, hk⟩) z := by
  let k' : Fin m := ⟨k.1 + 1, hk⟩
  let c1 : Fin (2 * m + 2) := ⟨k.1 + 1, by omega⟩
  let c2 : Fin (2 * m + 2) := ⟨2 * m - k.1, by omega⟩
  let j1 : Fin (2 * m + 1) := ⟨k.1, by omega⟩
  let j2 : Fin (2 * m + 1) := ⟨k.1 + 1, by omega⟩
  let j3 : Fin (2 * m + 1) := ⟨2 * m - 1 - k.1, by omega⟩
  let j4 : Fin (2 * m + 1) := ⟨2 * m - k.1, by omega⟩
  let cM : Fin (m + 1) := ⟨k.1 + 1, by omega⟩
  have hkk' : k ≠ k' := fun h => by have := congrArg Fin.val h; dsimp [k'] at this; omega
  have hc12 : c1 ≠ c2 := fun h => by have := congrArg Fin.val h; dsimp [c1, c2] at this; omega
  have hj12 : j1 ≠ j2 := fun h => by have := congrArg Fin.val h; dsimp [j1, j2] at this; omega
  have hj13 : j1 ≠ j3 := fun h => by have := congrArg Fin.val h; dsimp [j1, j3] at this; omega
  have hj14 : j1 ≠ j4 := fun h => by have := congrArg Fin.val h; dsimp [j1, j4] at this; omega
  have hj23 : j2 ≠ j3 := fun h => by have := congrArg Fin.val h; dsimp [j2, j3] at this; omega
  have hj24 : j2 ≠ j4 := fun h => by have := congrArg Fin.val h; dsimp [j2, j4] at this; omega
  have hj34 : j3 ≠ j4 := fun h => by have := congrArg Fin.val h; dsimp [j3, j4] at this; omega
  have hc0 : (0 : Fin (2 * m + 2)) ≠ c1 /\ (0 : Fin (2 * m + 2)) ≠ c2 := by
    constructor <;> (intro h; have := congrArg Fin.val h; dsimp [c1, c2] at this; omega)
  have hcL : Fin.last (2 * m + 1) ≠ c1 /\ Fin.last (2 * m + 1) ≠ c2 := by
    constructor <;> (intro h; have := congrArg Fin.val h; dsimp [c1, c2] at this; omega)
  have hcM_ne0 : (0 : Fin (m + 1)) ≠ cM := fun h => by
    have := congrArg Fin.val h; dsimp [cM] at this; omega
  have hcM_neL : Fin.last m ≠ cM := fun h => by
    have := congrArg Fin.val h; dsimp [cM] at this; omega
  have hjMid : (⟨m, by omega⟩ : Fin (2 * m + 1)) ≠ j1 /\ (⟨m, by omega⟩ : Fin (2 * m + 1)) ≠ j2 ∧
      (⟨m, by omega⟩ : Fin (2 * m + 1)) ≠ j3 /\ (⟨m, by omega⟩ : Fin (2 * m + 1)) ≠ j4 := by
    refine ⟨?_, ?_, ?_, ?_⟩ <;>
      (intro h; have := congrArg Fin.val h; dsimp [j1, j2, j3, j4] at this; omega)
  have hj1w : j1.castSucc ≠ c1 /\ j1.castSucc ≠ c2 := by
    constructor <;> (intro h; have := congrArg Fin.val h; dsimp [j1, c1, c2] at this; omega)
  have hj2e : j2.succ ≠ c1 /\ j2.succ ≠ c2 := by
    constructor <;> (intro h; have := congrArg Fin.val h; dsimp [j2, c1, c2] at this; omega)
  have hj3w : j3.castSucc ≠ c1 /\ j3.castSucc ≠ c2 := by
    constructor <;> (intro h; have := congrArg Fin.val h; dsimp [j3, c1, c2] at this; omega)
  have hj4e : j4.succ ≠ c1 /\ j4.succ ≠ c2 := by
    constructor <;> (intro h; have := congrArg Fin.val h; dsimp [j4, c1, c2] at this; omega)
  have hk_cs_ne : k.castSucc ≠ cM := fun h => by
    have := congrArg Fin.val h; dsimp [cM] at this; simp at this
  have hk'_sc_ne : k'.succ ≠ cM := fun h => by
    have := congrArg Fin.val h; dsimp [k', cM] at this; simp at this
  have hj1e : j1.succ = c1 := by ext; simp [j1, c1]
  have hj2w : j2.castSucc = c1 := by ext; simp [j2, c1]
  have hj3e : j3.succ = c2 := by ext; simp [j3, c2]; omega
  have hj4w : j4.castSucc = c2 := by ext; simp [j4, c2]
  have hk_sc : k.succ = cM := by ext; simp [cM]
  have hk'_cs : k'.castSucc = cM := by ext; simp [k', cM]
  let HTRest := {c : Fin (2 * m + 2) // c ≠ c1 /\ c ≠ c2} -> Fin m -> Bool
  let HMRest := {c : Fin (m + 1) // c ≠ cM} -> Bool
  let VTRest := {j : Fin (2 * m + 1) // j ≠ j1 /\ j ≠ j2 /\ j ≠ j3 /\ j ≠ j4} -> Fin (m + 1) -> Bool
  let VMRest := {j : Fin m // j ≠ k /\ j ≠ k'} -> Bool
  let eHT : (Fin m -> Fin (2 * m + 2) -> Bool) ≃ ((Fin m -> Bool) × (Fin m -> Bool)) × HTRest :=
    B8.trans (B9 hc12)
  let eHM : (Fin (m + 1) -> Bool) ≃ Bool × HMRest := Ck cM
  let eVT : (Fin (m + 1) -> Fin (2 * m + 1) -> Bool) ≃
      (((Fin (m + 1) -> Bool) × (Fin (m + 1) -> Bool)) ×
       ((Fin (m + 1) -> Bool) × (Fin (m + 1) -> Bool))) × VTRest :=
    B8.trans (Bi hj12 hj13 hj14 hj23 hj24 hj34)
  let eVM : (Fin m -> Bool) ≃ (Bool × Bool) × VMRest := B9 hkk'
  let S4 : Finset (Fin (2 * m + 1)) := {j1, j2, j3, j4}
  let S2m : Finset (Fin m) := {k, k'}
  have hj_to_right : ∀ {j : Fin m}, j ≠ k /\ j ≠ k' -> (⟨2 * m - j.1, by omega⟩ : Fin (2 * m + 1)) ≠ j1 ∧
      (⟨2 * m - j.1, by omega⟩ : Fin (2 * m + 1)) ≠ j2 ∧
      (⟨2 * m - j.1, by omega⟩ : Fin (2 * m + 1)) ≠ j3 ∧
      (⟨2 * m - j.1, by omega⟩ : Fin (2 * m + 1)) ≠ j4 := fun {j} hj => by
    refine ⟨?_, ?_, ?_, ?_⟩
    . intro h; have := congrArg Fin.val h; dsimp [j1] at this; omega
    . intro h; have := congrArg Fin.val h; dsimp [j2] at this; omega
    . intro h; exact hj.2 (Fin.ext (by have := congrArg Fin.val h; dsimp [j3, k'] at this ⊢; omega))
    . intro h; exact hj.1 (Fin.ext (by have := congrArg Fin.val h; dsimp [j4] at this; omega))
  have hj_to_left : ∀ {j : Fin m}, j ≠ k /\ j ≠ k' -> (⟨j.1, by omega⟩ : Fin (2 * m + 1)) ≠ j1 ∧
      (⟨j.1, by omega⟩ : Fin (2 * m + 1)) ≠ j2 ∧
      (⟨j.1, by omega⟩ : Fin (2 * m + 1)) ≠ j3 ∧
      (⟨j.1, by omega⟩ : Fin (2 * m + 1)) ≠ j4 := fun {j} hj => by
    refine ⟨?_, ?_, ?_, ?_⟩
    . intro h; exact hj.1 (Fin.ext (by have := congrArg Fin.val h; dsimp [j1] at this; omega))
    . intro h; exact hj.2 (Fin.ext (by have := congrArg Fin.val h; dsimp [j2, k'] at this ⊢; omega))
    . intro h; have := congrArg Fin.val h; dsimp [j3] at this; omega
    . intro h; have := congrArg Fin.val h; dsimp [j4] at this; omega
  have hcw_of : ∀ {j : Fin (2 * m + 1)}, j ≠ j1 /\ j ≠ j2 /\ j ≠ j3 /\ j ≠ j4 -> j.castSucc ≠ c1 /\ j.castSucc ≠ c2 := fun {j} hj =>
    ⟨fun hc => hj.2.1 (Fin.ext (by have hv := congrArg Fin.val hc; simp [j2, c1] at hv ⊢; omega)),
     fun hc => hj.2.2.2 (Fin.ext (by have hv := congrArg Fin.val hc; simp [j4, c2] at hv ⊢; omega))⟩
  have hce_of : ∀ {j : Fin (2 * m + 1)}, j ≠ j1 /\ j ≠ j2 /\ j ≠ j3 /\ j ≠ j4 -> j.succ ≠ c1 /\ j.succ ≠ c2 := fun {j} hj =>
    ⟨fun hc => hj.1 (Fin.ext (by have hv := congrArg Fin.val hc; simp [j1, c1] at hv ⊢; omega)),
     fun hc => hj.2.2.1 (Fin.ext (by have hv := congrArg Fin.val hc; simp [j3, c2] at hv ⊢; omega))⟩
  have hcmw_of : ∀ {j : Fin m}, j ≠ k /\ j ≠ k' -> j.castSucc ≠ cM := fun {j} hj hc =>
    hj.2 (Fin.ext (by have hv := congrArg Fin.val hc; simp [k', cM] at hv ⊢; omega))
  have hcme_of : ∀ {j : Fin m}, j ≠ k /\ j ≠ k' -> j.succ ≠ cM := fun {j} hj hc =>
    hj.1 (Fin.ext (by have hv := congrArg Fin.val hc; simp [cM] at hv ⊢; omega))
  let RestBdry (hTR : HTRest) (hMR : HMRest) (vTR : VTRest) (vMR : VMRest) : Prop :=
    (∀ i : Fin m, hTR ⟨0, hc0⟩ i = false /\ hTR ⟨Fin.last (2 * m + 1), hcL⟩ i = true) ∧
    (hMR ⟨0, hcM_ne0⟩ = false) ∧
    (∀ j : {j : Fin (2 * m + 1) // j ≠ j1 /\ j ≠ j2 /\ j ≠ j3 /\ j ≠ j4}, vTR j 0 = false) ∧
    (hMR ⟨Fin.last m, hcM_neL⟩ = vTR ⟨⟨m, by omega⟩, hjMid⟩ (Fin.last m)) ∧
    (∀ j : {j : Fin m // j ≠ k /\ j ≠ k'},
      vTR ⟨⟨2 * m - j.1.1, by omega⟩, hj_to_right j.2⟩ (Fin.last m) = !(vMR j))
  let : ∀ hTR hMR vTR vMR, Decidable (RestBdry hTR hMR vTR vMR) :=
    fun _ _ _ _ => inferInstanceAs (Decidable (_ /\ _ /\ _ /\ _ /\ _))
  let restProd (y0 : Fin m -> QOmega) (hTR : HTRest) (hMR : HMRest)
      (vTR : VTRest) (vMR : VMRest) : QOmega :=
    (∏ j ∈ (Finset.univ : Finset (Fin (2 * m + 1))) \ S4, ∏ i : Fin m,
        if hj : j ≠ j1 /\ j ≠ j2 /\ j ≠ j3 /\ j ≠ j4 then
          W (x i) (A7 y0 z j) (hTR ⟨j.castSucc, hcw_of hj⟩ i) (hTR ⟨j.succ, hce_of hj⟩ i)
            (vTR ⟨j, hj⟩ i.castSucc) (vTR ⟨j, hj⟩ i.succ)
        else 1) * (∏ j ∈ (Finset.univ : Finset (Fin m)) \ S2m,
      if hj : j ≠ k /\ j ≠ k' then
        W z (y0 j) (hMR ⟨j.castSucc, hcmw_of hj⟩) (hMR ⟨j.succ, hcme_of hj⟩)
          (vTR ⟨⟨j.1, by omega⟩, hj_to_left hj⟩ (Fin.last m)) (vMR ⟨j, hj⟩)
      else 1)
  let xL : Fin (m + 1) -> QOmega := Fin.snoc x z
  have hdecomp : ∀ y0 : Fin m -> QOmega,
      At m x y0 z =
        ∑ hTR : HTRest, ∑ hMR : HMRest, ∑ vTR : VTRest, ∑ vMR : VMRest,
          if RestBdry hTR hMR vTR vMR then
            restProd y0 hTR hMR vTR vMR * (∑ s1 : Bool, ∑ s2 : Bool,
                Au xL (y0 k) (y0 k')
                  (Fin.snoc (hTR ⟨j1.castSucc, hj1w⟩) (hMR ⟨k.castSucc, hk_cs_ne⟩))
                  (Fin.snoc (hTR ⟨j2.succ, hj2e⟩) (hMR ⟨k'.succ, hk'_sc_ne⟩))
                  false false s1 s2 * Au x (y0 k') (y0 k)
                  (hTR ⟨j3.castSucc, hj3w⟩) (hTR ⟨j4.succ, hj4e⟩)
                  false false (!s2) (!s1))
          else 0 := by
    intro y0
    have hy1 : A7 y0 z j1 = y0 k := by unfold A7; dsimp [j1]; rw [dif_pos k.2]
    have hy2 : A7 y0 z j2 = y0 k' := by unfold A7; dsimp [j2, k']; rw [dif_pos hk]
    have hy3 : A7 y0 z j3 = y0 k' := by
      have hrev : j2.rev = j3 := by ext; simp [Fin.val_rev, j2, j3]; omega
      rw [<- hrev, E0, hy2]
    have hy4 : A7 y0 z j4 = y0 k := by
      have hrev : j1.rev = j4 := by ext; simp [Fin.val_rev, j1, j4]
      rw [<- hrev, E0, hy1]
    unfold At
    rw [Fintype.sum_equiv eHT _ (fun pHT => ∑ hM, ∑ vT, ∑ vM, Ac x y0 z (eHT.symm pHT) hM vT vM) (fun _ => by simp)]
    rw [Fintype.sum_prod_type, Finset.sum_comm]
    refine Finset.sum_congr rfl fun hTR _ => ?_
    trans (∑ pHM, ∑ pM, ∑ vT, ∑ vM,
        Ac x y0 z (eHT.symm (pM, hTR)) (eHM.symm pHM) vT vM)
    . rw [Finset.sum_comm]; refine Fintype.sum_equiv eHM _ _ (fun _ => by simp)
    rw [Fintype.sum_prod_type, Finset.sum_comm]
    refine Finset.sum_congr rfl fun hMR _ => ?_
    trans (∑ pVT, ∑ mhM, ∑ pM, ∑ vM,
        Ac x y0 z (eHT.symm (pM, hTR)) (eHM.symm (mhM, hMR)) (eVT.symm pVT) vM)
    . conv_lhs => arg 2; ext mhM; rw [Finset.sum_comm]
      rw [Finset.sum_comm]
      refine Fintype.sum_equiv eVT _ _ (fun _ => by simp)
    rw [Fintype.sum_prod_type, Finset.sum_comm]
    refine Finset.sum_congr rfl fun vTR _ => ?_
    trans (∑ pVM, ∑ pV4, ∑ mhM, ∑ pM,
        Ac x y0 z (eHT.symm (pM, hTR)) (eHM.symm (mhM, hMR))
          (eVT.symm (pV4, vTR)) (eVM.symm pVM))
    . conv_lhs => arg 2; ext pV4; arg 2; ext mhM; rw [Finset.sum_comm]
      conv_lhs => arg 2; ext pV4; rw [Finset.sum_comm]
      rw [Finset.sum_comm]
      refine Fintype.sum_equiv eVM _ _ (fun _ => by simp)
    rw [Fintype.sum_prod_type, Finset.sum_comm]
    refine Finset.sum_congr rfl fun vMR _ => ?_
    have hHT_c1 : ∀ mh1t mh2 i, eHT.symm ((mh1t, mh2), hTR) i c1 = mh1t i := fun _ _ _ => by
      simp [eHT, B8, B9]
    have hHT_c2 : ∀ mh1t mh2 i, eHT.symm ((mh1t, mh2), hTR) i c2 = mh2 i := fun _ _ _ => by
      simp [eHT, B8, B9, hc12.symm]
    have hHT_R : ∀ mh1t mh2 (c : {c : Fin (2 * m + 2) // c ≠ c1 /\ c ≠ c2}) i,
        eHT.symm ((mh1t, mh2), hTR) i c.1 = hTR c i := fun _ _ c _ => by
      simp [eHT, B8, B9, c.2.1, c.2.2]
    have hHM_cM : ∀ mhM, eHM.symm (mhM, hMR) cM = mhM := fun _ => by simp [eHM, Ck]
    have hHM_R : ∀ mhM (c : {c : Fin (m + 1) // c ≠ cM}),
        eHM.symm (mhM, hMR) c.1 = hMR c := fun _ c => by simp [eHM, Ck, c.2]
    have hVT_1 : ∀ v1t v2t v3 v4 i, eVT.symm (((v1t, v2t), (v3, v4)), vTR) i j1 = v1t i := by
      intros; simp [eVT, B8, Bi]
    have hVT_2 : ∀ v1t v2t v3 v4 i, eVT.symm (((v1t, v2t), (v3, v4)), vTR) i j2 = v2t i := by
      intros; simp [eVT, B8, Bi, hj12.symm]
    have hVT_3 : ∀ v1t v2t v3 v4 i, eVT.symm (((v1t, v2t), (v3, v4)), vTR) i j3 = v3 i := by
      intros; simp [eVT, B8, Bi, hj13.symm, hj23.symm]
    have hVT_4 : ∀ v1t v2t v3 v4 i, eVT.symm (((v1t, v2t), (v3, v4)), vTR) i j4 = v4 i := by
      intros; simp [eVT, B8, Bi, hj14.symm, hj24.symm, hj34.symm]
    have hVT_R : ∀ v1t v2t v3 v4 (j : {j : Fin (2 * m + 1) // j ≠ j1 /\ j ≠ j2 /\ j ≠ j3 /\ j ≠ j4}) i,
        eVT.symm (((v1t, v2t), (v3, v4)), vTR) i j.1 = vTR j i := fun _ _ _ _ j _ => by
      simp [eVT, B8, Bi, j.2.1, j.2.2.1, j.2.2.2.1, j.2.2.2.2]
    have hVM_k : ∀ v1b v2b, eVM.symm ((v1b, v2b), vMR) k = v1b := fun _ _ => by
      simp [eVM, B9]
    have hVM_k' : ∀ v1b v2b, eVM.symm ((v1b, v2b), vMR) k' = v2b := fun _ _ => by
      simp [eVM, B9, hkk'.symm]
    have hVM_R : ∀ v1b v2b (j : {j : Fin m // j ≠ k /\ j ≠ k'}),
        eVM.symm ((v1b, v2b), vMR) j.1 = vMR j := fun _ _ j => by
      simp [eVM, B9, j.2.1, j.2.2]
    have hbdry_iff : ∀ mh1t mh2 mhM v1t v2t v3 v4 v1b v2b,
        Aq (eHT.symm ((mh1t, mh2), hTR)) (eHM.symm (mhM, hMR))
          (eVT.symm (((v1t, v2t), (v3, v4)), vTR)) (eVM.symm ((v1b, v2b), vMR)) ↔ RestBdry hTR hMR vTR vMR ∧
          (v1t 0 = false /\ v2t 0 = false /\ v3 0 = false /\ v4 0 = false) ∧
          (v3 (Fin.last m) = !v2b /\ v4 (Fin.last m) = !v1b) := by
      intro mh1t mh2 mhM v1t v2t v3 v4 v1b v2b
      constructor
      . rintro ⟨hbH, hbM, hbV0, hbT, hbS⟩
        refine ⟨⟨?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_⟩, ⟨?_, ?_⟩⟩
        . intro i
          have h0 := hbH i
          rwa [hHT_R mh1t mh2 ⟨0, hc0⟩ i, hHT_R mh1t mh2 ⟨Fin.last (2 * m + 1), hcL⟩ i] at h0
        . rwa [hHM_R mhM ⟨0, hcM_ne0⟩] at hbM
        . intro j; simpa [hVT_R] using hbV0 j.1
        . rwa [hHM_R mhM ⟨Fin.last m, hcM_neL⟩, hVT_R v1t v2t v3 v4 ⟨⟨m, by omega⟩, hjMid⟩] at hbT
        . intro j
          have hs := hbS j.1
          rwa [hVT_R v1t v2t v3 v4 ⟨⟨2 * m - j.1.1, by omega⟩, hj_to_right j.2⟩, hVM_R v1b v2b j] at hs
        . simpa [hVT_1] using hbV0 j1
        . simpa [hVT_2] using hbV0 j2
        . simpa [hVT_3] using hbV0 j3
        . simpa [hVT_4] using hbV0 j4
        . have hs := hbS k'
          have hj3eq : (⟨2 * m - k'.1, by omega⟩ : Fin (2 * m + 1)) = j3 := by
            ext; dsimp [k', j3]; omega
          rwa [hj3eq, hVT_3, hVM_k'] at hs
        . have hs := hbS k
          have hj4eq : (⟨2 * m - k.1, by omega⟩ : Fin (2 * m + 1)) = j4 := by
            ext; dsimp [j4]
          rwa [hj4eq, hVT_4, hVM_k] at hs
      . rintro ⟨⟨hrH, hrM, hrV0, hrT, hrS⟩, ⟨hv10, hv20, hv30, hv40⟩, ⟨hv3s, hv4s⟩⟩
        refine ⟨?_, ?_, ?_, ?_, ?_⟩
        . intro i
          rw [hHT_R mh1t mh2 ⟨0, hc0⟩ i, hHT_R mh1t mh2 ⟨Fin.last (2 * m + 1), hcL⟩ i]
          exact hrH i
        . rw [hHM_R mhM ⟨0, hcM_ne0⟩]; exact hrM
        . intro j
          by_cases h1 : j = j1; · subst h1; simpa [hVT_1] using hv10
          by_cases h2 : j = j2; · subst h2; simpa [hVT_2] using hv20
          by_cases h3 : j = j3; · subst h3; simpa [hVT_3] using hv30
          by_cases h4 : j = j4; · subst h4; simpa [hVT_4] using hv40
          rw [hVT_R v1t v2t v3 v4 ⟨j, h1, h2, h3, h4⟩ 0]; exact hrV0 ⟨j, h1, h2, h3, h4⟩
        . rw [hHM_R mhM ⟨Fin.last m, hcM_neL⟩, hVT_R v1t v2t v3 v4 ⟨⟨m, by omega⟩, hjMid⟩]
          exact hrT
        . intro j
          by_cases h1 : j = k
          . subst h1
            have hj4eq : (⟨2 * m - j.1, by omega⟩ : Fin (2 * m + 1)) = j4 := by
              ext; dsimp [j4]
            rw [hj4eq, hVT_4, hVM_k]; exact hv4s
          . by_cases h2 : j = k'
            . subst h2
              have hj3eq : (⟨2 * m - k'.1, by omega⟩ : Fin (2 * m + 1)) = j3 := by
                ext; dsimp [j3, k']; omega
              rw [hj3eq, hVT_3, hVM_k']; exact hv3s
            . rw [hVT_R v1t v2t v3 v4 ⟨⟨2 * m - j.1, by omega⟩, hj_to_right ⟨h1, h2⟩⟩, hVM_R v1b v2b ⟨j, h1, h2⟩]
              exact hrS ⟨j, h1, h2⟩
    by_cases hRB : RestBdry hTR hMR vTR vMR
    . rw [if_pos hRB]
      have hprod_split : ∀ (v1t v2t v3 v4 : Fin (m + 1) -> Bool) (v1b v2b : Bool)
          (mh1t mh2 : Fin m -> Bool) (mhM : Bool),
          (∏ i : Fin m, ∏ j : Fin (2 * m + 1),
            W (x i) (A7 y0 z j)
              (eHT.symm ((mh1t, mh2), hTR) i j.castSucc) (eHT.symm ((mh1t, mh2), hTR) i j.succ)
              (eVT.symm (((v1t, v2t), (v3, v4)), vTR) i.castSucc j)
              (eVT.symm (((v1t, v2t), (v3, v4)), vTR) i.succ j)) * (∏ j : Fin m,
            W z (y0 j) (eHM.symm (mhM, hMR) j.castSucc) (eHM.symm (mhM, hMR) j.succ)
              (eVT.symm (((v1t, v2t), (v3, v4)), vTR) (Fin.last m) ⟨j.1, by omega⟩)
              (eVM.symm ((v1b, v2b), vMR) j)) =
          restProd y0 hTR hMR vTR vMR * (∏ i : Fin (m + 1),
              W (xL i) (y0 k)
                (Fin.snoc (α := fun _ => Bool) (hTR ⟨j1.castSucc, hj1w⟩) (hMR ⟨k.castSucc, hk_cs_ne⟩) i)
                (Fin.snoc (α := fun _ => Bool) mh1t mhM i)
                (Fin.snoc (α := fun _ => Bool) v1t v1b i.castSucc)
                (Fin.snoc (α := fun _ => Bool) v1t v1b i.succ) * W (xL i) (y0 k')
                (Fin.snoc (α := fun _ => Bool) mh1t mhM i)
                (Fin.snoc (α := fun _ => Bool) (hTR ⟨j2.succ, hj2e⟩) (hMR ⟨k'.succ, hk'_sc_ne⟩) i)
                (Fin.snoc (α := fun _ => Bool) v2t v2b i.castSucc)
                (Fin.snoc (α := fun _ => Bool) v2t v2b i.succ)) * (∏ i : Fin m,
              W (x i) (y0 k') (hTR ⟨j3.castSucc, hj3w⟩ i) (mh2 i) (v3 i.castSucc) (v3 i.succ) * W (x i) (y0 k) (mh2 i) (hTR ⟨j4.succ, hj4e⟩ i) (v4 i.castSucc) (v4 i.succ)) := by
        intro v1t v2t v3 v4 v1b v2b mh1t mh2 mhM
        rw [Finset.prod_comm, <- Finset.prod_sdiff (Finset.subset_univ S4), <- Finset.prod_sdiff (Finset.subset_univ S2m)]
        have htop_rest : (∏ j ∈ Finset.univ \ S4, ∏ i : Fin m,
            W (x i) (A7 y0 z j)
              (eHT.symm ((mh1t, mh2), hTR) i j.castSucc) (eHT.symm ((mh1t, mh2), hTR) i j.succ)
              (eVT.symm (((v1t, v2t), (v3, v4)), vTR) i.castSucc j)
              (eVT.symm (((v1t, v2t), (v3, v4)), vTR) i.succ j)) =
            ∏ j ∈ Finset.univ \ S4, ∏ i : Fin m,
              if hj : j ≠ j1 /\ j ≠ j2 /\ j ≠ j3 /\ j ≠ j4 then
                W (x i) (A7 y0 z j)
                  (hTR ⟨j.castSucc, hcw_of hj⟩ i) (hTR ⟨j.succ, hce_of hj⟩ i)
                  (vTR ⟨j, hj⟩ i.castSucc) (vTR ⟨j, hj⟩ i.succ)
              else 1 := by
          refine Finset.prod_congr rfl fun j hj => Finset.prod_congr rfl fun i _ => ?_
          have hnot : j ≠ j1 /\ j ≠ j2 /\ j ≠ j3 /\ j ≠ j4 := by
            simp only [Finset.mem_sdiff, Finset.mem_univ, true_and, S4, Finset.mem_insert, Finset.mem_singleton, not_or] at hj
            exact ⟨hj.1, hj.2.1, hj.2.2.1, hj.2.2.2⟩
          rw [dif_pos hnot, hHT_R mh1t mh2 ⟨j.castSucc, hcw_of hnot⟩ i, hHT_R mh1t mh2 ⟨j.succ, hce_of hnot⟩ i, hVT_R v1t v2t v3 v4 ⟨j, hnot⟩ i.castSucc, hVT_R v1t v2t v3 v4 ⟨j, hnot⟩ i.succ]
        have hmid_rest : (∏ j ∈ Finset.univ \ S2m,
            W z (y0 j) (eHM.symm (mhM, hMR) j.castSucc) (eHM.symm (mhM, hMR) j.succ)
              (eVT.symm (((v1t, v2t), (v3, v4)), vTR) (Fin.last m) ⟨j.1, by omega⟩)
              (eVM.symm ((v1b, v2b), vMR) j)) =
            ∏ j ∈ Finset.univ \ S2m,
              if hj : j ≠ k /\ j ≠ k' then
                W z (y0 j) (hMR ⟨j.castSucc, hcmw_of hj⟩) (hMR ⟨j.succ, hcme_of hj⟩)
                  (vTR ⟨⟨j.1, by omega⟩, hj_to_left hj⟩ (Fin.last m)) (vMR ⟨j, hj⟩)
              else 1 := by
          refine Finset.prod_congr rfl fun j hj => ?_
          have hnot : j ≠ k /\ j ≠ k' := by
            simp only [Finset.mem_sdiff, Finset.mem_univ, true_and, S2m, Finset.mem_insert, Finset.mem_singleton, not_or] at hj
            exact hj
          rw [dif_pos hnot, hHM_R mhM ⟨j.castSucc, hcmw_of hnot⟩, hHM_R mhM ⟨j.succ, hcme_of hnot⟩, hVT_R v1t v2t v3 v4 ⟨⟨j.1, by omega⟩, hj_to_left hnot⟩ (Fin.last m), hVM_R v1b v2b ⟨j, hnot⟩]
        have hS4 : (∏ j ∈ S4, ∏ i : Fin m,
            W (x i) (A7 y0 z j)
              (eHT.symm ((mh1t, mh2), hTR) i j.castSucc) (eHT.symm ((mh1t, mh2), hTR) i j.succ)
              (eVT.symm (((v1t, v2t), (v3, v4)), vTR) i.castSucc j)
              (eVT.symm (((v1t, v2t), (v3, v4)), vTR) i.succ j)) =
            (∏ i : Fin m,
              W (x i) (y0 k) (hTR ⟨j1.castSucc, hj1w⟩ i) (mh1t i) (v1t i.castSucc) (v1t i.succ) * W (x i) (y0 k') (mh1t i) (hTR ⟨j2.succ, hj2e⟩ i) (v2t i.castSucc) (v2t i.succ)) * (∏ i : Fin m,
              W (x i) (y0 k') (hTR ⟨j3.castSucc, hj3w⟩ i) (mh2 i) (v3 i.castSucc) (v3 i.succ) * W (x i) (y0 k) (mh2 i) (hTR ⟨j4.succ, hj4e⟩ i) (v4 i.castSucc) (v4 i.succ)) := by
          dsimp only [S4]
          rw [Finset.prod_insert (by simp [hj12, hj13, hj14]),
              Finset.prod_insert (by simp [hj23, hj24]),
              Finset.prod_insert (by simp [hj34]),
              Finset.prod_singleton]
          simp_rw [Finset.prod_mul_distrib]
          simp only [hy1, hy2, hy3, hy4, hj1e, hj2w, hj3e, hj4w, hHT_c1, hHT_c2, hVT_1, hVT_2, hVT_3, hVT_4]
          simp_rw [hHT_R mh1t mh2 ⟨j1.castSucc, hj1w⟩, hHT_R mh1t mh2 ⟨j2.succ, hj2e⟩, hHT_R mh1t mh2 ⟨j3.castSucc, hj3w⟩, hHT_R mh1t mh2 ⟨j4.succ, hj4e⟩]
          ring
        have hS2m : (∏ j ∈ S2m,
            W z (y0 j) (eHM.symm (mhM, hMR) j.castSucc) (eHM.symm (mhM, hMR) j.succ)
              (eVT.symm (((v1t, v2t), (v3, v4)), vTR) (Fin.last m) ⟨j.1, by omega⟩)
              (eVM.symm ((v1b, v2b), vMR) j)) =
            W z (y0 k) (hMR ⟨k.castSucc, hk_cs_ne⟩) mhM (v1t (Fin.last m)) v1b * W z (y0 k') mhM (hMR ⟨k'.succ, hk'_sc_ne⟩) (v2t (Fin.last m)) v2b := by
          dsimp only [S2m]
          rw [Finset.prod_insert (by simp [hkk']), Finset.prod_singleton]
          have hj1eq : (⟨k.1, by omega⟩ : Fin (2 * m + 1)) = j1 := rfl
          have hj2eq : (⟨k'.1, by omega⟩ : Fin (2 * m + 1)) = j2 := rfl
          rw [hj1eq, hj2eq, hk_sc, hk'_cs, hHM_cM, hHM_R mhM ⟨k.castSucc, hk_cs_ne⟩, hHM_R mhM ⟨k'.succ, hk'_sc_ne⟩, hVT_1, hVT_2, hVM_k, hVM_k']
        have hsnoc_prod : (∏ i : Fin (m + 1),
            W (xL i) (y0 k)
              (Fin.snoc (α := fun _ => Bool) (hTR ⟨j1.castSucc, hj1w⟩) (hMR ⟨k.castSucc, hk_cs_ne⟩) i)
              (Fin.snoc (α := fun _ => Bool) mh1t mhM i)
              (Fin.snoc (α := fun _ => Bool) v1t v1b i.castSucc)
              (Fin.snoc (α := fun _ => Bool) v1t v1b i.succ) * W (xL i) (y0 k')
              (Fin.snoc (α := fun _ => Bool) mh1t mhM i)
              (Fin.snoc (α := fun _ => Bool) (hTR ⟨j2.succ, hj2e⟩) (hMR ⟨k'.succ, hk'_sc_ne⟩) i)
              (Fin.snoc (α := fun _ => Bool) v2t v2b i.castSucc)
              (Fin.snoc (α := fun _ => Bool) v2t v2b i.succ)) =
            (∏ i : Fin m,
              W (x i) (y0 k) (hTR ⟨j1.castSucc, hj1w⟩ i) (mh1t i) (v1t i.castSucc) (v1t i.succ) * W (x i) (y0 k') (mh1t i) (hTR ⟨j2.succ, hj2e⟩ i) (v2t i.castSucc) (v2t i.succ)) * (W z (y0 k) (hMR ⟨k.castSucc, hk_cs_ne⟩) mhM (v1t (Fin.last m)) v1b * W z (y0 k') mhM (hMR ⟨k'.succ, hk'_sc_ne⟩) (v2t (Fin.last m)) v2b) := by
          rw [Fin.prod_univ_castSucc]
          congr 1
          . refine Finset.prod_congr rfl fun i _ => ?_
            have h2 : i.castSucc.succ = i.succ.castSucc := rfl
            simp only [xL, Fin.snoc_castSucc, h2]
          . have hscL : (Fin.last m).succ = Fin.last (m + 1) := rfl
            simp only [xL, Fin.snoc_last, Fin.snoc_castSucc, hscL]
        rw [htop_rest, hmid_rest, hS4, hS2m, hsnoc_prod]
        dsimp only [restProd]; ring
      have hterm : ∀ (v1b v2b : Bool) (v1t v2t v3 v4 : Fin (m + 1) -> Bool)
          (mhM : Bool) (mh1t mh2 : Fin m -> Bool),
          Ac x y0 z (eHT.symm ((mh1t, mh2), hTR)) (eHM.symm (mhM, hMR))
            (eVT.symm (((v1t, v2t), (v3, v4)), vTR)) (eVM.symm ((v1b, v2b), vMR)) =
          if (v1t 0 = false /\ v2t 0 = false /\ v3 0 = false /\ v4 0 = false) ∧
              v3 (Fin.last m) = !v2b /\ v4 (Fin.last m) = !v1b then
            restProd y0 hTR hMR vTR vMR * (∏ i : Fin (m + 1),
                W (xL i) (y0 k)
                  (Fin.snoc (α := fun _ => Bool) (hTR ⟨j1.castSucc, hj1w⟩) (hMR ⟨k.castSucc, hk_cs_ne⟩) i)
                  (Fin.snoc (α := fun _ => Bool) mh1t mhM i)
                  (Fin.snoc (α := fun _ => Bool) v1t v1b i.castSucc)
                  (Fin.snoc (α := fun _ => Bool) v1t v1b i.succ) * W (xL i) (y0 k')
                  (Fin.snoc (α := fun _ => Bool) mh1t mhM i)
                  (Fin.snoc (α := fun _ => Bool) (hTR ⟨j2.succ, hj2e⟩) (hMR ⟨k'.succ, hk'_sc_ne⟩) i)
                  (Fin.snoc (α := fun _ => Bool) v2t v2b i.castSucc)
                  (Fin.snoc (α := fun _ => Bool) v2t v2b i.succ)) * (∏ i : Fin m,
                W (x i) (y0 k') (hTR ⟨j3.castSucc, hj3w⟩ i) (mh2 i) (v3 i.castSucc) (v3 i.succ) * W (x i) (y0 k) (mh2 i) (hTR ⟨j4.succ, hj4e⟩ i) (v4 i.castSucc) (v4 i.succ))
          else 0 := by
        intro v1b v2b v1t v2t v3 v4 mhM mh1t mh2
        unfold Ac
        by_cases hcond : (v1t 0 = false /\ v2t 0 = false /\ v3 0 = false /\ v4 0 = false) ∧
            v3 (Fin.last m) = !v2b /\ v4 (Fin.last m) = !v1b
        . have hB : Aq (eHT.symm ((mh1t, mh2), hTR)) (eHM.symm (mhM, hMR))
              (eVT.symm (((v1t, v2t), (v3, v4)), vTR)) (eVM.symm ((v1b, v2b), vMR)) :=
            (hbdry_iff mh1t mh2 mhM v1t v2t v3 v4 v1b v2b).mpr ⟨hRB, hcond⟩
          rw [if_pos hB, if_pos hcond]
          exact hprod_split v1t v2t v3 v4 v1b v2b mh1t mh2 mhM
        . have hNB : ¬ Aq (eHT.symm ((mh1t, mh2), hTR)) (eHM.symm (mhM, hMR))
              (eVT.symm (((v1t, v2t), (v3, v4)), vTR)) (eVM.symm ((v1b, v2b), vMR)) :=
            fun h => hcond ((hbdry_iff mh1t mh2 mhM v1t v2t v3 v4 v1b v2b).mp h).2
          rw [if_neg hNB, if_neg hcond]
      simp_rw [Fintype.sum_prod_type, hterm]
      have hstrip : (∑ s1 : Bool, ∑ s2 : Bool,
          Au xL (y0 k) (y0 k')
            (Fin.snoc (hTR ⟨j1.castSucc, hj1w⟩) (hMR ⟨k.castSucc, hk_cs_ne⟩))
            (Fin.snoc (hTR ⟨j2.succ, hj2e⟩) (hMR ⟨k'.succ, hk'_sc_ne⟩)) false false s1 s2 * Au x (y0 k') (y0 k) (hTR ⟨j3.castSucc, hj3w⟩) (hTR ⟨j4.succ, hj4e⟩)
            false false (!s2) (!s1)) =
          ∑ s1 : Bool, ∑ s2 : Bool,
            (∑ mh1 : Fin (m + 1) -> Bool, ∑ v1 : Fin (m + 2) -> Bool, ∑ v2 : Fin (m + 2) -> Bool,
              if v1 0 = false /\ v2 0 = false /\ v1 (Fin.last (m + 1)) = s1 ∧
                  v2 (Fin.last (m + 1)) = s2 then
                ∏ i : Fin (m + 1),
                  W (xL i) (y0 k)
                    (Fin.snoc (α := fun _ => Bool) (hTR ⟨j1.castSucc, hj1w⟩) (hMR ⟨k.castSucc, hk_cs_ne⟩) i) (mh1 i)
                    (v1 i.castSucc) (v1 i.succ) * W (xL i) (y0 k')
                    (mh1 i) (Fin.snoc (α := fun _ => Bool) (hTR ⟨j2.succ, hj2e⟩) (hMR ⟨k'.succ, hk'_sc_ne⟩) i)
                    (v2 i.castSucc) (v2 i.succ)
              else 0) * (∑ mh2 : Fin m -> Bool, ∑ v3 : Fin (m + 1) -> Bool, ∑ v4 : Fin (m + 1) -> Bool,
              if v3 0 = false /\ v4 0 = false /\ v3 (Fin.last m) = !s2 ∧
                  v4 (Fin.last m) = !s1 then
                ∏ i : Fin m,
                  W (x i) (y0 k') (hTR ⟨j3.castSucc, hj3w⟩ i) (mh2 i) (v3 i.castSucc) (v3 i.succ) * W (x i) (y0 k) (mh2 i) (hTR ⟨j4.succ, hj4e⟩ i) (v4 i.castSucc) (v4 i.succ)
              else 0) := by
        refine Finset.sum_congr rfl fun s1 _ => Finset.sum_congr rfl fun s2 _ => ?_
        rw [Dl, Dl]
      rw [hstrip]
      have hreidx : (∑ v1b : Bool, ∑ v2b : Bool, ∑ v1t : Fin (m + 1) -> Bool, ∑ v2t : Fin (m + 1) -> Bool, ∑ v3 : Fin (m + 1) -> Bool, ∑ v4 : Fin (m + 1) -> Bool, ∑ mhM : Bool, ∑ mh1t : Fin m -> Bool, ∑ mh2 : Fin m -> Bool,
            if (v1t 0 = false /\ v2t 0 = false /\ v3 0 = false /\ v4 0 = false) ∧
                v3 (Fin.last m) = !v2b /\ v4 (Fin.last m) = !v1b then
              restProd y0 hTR hMR vTR vMR * (∏ i : Fin (m + 1),
                  W (xL i) (y0 k)
                    (Fin.snoc (α := fun _ => Bool) (hTR ⟨j1.castSucc, hj1w⟩) (hMR ⟨k.castSucc, hk_cs_ne⟩) i)
                    (Fin.snoc (α := fun _ => Bool) mh1t mhM i)
                    (Fin.snoc (α := fun _ => Bool) v1t v1b i.castSucc)
                    (Fin.snoc (α := fun _ => Bool) v1t v1b i.succ) * W (xL i) (y0 k')
                    (Fin.snoc (α := fun _ => Bool) mh1t mhM i)
                    (Fin.snoc (α := fun _ => Bool) (hTR ⟨j2.succ, hj2e⟩) (hMR ⟨k'.succ, hk'_sc_ne⟩) i)
                    (Fin.snoc (α := fun _ => Bool) v2t v2b i.castSucc)
                    (Fin.snoc (α := fun _ => Bool) v2t v2b i.succ)) * (∏ i : Fin m,
                  W (x i) (y0 k') (hTR ⟨j3.castSucc, hj3w⟩ i) (mh2 i) (v3 i.castSucc) (v3 i.succ) * W (x i) (y0 k) (mh2 i) (hTR ⟨j4.succ, hj4e⟩ i) (v4 i.castSucc) (v4 i.succ))
            else 0) =
          ∑ v1 : Fin (m + 2) -> Bool, ∑ v2 : Fin (m + 2) -> Bool, ∑ v3 : Fin (m + 1) -> Bool, ∑ v4 : Fin (m + 1) -> Bool, ∑ mh1 : Fin (m + 1) -> Bool, ∑ mh2 : Fin m -> Bool,
            if (v1 0 = false /\ v2 0 = false /\ v3 0 = false /\ v4 0 = false) ∧
                v3 (Fin.last m) = !(v2 (Fin.last (m + 1))) ∧
                v4 (Fin.last m) = !(v1 (Fin.last (m + 1))) then
              restProd y0 hTR hMR vTR vMR * (∏ i : Fin (m + 1),
                  W (xL i) (y0 k)
                    (Fin.snoc (α := fun _ => Bool) (hTR ⟨j1.castSucc, hj1w⟩) (hMR ⟨k.castSucc, hk_cs_ne⟩) i) (mh1 i)
                    (v1 i.castSucc) (v1 i.succ) * W (xL i) (y0 k')
                    (mh1 i) (Fin.snoc (α := fun _ => Bool) (hTR ⟨j2.succ, hj2e⟩) (hMR ⟨k'.succ, hk'_sc_ne⟩) i)
                    (v2 i.castSucc) (v2 i.succ)) * (∏ i : Fin m,
                  W (x i) (y0 k') (hTR ⟨j3.castSucc, hj3w⟩ i) (mh2 i) (v3 i.castSucc) (v3 i.succ) * W (x i) (y0 k) (mh2 i) (hTR ⟨j4.succ, hj4e⟩ i) (v4 i.castSucc) (v4 i.succ))
            else 0 := by
        symm
        let G6 (v1 v2 : Fin (m + 2) -> Bool) (v3 v4 : Fin (m + 1) -> Bool)
            (mh1 : Fin (m + 1) -> Bool) (mh2 : Fin m -> Bool) : QOmega :=
          if (v1 0 = false /\ v2 0 = false /\ v3 0 = false /\ v4 0 = false) ∧
              v3 (Fin.last m) = !(v2 (Fin.last (m + 1))) ∧
              v4 (Fin.last m) = !(v1 (Fin.last (m + 1))) then
            restProd y0 hTR hMR vTR vMR * (∏ i : Fin (m + 1),
                W (xL i) (y0 k)
                  (Fin.snoc (α := fun _ => Bool) (hTR ⟨j1.castSucc, hj1w⟩) (hMR ⟨k.castSucc, hk_cs_ne⟩) i) (mh1 i)
                  (v1 i.castSucc) (v1 i.succ) * W (xL i) (y0 k')
                  (mh1 i) (Fin.snoc (α := fun _ => Bool) (hTR ⟨j2.succ, hj2e⟩) (hMR ⟨k'.succ, hk'_sc_ne⟩) i)
                  (v2 i.castSucc) (v2 i.succ)) * (∏ i : Fin m,
                W (x i) (y0 k') (hTR ⟨j3.castSucc, hj3w⟩ i) (mh2 i) (v3 i.castSucc) (v3 i.succ) * W (x i) (y0 k) (mh2 i) (hTR ⟨j4.succ, hj4e⟩ i) (v4 i.castSucc) (v4 i.succ))
          else 0
        have hstep : (∑ v1, ∑ v2, ∑ v3, ∑ v4, ∑ mh1, ∑ mh2, G6 v1 v2 v3 v4 mh1 mh2) =
            ∑ v1b : Bool, ∑ v2b : Bool, ∑ v1t : Fin (m + 1) -> Bool, ∑ v2t : Fin (m + 1) -> Bool, ∑ v3 : Fin (m + 1) -> Bool, ∑ v4 : Fin (m + 1) -> Bool, ∑ mhM : Bool, ∑ mh1t : Fin m -> Bool, ∑ mh2 : Fin m -> Bool,
              G6 (Al (m + 1) (v1t, v1b)) (Al (m + 1) (v2t, v2b))
                v3 v4 (Al m (mh1t, mhM)) mh2 := by
          rw [Fintype.sum_equiv (Al (m + 1)).symm _
              (fun p1 => ∑ v2, ∑ v3, ∑ v4, ∑ mh1, ∑ mh2,
                G6 (Al (m + 1) p1) v2 v3 v4 mh1 mh2) (fun _ => by simp)]
          rw [Fintype.sum_prod_type, Finset.sum_comm]
          refine Finset.sum_congr rfl fun v1b _ => ?_
          trans (∑ v1t : Fin (m + 1) -> Bool, ∑ v2b : Bool, ∑ v2t : Fin (m + 1) -> Bool, ∑ v3, ∑ v4, ∑ mh1, ∑ mh2,
                G6 (Al (m + 1) (v1t, v1b)) (Al (m + 1) (v2t, v2b))
                  v3 v4 mh1 mh2)
          . refine Finset.sum_congr rfl fun v1t _ => ?_
            rw [Fintype.sum_equiv (Al (m + 1)).symm _
                (fun p2 => ∑ v3, ∑ v4, ∑ mh1, ∑ mh2,
                  G6 (Al (m + 1) (v1t, v1b)) (Al (m + 1) p2)
                    v3 v4 mh1 mh2) (fun _ => by simp)]
            rw [Fintype.sum_prod_type, Finset.sum_comm]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun v2b _ =>
            Finset.sum_congr rfl fun v1t _ => Finset.sum_congr rfl fun v2t _ =>
            Finset.sum_congr rfl fun v3 _ => Finset.sum_congr rfl fun v4 _ => ?_
          rw [Fintype.sum_equiv (Al m).symm _
              (fun pm => ∑ mh2, G6 (Al (m + 1) (v1t, v1b))
                (Al (m + 1) (v2t, v2b)) v3 v4 (Al m pm) mh2) (fun _ => by simp)]
          rw [Fintype.sum_prod_type, Finset.sum_comm]
        change (∑ v1, ∑ v2, ∑ v3, ∑ v4, ∑ mh1, ∑ mh2, G6 v1 v2 v3 v4 mh1 mh2) = _
        rw [hstep]
        refine Finset.sum_congr rfl fun v1b _ => Finset.sum_congr rfl fun v2b _ =>
          Finset.sum_congr rfl fun v1t _ => Finset.sum_congr rfl fun v2t _ =>
          Finset.sum_congr rfl fun v3 _ => Finset.sum_congr rfl fun v4 _ =>
          Finset.sum_congr rfl fun mhM _ => Finset.sum_congr rfl fun mh1t _ =>
          Finset.sum_congr rfl fun mh2 _ => ?_
        have h0 : ∀ (vt : Fin (m + 1) -> Bool) (vb : Bool),
            Fin.snoc (α := fun _ => Bool) vt vb (0 : Fin (m + 2)) = vt 0 := fun vt vb => by
          rw [show (0 : Fin (m + 2)) = (0 : Fin (m + 1)).castSucc from rfl, Fin.snoc_castSucc]
        dsimp only [G6, Al, Equiv.coe_fn_mk]
        simp only [h0, Fin.snoc_last]
      rw [hreidx]
      exact Dy (restProd y0 hTR hMR vTR vMR)
        (fun mh1 v1 v2 => ∏ i : Fin (m + 1),
          W (xL i) (y0 k)
            (Fin.snoc (α := fun _ => Bool) (hTR ⟨j1.castSucc, hj1w⟩) (hMR ⟨k.castSucc, hk_cs_ne⟩) i) (mh1 i)
            (v1 i.castSucc) (v1 i.succ) * W (xL i) (y0 k')
            (mh1 i) (Fin.snoc (α := fun _ => Bool) (hTR ⟨j2.succ, hj2e⟩) (hMR ⟨k'.succ, hk'_sc_ne⟩) i)
            (v2 i.castSucc) (v2 i.succ))
        (fun mh2 v3 v4 => ∏ i : Fin m,
          W (x i) (y0 k') (hTR ⟨j3.castSucc, hj3w⟩ i) (mh2 i) (v3 i.castSucc) (v3 i.succ) * W (x i) (y0 k) (mh2 i) (hTR ⟨j4.succ, hj4e⟩ i) (v4 i.castSucc) (v4 i.succ))
    . rw [if_neg hRB]
      simp_rw [Fintype.sum_prod_type]
      refine Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ =>
        Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ =>
        Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ =>
        Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ =>
        Finset.sum_eq_zero fun _ _ => ?_
      simp [Ac, hbdry_iff, hRB]
  let y' : Fin m -> QOmega := y ∘ Equiv.swap k k'
  have hy'_k : y' k = y k' := by simp [y']
  have hy'_k' : y' k' = y k := by simp [y']
  have hrest_eq : ∀ hTR hMR vTR vMR,
      restProd y' hTR hMR vTR vMR = restProd y hTR hMR vTR vMR := by
    intro hTR hMR vTR vMR
    dsimp only [restProd]
    refine congrArg₂ (· * ·) ?_ ?_
    . refine Finset.prod_congr rfl fun j _ => Finset.prod_congr rfl fun i _ => ?_
      split_ifs with hnot
      . have hcol : A7 y' z j = A7 y z j := by
          unfold A7
          by_cases h1 : j.1 < m
          . rw [dif_pos h1, dif_pos h1]
            have hne1 : (⟨j.1, h1⟩ : Fin m) ≠ k := fun h =>
              hnot.1 (Fin.ext (by simpa [j1] using congrArg Fin.val h))
            have hne2 : (⟨j.1, h1⟩ : Fin m) ≠ k' := fun h =>
              hnot.2.1 (Fin.ext (by simpa [j2, k'] using congrArg Fin.val h))
            simp [y', Equiv.swap_apply_of_ne_of_ne hne1 hne2]
          . by_cases h2 : j.1 = m
            . rw [dif_neg h1, dif_pos h2, dif_neg h1, dif_pos h2]
            . rw [dif_neg h1, dif_neg h2, dif_neg h1, dif_neg h2]
              have hne1 : (⟨2 * m - j.1, by omega⟩ : Fin m) ≠ k := fun h =>
                hnot.2.2.2 (Fin.ext (by have := congrArg Fin.val h; dsimp [j4] at this ⊢; omega))
              have hne2 : (⟨2 * m - j.1, by omega⟩ : Fin m) ≠ k' := fun h =>
                hnot.2.2.1 (Fin.ext (by have := congrArg Fin.val h; dsimp [j3, k'] at this ⊢; omega))
              simp [y', Equiv.swap_apply_of_ne_of_ne hne1 hne2]
        rw [hcol]
      . rfl
    . refine Finset.prod_congr rfl fun j _ => ?_
      split_ifs with hnot
      . simp [y', Equiv.swap_apply_of_ne_of_ne hnot.1 hnot.2]
      . rfl
  rw [hdecomp y, hdecomp y', Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun hTR _ => ?_
  rw [Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun hMR _ => ?_
  rw [Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun vTR _ => ?_
  rw [Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun vMR _ => ?_
  split_ifs
  . rw [hrest_eq, hy'_k, hy'_k']
    have hsw := Dt xL x (y k) (y k')
      (Fin.snoc (hTR ⟨j1.castSucc, hj1w⟩) (hMR ⟨k.castSucc, hk_cs_ne⟩))
      (Fin.snoc (hTR ⟨j2.succ, hj2e⟩) (hMR ⟨k'.succ, hk'_sc_ne⟩))
      (hTR ⟨j3.castSucc, hj3w⟩) (hTR ⟨j4.succ, hj4e⟩)
    rw [<- mul_assoc, mul_comm (ω * y k - ω ^ 2 * y k'), mul_assoc, hsw, <- mul_assoc, mul_comm (restProd y hTR hMR vTR vMR), mul_assoc]
  . ring
lemma Dv {m : ℕ} (x : Fin (m + 1) -> QOmega) (z : QOmega)
    (f : Fin (m + 1) -> ℕ) (j : Fin (m + 1)) :
    At (m + 1) x (fun i => ((f (Equiv.swap 0 j i) + 1 : ℕ) : QOmega)) z =
    At (m + 1) x (fun i => ((f i + 1 : ℕ) : QOmega)) z := by
  have hadj : ∀ (g : Fin (m + 1) -> ℕ) (k : Fin (m + 1)) (hk : k.1 + 1 < m + 1),
      At (m + 1) x (fun i => ((g (Equiv.swap k ⟨k.1 + 1, hk⟩ i) + 1 : ℕ) : QOmega)) z =
      At (m + 1) x (fun i => ((g i + 1 : ℕ) : QOmega)) z := by
    intro g k hk
    let y : Fin (m + 1) -> QOmega := fun i => ((g i + 1 : ℕ) : QOmega)
    have hne : ω * y k - ω ^ 2 * y ⟨k.1 + 1, hk⟩ ≠ 0 :=
      ω_mul_nat_sub_ω_sq_mul_nat_ne_zero (g k) (g ⟨k.1 + 1, hk⟩)
    exact (mul_left_cancel₀ hne (Fg x y z k hk)).symm
  rcases j with ⟨d, hd⟩
  induction d generalizing f with
  | zero =>
    have h0 : (⟨0, hd⟩ : Fin (m + 1)) = 0 := Fin.ext rfl
    simp [h0]
  | succ d ih =>
    let j' : Fin (m + 1) := ⟨d, by omega⟩
    let j1 : Fin (m + 1) := ⟨d + 1, hd⟩
    by_cases hd0 : d = 0
    . subst hd0
      have hj'0 : j' = 0 := Fin.ext rfl
      simpa [hj'0, j1] using hadj f 0 hd
    . let g1 : Fin (m + 1) -> ℕ := fun i => f (Equiv.swap j' j1 i)
      let g2 : Fin (m + 1) -> ℕ := fun i => g1 (Equiv.swap 0 j' i)
      have hcomp : (fun i => ((f (Equiv.swap 0 ⟨d + 1, hd⟩ i) + 1 : ℕ) : QOmega)) =
          (fun i => ((g2 (Equiv.swap j' j1 i) + 1 : ℕ) : QOmega)) := by
        funext i
        dsimp only [g2, g1]
        congr 3
        have h0j' : (0 : Fin (m + 1)) ≠ j' := fun h => hd0 (congrArg Fin.val h).symm
        have h0j1 : (0 : Fin (m + 1)) ≠ j1 := fun h => by
          have := congrArg Fin.val h; dsimp [j1] at this; omega
        have hj'j1 : j' ≠ j1 := fun h => by
          have := congrArg Fin.val h; dsimp [j', j1] at this; omega
        change Equiv.swap 0 j1 i = Equiv.swap j' j1 (Equiv.swap 0 j' (Equiv.swap j' j1 i))
        by_cases hi0 : i = 0
        . subst hi0; simp [Equiv.swap_apply_of_ne_of_ne h0j' h0j1]
        . by_cases hij1 : i = j1
          . subst hij1; simp [Equiv.swap_apply_of_ne_of_ne h0j' h0j1]
          . by_cases hij' : i = j'
            . subst hij'
              simp [Equiv.swap_apply_of_ne_of_ne h0j1.symm hj'j1.symm, Equiv.swap_apply_of_ne_of_ne h0j'.symm hj'j1]
            . simp [Equiv.swap_apply_of_ne_of_ne hi0 hij1, Equiv.swap_apply_of_ne_of_ne hij' hij1, Equiv.swap_apply_of_ne_of_ne hi0 hij']
      rw [hcomp]
      calc At (m + 1) x (fun i => ((g2 (Equiv.swap j' j1 i) + 1 : ℕ) : QOmega)) z
          = At (m + 1) x (fun i => ((g2 i + 1 : ℕ) : QOmega)) z := hadj g2 j' hd
        _ = At (m + 1) x (fun i => ((g1 i + 1 : ℕ) : QOmega)) z := ih g1 (by omega)
        _ = At (m + 1) x (fun i => ((f i + 1 : ℕ) : QOmega)) z := hadj f j' hd
lemma Fu {m : ℕ} (x y : Fin (m + 1) -> QOmega) (z : QOmega) (hx0 : x 0 = 0) :
    At (m + 1) x y z = 0 := by
  unfold At
  refine Finset.sum_eq_zero fun hT _ => Finset.sum_eq_zero fun hM _ =>
    Finset.sum_eq_zero fun vT _ => Finset.sum_eq_zero fun vM _ => ?_
  unfold Ac
  split_ifs with hB
  . obtain ⟨j0, hjw, hje⟩ := Cw (hT 0) (hB.1 0).1 (hB.1 0).2
    have hzero : (∏ i : Fin (m + 1), ∏ j : Fin (2 * (m + 1) + 1),
        W (x i) (A7 y z j) (hT i j.castSucc) (hT i j.succ) (vT i.castSucc j) (vT i.succ j)) = 0 := by
      refine Finset.prod_eq_zero (Finset.mem_univ (0 : Fin (m + 1))) ?_
      refine Finset.prod_eq_zero (Finset.mem_univ j0) ?_
      rw [Fin.castSucc_zero, hx0, hjw, hje, hB.2.2.1 j0]
      cases vT (0 : Fin (m + 1)).succ j0 <;> simp [W]
    rw [hzero, zero_mul]
  . rfl
abbrev C2 (m : ℕ) :=
  ((Fin m -> Fin (2 * m + 2) -> Bool) × (Fin (m + 1) -> Bool)) ×
  ((Fin (m + 1) -> Fin (2 * m + 1) -> Bool) × (Fin m -> Bool))
def B2 (m : ℕ) (p : C2 (m + 1)) : C2 m :=
  ((fun i j => p.1.1 i.succ ⟨j.1 + 1, by omega⟩, fun j => p.1.2 j.succ),
   (fun i j => p.2.1 i.succ ⟨j.1 + 1, by omega⟩, fun j => p.2.2 j.succ))
def A3 (m : ℕ) (side : Bool) (q : C2 m) : C2 (m + 1) :=
  ((fun i j =>
      if hi : i.1 = 0 then
        if side then decide (0 < j.1) else decide (j.1 = 2 * m + 3)
      else if hj0 : j.1 = 0 then false
      else if hjL : j.1 = 2 * m + 3 then true
      else q.1.1 ⟨i.1 - 1, by omega⟩ ⟨j.1 - 1, by omega⟩,
    fun j =>
      if hj0 : j.1 = 0 then false
      else q.1.2 ⟨j.1 - 1, by omega⟩),
   (fun i j =>
      if hi : i.1 = 0 then false
      else if hj0 : j.1 = 0 then side
      else if hjL : j.1 = 2 * m + 2 then !side
      else q.2.1 ⟨i.1 - 1, by omega⟩ ⟨j.1 - 1, by omega⟩,
    fun j =>
      if hj0 : j.1 = 0 then side
      else q.2.2 ⟨j.1 - 1, by omega⟩))
lemma Di (m : ℕ) (side : Bool) (q : C2 m) :
    B2 m (A3 m side q) = q := by
  rcases q with ⟨⟨hT', hM'⟩, ⟨vT', vM'⟩⟩
  apply Prod.ext <;> apply Prod.ext
  . funext i j; dsimp [B2, A3]; split_ifs <;> first | rfl | (have := j.2; omega)
  . funext j; dsimp [B2, A3]
  . funext i j; dsimp [B2, A3]; split_ifs <;> first | rfl | (have := j.2; omega)
  . funext j; dsimp [B2, A3]
lemma Ad (m : ℕ) (side : Bool) (hT' hM' vT' vM')
    (j : Fin (2 * (m + 1) + 2)) :
    (A3 m side ((hT', hM'), (vT', vM'))).1.1 0 j =
      if side then decide (0 < j.1) else decide (j.1 = 2 * m + 3) := by
  simp [A3]
lemma Bu (m : ℕ) (side : Bool) (hT' hM' vT' vM') (i : Fin m) :
    (A3 m side ((hT', hM'), (vT', vM'))).1.1 i.succ 0 = false := by
  simp [A3]
lemma Bt (m : ℕ) (side : Bool) (hT' hM' vT' vM') (i : Fin m) :
    (A3 m side ((hT', hM'), (vT', vM'))).1.1 i.succ (Fin.last (2 * (m + 1) + 1)) =
      true := by
  dsimp [A3]; split_ifs <;> first | rfl | omega
lemma Ao (m : ℕ) (side : Bool) (hT' hM' vT' vM') (i : Fin m)
    (j : Fin (2 * m + 2)) :
    (A3 m side ((hT', hM'), (vT', vM'))).1.1 i.succ ⟨j.1 + 1, by omega⟩ = hT' i j := by
  dsimp [A3]; split_ifs <;> first | rfl | (have := j.2; omega)
lemma Bv (m : ℕ) (side : Bool) (hT' hM' vT' vM') :
    (A3 m side ((hT', hM'), (vT', vM'))).1.2 0 = false := by
  simp [A3]
lemma B0 (m : ℕ) (side : Bool) (hT' hM' vT' vM') (j : Fin (m + 1)) :
    (A3 m side ((hT', hM'), (vT', vM'))).1.2 j.succ = hM' j := by
  simp [A3]
lemma B6 (m : ℕ) (side : Bool) (hT' hM' vT' vM')
    (j : Fin (2 * (m + 1) + 1)) :
    (A3 m side ((hT', hM'), (vT', vM'))).2.1 0 j = false := by
  simp [A3]
lemma Am (m : ℕ) (side : Bool) (hT' hM' vT' vM') (i : Fin (m + 1)) :
    (A3 m side ((hT', hM'), (vT', vM'))).2.1 i.succ 0 = side := by
  simp [A3]
lemma Az (m : ℕ) (side : Bool) (hT' hM' vT' vM') (i : Fin (m + 1)) :
    (A3 m side ((hT', hM'), (vT', vM'))).2.1 i.succ (Fin.last (2 * (m + 1))) =
      !side := by
  dsimp [A3]; split_ifs <;> first | rfl | omega
lemma Ag (m : ℕ) (side : Bool) (hT' hM' vT' vM')
    (i : Fin (m + 1)) (j : Fin (2 * m + 1)) :
    (A3 m side ((hT', hM'), (vT', vM'))).2.1 i.succ ⟨j.1 + 1, by omega⟩ = vT' i j := by
  dsimp [A3]; split_ifs <;> first | rfl | (have := j.2; omega)
lemma Br (m : ℕ) (side : Bool) (hT' hM' vT' vM') :
    (A3 m side ((hT', hM'), (vT', vM'))).2.2 0 = side := by
  simp [A3]
lemma Bs (m : ℕ) (side : Bool) (hT' hM' vT' vM') (j : Fin m) :
    (A3 m side ((hT', hM'), (vT', vM'))).2.2 j.succ = vM' j := by
  simp [A3]
lemma Cc {m : ℕ} (f : Fin (2 * (m + 1) + 1) -> QOmega) :
    (∏ j : Fin (2 * (m + 1) + 1), f j) =
      f 0 * f (Fin.last (2 * (m + 1))) * ∏ j : Fin (2 * m + 1), f ⟨j.1 + 1, by omega⟩ :=
  Cs (n := 2 * m + 1) f
lemma D9 (m : ℕ) (side : Bool) (hT' hM' vT' vM')
    (hB' : Aq hT' hM' vT' vM') :
    let p := A3 m side ((hT', hM'), (vT', vM'))
    Aq p.1.1 p.1.2 p.2.1 p.2.2 := by
  refine ⟨?_, Bv m side hT' hM' vT' vM',
    B6 m side hT' hM' vT' vM', ?_, ?_⟩
  . intro i
    refine Fin.cases ?_ (fun i' => ?_) i
    . constructor
      . rw [Ad]; cases side <;> simp
      . rw [Ad]; cases side <;> simp [Fin.last]; omega
    . exact ⟨Bu m side hT' hM' vT' vM' i',
             Bt m side hT' hM' vT' vM' i'⟩
  . have hl : Fin.last (m + 1) = (Fin.last m).succ := rfl
    have hm : (⟨m + 1, by omega⟩ : Fin (2 * (m + 1) + 1)) =
        ⟨(⟨m, by omega⟩ : Fin (2 * m + 1)).1 + 1, by omega⟩ := rfl
    rw [hl, hm, B0, Ag]
    exact hB'.2.2.2.1
  . intro j
    have hl : Fin.last (m + 1) = (Fin.last m).succ := rfl
    rw [hl]
    refine Fin.cases ?_ (fun j' => ?_) j
    . have hL : (⟨2 * (m + 1) - (0 : Fin (m + 1)).1, by omega⟩ : Fin (2 * (m + 1) + 1)) =
          Fin.last (2 * (m + 1)) := by ext; simp
      rw [hL, Az, Br]
    . have hidx : (⟨2 * (m + 1) - j'.succ.1, by omega⟩ : Fin (2 * (m + 1) + 1)) =
          ⟨(⟨2 * m - j'.1, by omega⟩ : Fin (2 * m + 1)).1 + 1, by omega⟩ := by
        ext; simp; omega
      rw [hidx, Ag, Bs]
      exact hB'.2.2.2.2 j'
lemma C9 (m : ℕ) (side : Bool)
    (x y : Fin (m + 1) -> QOmega) (z : QOmega) (hT' hM' vT' vM')
    (hB' : ¬ Aq hT' hM' vT' vM') :
    let p := A3 m side ((hT', hM'), (vT', vM'))
    Ac x y z p.1.1 p.1.2 p.2.1 p.2.2 = 0 := by
  intro p
  unfold Ac
  by_cases hB : Aq p.1.1 p.1.2 p.2.1 p.2.2
  . rw [if_pos hB]
    by_cases hH : ∀ i : Fin m, hT' i 0 = false /\ hT' i (Fin.last (2 * m + 1)) = true
    . by_cases hM0 : hM' 0 = false
      . by_cases hV0 : ∀ j : Fin (2 * m + 1), vT' 0 j = false
        . exfalso; apply hB'
          refine ⟨hH, hM0, hV0, ?_, ?_⟩
          . have ht := hB.2.2.2.1
            have hl : Fin.last (m + 1) = (Fin.last m).succ := rfl
            have hm : (⟨m + 1, by omega⟩ : Fin (2 * (m + 1) + 1)) =
                ⟨(⟨m, by omega⟩ : Fin (2 * m + 1)).1 + 1, by omega⟩ := rfl
            rw [hl, hm, B0, Ag] at ht
            exact ht
          . intro j'
            have hs := hB.2.2.2.2 j'.succ
            have hl : Fin.last (m + 1) = (Fin.last m).succ := rfl
            have hidx : (⟨2 * (m + 1) - j'.succ.1, by omega⟩ : Fin (2 * (m + 1) + 1)) =
                ⟨(⟨2 * m - j'.1, by omega⟩ : Fin (2 * m + 1)).1 + 1, by omega⟩ := by
              ext; simp; omega
            rw [hl, hidx, Ag, Bs] at hs
            exact hs
        . push Not at hV0
          rcases hV0 with ⟨j0, hj0⟩
          have hv1 : vT' 0 j0 = true := by cases hv : vT' 0 j0 <;> simp [hv] at hj0 ⊢
          have hzero : (∏ i : Fin (m + 1), ∏ j : Fin (2 * (m + 1) + 1),
              W (x i) (A7 y z j) (p.1.1 i j.castSucc) (p.1.1 i j.succ)
                (p.2.1 i.castSucc j) (p.2.1 i.succ j)) = 0 := by
            refine Finset.prod_eq_zero (Finset.mem_univ (0 : Fin (m + 1))) ?_
            refine Finset.prod_eq_zero (Finset.mem_univ (⟨j0.1 + 1, by omega⟩ : Fin (2 * (m + 1) + 1))) ?_
            rw [Fin.castSucc_zero, Ad, Ad, B6, Ag, hv1]
            have hj1 : ¬ (j0.1 = 2 * m + 2) := by omega
            have hj2 : ¬ (j0.1 = 2 * m + 1) := by omega
            cases side <;> simp [hj1, hj2, W]
          rw [hzero, zero_mul]
      . have hMt : hM' 0 = true := by cases hm : hM' 0 <;> simp [hm] at hM0 ⊢
        have hzero : (∏ j : Fin (m + 1), W z (y j) (p.1.2 j.castSucc) (p.1.2 j.succ)
            (p.2.1 (Fin.last (m + 1)) ⟨j.1, by omega⟩) (p.2.2 j)) = 0 := by
          refine Finset.prod_eq_zero (Finset.mem_univ (0 : Fin (m + 1))) ?_
          have hl : Fin.last (m + 1) = (Fin.last m).succ := rfl
          have h0 : (⟨(0 : Fin (m + 1)).1, by omega⟩ : Fin (2 * (m + 1) + 1)) = 0 := rfl
          rw [Fin.castSucc_zero, hl, h0, Bv, B0, Am, Br, hMt]
          cases side <;> simp [W]
        rw [hzero, mul_zero]
    . push Not at hH
      rcases hH with ⟨i0, hi0⟩
      have hzero : (∏ i : Fin (m + 1), ∏ j : Fin (2 * (m + 1) + 1),
          W (x i) (A7 y z j) (p.1.1 i j.castSucc) (p.1.1 i j.succ)
            (p.2.1 i.castSucc j) (p.2.1 i.succ j)) = 0 := by
        by_cases h0 : hT' i0 0 = false
        . have hL : hT' i0 (Fin.last (2 * m + 1)) = false := by
            cases hval : hT' i0 (Fin.last (2 * m + 1)) <;> simp [h0, hval] at hi0 ⊢
          refine Finset.prod_eq_zero (Finset.mem_univ i0.succ) ?_
          refine Finset.prod_eq_zero (Finset.mem_univ (Fin.last (2 * (m + 1)))) ?_
          have hlc : (Fin.last (2 * (m + 1)) : Fin (2 * (m + 1) + 1)).castSucc =
              ⟨(Fin.last (2 * m + 1)).1 + 1, by omega⟩ := by ext; simp; omega
          have hls : (Fin.last (2 * (m + 1)) : Fin (2 * (m + 1) + 1)).succ =
              Fin.last (2 * (m + 1) + 1) := by ext; simp
          have hics : i0.succ.castSucc = i0.castSucc.succ := rfl
          rw [hlc, hls, hics, Ao, Bt, Az, Az, hL]
          cases side <;> simp [W]
        . have h0t : hT' i0 0 = true := by cases hval : hT' i0 0 <;> simp [hval] at h0 ⊢
          refine Finset.prod_eq_zero (Finset.mem_univ i0.succ) ?_
          refine Finset.prod_eq_zero (Finset.mem_univ (0 : Fin (2 * (m + 1) + 1))) ?_
          have h0c : (0 : Fin (2 * (m + 1) + 1)).castSucc = 0 := Fin.castSucc_zero
          have h0s : (0 : Fin (2 * (m + 1) + 1)).succ =
              ⟨(0 : Fin (2 * m + 2)).1 + 1, by omega⟩ := by ext; simp
          have hics : i0.succ.castSucc = i0.castSucc.succ := rfl
          rw [h0c, h0s, hics, Bu, Ao, Am, Am, h0t]
          cases side <;> simp [W]
      rw [hzero, zero_mul]
  . rw [if_neg hB]
lemma Bz (m : ℕ) (x y : Fin m -> QOmega) (z : QOmega) :
    At m x y z = ∑ p : C2 m, Ac x y z p.1.1 p.1.2 p.2.1 p.2.2 := by
  symm; unfold At C2; simp_rw [Fintype.sum_prod_type]
lemma ZOdd_freeze_ω_sq {m : ℕ} (x y : Fin (m + 1) -> QOmega) (z : QOmega)
    (hx0 : x 0 = ω ^ 2 * y 0) :
    At (m + 1) x y z =
      ((ω - 1) * x 0 * (ω * y 0 - x 0) * (ω * z - x 0) * (ω * y 0 - z) * (∏ j : Fin m, (ω * y j.succ - x 0) ^ 2) * (∏ i : Fin m, (ω * y 0 - x i.succ) ^ 2)) * At m (x ∘ Fin.succ) (y ∘ Fin.succ) z := by
  rw [Bz, Bz]
  refine Bd
    (fun p : C2 (m + 1) => Ac x y z p.1.1 p.1.2 p.2.1 p.2.2)
    (fun q : C2 m => Ac (x ∘ Fin.succ) (y ∘ Fin.succ) z q.1.1 q.1.2 q.2.1 q.2.2)
    _ (A3 m true) (B2 m) (Di m true) ?_ ?_
  . rintro ⟨⟨hT, hM⟩, ⟨vT, vM⟩⟩ hne
    have hbdry : Aq hT hM vT vM := by
      by_contra hb; exact hne (by simp [Ac, hb])
    have hWT_ne : ∀ (i : Fin (m + 1)) (j : Fin (2 * (m + 1) + 1)),
        W (x i) (A7 y z j) (hT i j.castSucc) (hT i j.succ) (vT i.castSucc j) (vT i.succ j) ≠ 0 := by
      intro i j h0; apply hne
      simp only [Ac, hbdry, ↓reduceIte]
      rw [Finset.prod_eq_zero (Finset.mem_univ i) (Finset.prod_eq_zero (Finset.mem_univ j) h0), zero_mul]
    have hWM_ne : ∀ j : Fin (m + 1),
        W z (y j) (hM j.castSucc) (hM j.succ) (vT (Fin.last (m + 1)) ⟨j.1, by omega⟩) (vM j) ≠ 0 := by
      intro j h0; apply hne
      simp only [Ac, hbdry, ↓reduceIte]
      have hz : (∏ j : Fin (m + 1), W z (y j) (hM j.castSucc) (hM j.succ)
          (vT (Fin.last (m + 1)) ⟨j.1, by omega⟩) (vM j)) = 0 :=
        Finset.prod_eq_zero (Finset.mem_univ j) h0
      rw [hz, mul_zero]
    have hcorner : hT 0 ⟨1, by omega⟩ = true /\ vT ⟨1, by omega⟩ 0 = true := by
      have hw := hWT_ne 0 0
      rw [Fin.castSucc_zero, Fin.castSucc_zero, hx0, Ce, (hbdry.1 0).1, hbdry.2.2.1 0] at hw
      exact W_corner_ω_sq_ne_zero hw
    have hrow0 : ∀ (j : ℕ) (hj : j < 2 * m + 3),
        0 < j -> hT 0 ⟨j + 1, by omega⟩ = true /\ vT ⟨1, by omega⟩ ⟨j, hj⟩ = false := by
      intro j
      induction j with
      | zero => intro _ h0; omega
      | succ j ih =>
        intro hj _
        have hprev : hT 0 ⟨j + 1, by omega⟩ = true := by
          cases j with
          | zero => exact hcorner.1
          | succ j' => exact (ih (by omega) (by omega)).1
        have hw := hWT_ne 0 ⟨j + 1, hj⟩
        have hcs : (⟨j + 1, hj⟩ : Fin (2 * (m + 1) + 1)).castSucc = ⟨j + 1, by omega⟩ := rfl
        have hsc : (⟨j + 1, hj⟩ : Fin (2 * (m + 1) + 1)).succ = ⟨j + 2, by omega⟩ := rfl
        rw [Fin.castSucc_zero, hcs, hsc, hprev, hbdry.2.2.1 ⟨j + 1, hj⟩] at hw
        exact Cu hw
    have hcol0 : ∀ (i : ℕ) (hi : i < m + 1),
        0 < i -> hT ⟨i, hi⟩ ⟨1, by omega⟩ = false /\ vT ⟨i + 1, by omega⟩ 0 = true := by
      intro i
      induction i with
      | zero => intro _ h0; omega
      | succ i ih =>
        intro hi _
        have hprev : vT ⟨i + 1, by omega⟩ 0 = true := by
          cases i with
          | zero => exact hcorner.2
          | succ i' => exact (ih (by omega) (by omega)).2
        have hw := hWT_ne ⟨i + 1, hi⟩ 0
        have h0c : (0 : Fin (2 * (m + 1) + 1)).castSucc = 0 := Fin.castSucc_zero
        have h0s : (0 : Fin (2 * (m + 1) + 1)).succ = ⟨1, by omega⟩ := rfl
        have hic : (⟨i + 1, hi⟩ : Fin (m + 1)).castSucc = ⟨i + 1, by omega⟩ := rfl
        have his : (⟨i + 1, hi⟩ : Fin (m + 1)).succ = ⟨i + 2, by omega⟩ := rfl
        rw [h0c, h0s, hic, his, (hbdry.1 ⟨i + 1, hi⟩).1, hprev] at hw
        exact C6 hw
    have hmid0 : hM ⟨1, by omega⟩ = false /\ vM 0 = true := by
      have hw := hWM_ne 0
      have htop : vT (Fin.last (m + 1)) 0 = true := by
        cases m with
        | zero => exact hcorner.2
        | succ m' => exact (hcol0 (m' + 1) (by omega) (by omega)).2
      have h0j : (⟨(0 : Fin (m + 1)).1, by omega⟩ : Fin (2 * (m + 1) + 1)) = 0 := rfl
      rw [Fin.castSucc_zero, h0j, hbdry.2.1, htop] at hw
      exact C6 hw
    have hbotR : vT (Fin.last (m + 1)) (Fin.last (2 * (m + 1))) = false := by
      have hs := hbdry.2.2.2.2 0
      have hL : (⟨2 * (m + 1) - (0 : Fin (m + 1)).1, by omega⟩ : Fin (2 * (m + 1) + 1)) =
          Fin.last (2 * (m + 1)) := by ext; simp
      rw [hL, hmid0.2] at hs; exact hs
    have hcolR : ∀ (d : ℕ) (hd : d < m),
        hT ⟨m - d, by omega⟩ ⟨2 * m + 2, by omega⟩ = true ∧
        vT ⟨m - d, by omega⟩ (Fin.last (2 * (m + 1))) = false := by
      intro d
      induction d with
      | zero =>
        intro hd
        have hw := hWT_ne ⟨m, by omega⟩ (Fin.last (2 * (m + 1)))
        have hlc : (Fin.last (2 * (m + 1)) : Fin (2 * (m + 1) + 1)).castSucc =
            ⟨2 * m + 2, by omega⟩ := by ext; simp; omega
        have hls : (Fin.last (2 * (m + 1)) : Fin (2 * (m + 1) + 1)).succ =
            Fin.last (2 * (m + 1) + 1) := by ext; simp
        have his : (⟨m, by omega⟩ : Fin (m + 1)).succ = Fin.last (m + 1) := by ext; simp
        rw [hlc, hls, his, (hbdry.1 ⟨m, by omega⟩).2, hbotR] at hw
        exact Bp hw
      | succ d ih =>
        intro hd
        have hprev : vT ⟨m - d, by omega⟩ (Fin.last (2 * (m + 1))) = false := (ih (by omega)).2
        have hw := hWT_ne ⟨m - (d + 1), by omega⟩ (Fin.last (2 * (m + 1)))
        have hlc : (Fin.last (2 * (m + 1)) : Fin (2 * (m + 1) + 1)).castSucc =
            ⟨2 * m + 2, by omega⟩ := by ext; simp; omega
        have hls : (Fin.last (2 * (m + 1)) : Fin (2 * (m + 1) + 1)).succ =
            Fin.last (2 * (m + 1) + 1) := by ext; simp
        have his : (⟨m - (d + 1), by omega⟩ : Fin (m + 1)).succ = ⟨m - d, by omega⟩ := by
          ext; simp; omega
        rw [hlc, hls, his, (hbdry.1 ⟨m - (d + 1), by omega⟩).2, hprev] at hw
        exact Bp hw
    apply Prod.ext <;> apply Prod.ext
    . funext i j
      dsimp [A3, B2]
      by_cases hi : i.1 = 0
      . rw [dif_pos hi]
        have hi0 : i = 0 := Fin.ext hi; rw [hi0]
        by_cases hj0 : j.1 = 0
        . have hj' : j = 0 := Fin.ext hj0; rw [hj', (hbdry.1 0).1]; simp
        . simp only [show 0 < j.1 by omega, decide_true]
          by_cases hj1 : j.1 = 1
          . have hj' : j = ⟨1, by omega⟩ := Fin.ext hj1; rw [hj', hcorner.1]
          . have hj' : j = ⟨(j.1 - 1) + 1, by omega⟩ := Fin.ext (by dsimp; omega)
            rw [hj']; exact (hrow0 (j.1 - 1) (by omega) (by omega)).1.symm
      . rw [dif_neg hi]
        by_cases hj0 : j.1 = 0
        . rw [dif_pos hj0]; have hj' : j = 0 := Fin.ext hj0; rw [hj', (hbdry.1 i).1]
        . rw [dif_neg hj0]
          by_cases hjL : j.1 = 2 * m + 3
          . rw [dif_pos hjL]
            have hj' : j = Fin.last (2 * (m + 1) + 1) := Fin.ext (by simp; omega)
            rw [hj', (hbdry.1 i).2]
          . rw [dif_neg hjL]; congr 1 <;> (ext; dsimp; omega)
    . funext j
      dsimp [A3, B2]
      by_cases hj0 : j.1 = 0
      . rw [if_pos hj0]; have hj' : j = 0 := Fin.ext hj0; rw [hj', hbdry.2.1]
      . rw [if_neg hj0]; congr 1; ext; dsimp; omega
    . funext i j
      dsimp [A3, B2]
      by_cases hi : i.1 = 0
      . rw [if_pos hi]; have hi0 : i = 0 := Fin.ext hi; rw [hi0, hbdry.2.2.1 j]
      . rw [if_neg hi]
        by_cases hj0 : j.1 = 0
        . rw [if_pos hj0]
          have hj' : j = 0 := Fin.ext hj0; rw [hj']
          by_cases hi1 : i.1 = 1
          . have hi' : i = ⟨1, by omega⟩ := Fin.ext hi1; rw [hi', hcorner.2]
          . have hi' : i = ⟨(i.1 - 1) + 1, by omega⟩ := Fin.ext (by dsimp; omega)
            rw [hi']; exact (hcol0 (i.1 - 1) (by omega) (by omega)).2.symm
        . rw [if_neg hj0]
          by_cases hjL : j.1 = 2 * m + 2
          . rw [dif_pos hjL]
            have hj' : j = Fin.last (2 * (m + 1)) := Fin.ext (by simp; omega); rw [hj']
            by_cases hi1 : i.1 = 1
            . have hi' : i = ⟨1, by omega⟩ := Fin.ext hi1
              have h0 := (hrow0 (2 * m + 2) (by omega) (by omega)).2
              have hle : (⟨2 * m + 2, by omega⟩ : Fin (2 * (m + 1) + 1)) =
                  Fin.last (2 * (m + 1)) := by ext; simp; omega
              rw [hle] at h0; rw [hi', h0]; rfl
            . by_cases hiL : i.1 = m + 1
              . have hi' : i = Fin.last (m + 1) := Fin.ext hiL; rw [hi', hbotR]; rfl
              . have hi' : i = ⟨m - (m - i.1), by omega⟩ := Fin.ext (by dsimp; omega)
                rw [hi']; exact (hcolR (m - i.1) (by omega)).2.symm
          . rw [dif_neg hjL]; congr 1 <;> (ext; dsimp; omega)
    . funext j
      dsimp [A3, B2]
      by_cases hj0 : j.1 = 0
      . rw [dif_pos hj0]; have hj' : j = 0 := Fin.ext hj0; rw [hj', hmid0.2]
      . rw [dif_neg hj0]; congr 1; ext; dsimp; omega
  . rintro ⟨⟨hT', hM'⟩, ⟨vT', vM'⟩⟩
    by_cases hB' : Aq hT' hM' vT' vM'
    . have hB := D9 m true hT' hM' vT' vM' hB'
      simp only [Ac, hB, hB', ↓reduceIte]
      rw [Fin.prod_univ_succ]
      conv_lhs => arg 2; rw [Fin.prod_univ_succ]
      have hrow0 : (∏ j : Fin (2 * (m + 1) + 1),
          W (x 0) (A7 y z j)
            ((A3 m true ((hT', hM'), (vT', vM'))).1.1 0 j.castSucc)
            ((A3 m true ((hT', hM'), (vT', vM'))).1.1 0 j.succ)
            ((A3 m true ((hT', hM'), (vT', vM'))).2.1 (0 : Fin (m + 1)).castSucc j)
            ((A3 m true ((hT', hM'), (vT', vM'))).2.1 (0 : Fin (m + 1)).succ j)) =
          (ω - 1) * x 0 * (ω * y 0 - x 0) * (ω * z - x 0) * ∏ j : Fin m, (ω * y j.succ - x 0) ^ 2 := by
        rw [Cc]
        have h0 : W (x 0) (A7 y z 0)
            ((A3 m true ((hT', hM'), (vT', vM'))).1.1 0 (0 : Fin (2 * (m + 1) + 1)).castSucc)
            ((A3 m true ((hT', hM'), (vT', vM'))).1.1 0 (0 : Fin (2 * (m + 1) + 1)).succ)
            ((A3 m true ((hT', hM'), (vT', vM'))).2.1 (0 : Fin (m + 1)).castSucc 0)
            ((A3 m true ((hT', hM'), (vT', vM'))).2.1 (0 : Fin (m + 1)).succ 0) =
            (ω - 1) * x 0 := by
          rw [Fin.castSucc_zero, Fin.castSucc_zero, Ce, Ad, Ad, B6, Am]
          simp [Nat.mod_eq_of_lt (show 1 < 2 * (m + 1) + 2 by omega), W]
        have hL : W (x 0) (A7 y z (Fin.last (2 * (m + 1))))
            ((A3 m true ((hT', hM'), (vT', vM'))).1.1 0 (Fin.last (2 * (m + 1))).castSucc)
            ((A3 m true ((hT', hM'), (vT', vM'))).1.1 0 (Fin.last (2 * (m + 1))).succ)
            ((A3 m true ((hT', hM'), (vT', vM'))).2.1 (0 : Fin (m + 1)).castSucc (Fin.last (2 * (m + 1))))
            ((A3 m true ((hT', hM'), (vT', vM'))).2.1 (0 : Fin (m + 1)).succ (Fin.last (2 * (m + 1)))) =
            ω * y 0 - x 0 := by
          rw [Fin.castSucc_zero, Cp, Ad, Ad, B6, Az]
          simp [W]
        have hM : (∏ j : Fin (2 * m + 1),
            W (x 0) (A7 y z ⟨j.1 + 1, by omega⟩)
              ((A3 m true ((hT', hM'), (vT', vM'))).1.1 0 (⟨j.1 + 1, by omega⟩ : Fin (2 * (m + 1) + 1)).castSucc)
              ((A3 m true ((hT', hM'), (vT', vM'))).1.1 0 (⟨j.1 + 1, by omega⟩ : Fin (2 * (m + 1) + 1)).succ)
              ((A3 m true ((hT', hM'), (vT', vM'))).2.1 (0 : Fin (m + 1)).castSucc ⟨j.1 + 1, by omega⟩)
              ((A3 m true ((hT', hM'), (vT', vM'))).2.1 (0 : Fin (m + 1)).succ ⟨j.1 + 1, by omega⟩)) =
            (ω * z - x 0) * ∏ j : Fin m, (ω * y j.succ - x 0) ^ 2 := by
          have hterm : ∀ j : Fin (2 * m + 1),
              W (x 0) (A7 y z ⟨j.1 + 1, by omega⟩)
                ((A3 m true ((hT', hM'), (vT', vM'))).1.1 0 (⟨j.1 + 1, by omega⟩ : Fin (2 * (m + 1) + 1)).castSucc)
                ((A3 m true ((hT', hM'), (vT', vM'))).1.1 0 (⟨j.1 + 1, by omega⟩ : Fin (2 * (m + 1) + 1)).succ)
                ((A3 m true ((hT', hM'), (vT', vM'))).2.1 (0 : Fin (m + 1)).castSucc ⟨j.1 + 1, by omega⟩)
                ((A3 m true ((hT', hM'), (vT', vM'))).2.1 (0 : Fin (m + 1)).succ ⟨j.1 + 1, by omega⟩) =
              ω * A7 (y ∘ Fin.succ) z j - x 0 := by
            intro j
            rw [Fin.castSucc_zero, C8, Ad, Ad, B6, Ag, hB'.2.2.1 j]
            simp [W]
          simp_rw [hterm]
          rw [Eq (y ∘ Fin.succ) z (fun t => ω * t - x 0), <- Finset.prod_pow]
          rfl
        rw [h0, hL, hM]; ring
      have hrows : (∏ i : Fin m, ∏ j : Fin (2 * (m + 1) + 1),
          W (x i.succ) (A7 y z j)
            ((A3 m true ((hT', hM'), (vT', vM'))).1.1 i.succ j.castSucc)
            ((A3 m true ((hT', hM'), (vT', vM'))).1.1 i.succ j.succ)
            ((A3 m true ((hT', hM'), (vT', vM'))).2.1 i.succ.castSucc j)
            ((A3 m true ((hT', hM'), (vT', vM'))).2.1 i.succ.succ j)) =
          (∏ i : Fin m, (ω * y 0 - x i.succ) ^ 2) * (∏ i : Fin m, ∏ j : Fin (2 * m + 1),
            W ((x ∘ Fin.succ) i) (A7 (y ∘ Fin.succ) z j)
              (hT' i j.castSucc) (hT' i j.succ) (vT' i.castSucc j) (vT' i.succ j)) := by
        rw [<- Finset.prod_mul_distrib]
        refine Finset.prod_congr rfl fun i _ => ?_
        rw [Cc]
        have hics : i.succ.castSucc = i.castSucc.succ := rfl
        have h0c : (0 : Fin (2 * (m + 1) + 1)).castSucc = 0 := Fin.castSucc_zero
        have h0s : (0 : Fin (2 * (m + 1) + 1)).succ =
            ⟨(0 : Fin (2 * m + 2)).1 + 1, by omega⟩ := by ext; simp
        have hlc : (Fin.last (2 * (m + 1)) : Fin (2 * (m + 1) + 1)).castSucc =
            ⟨(Fin.last (2 * m + 1)).1 + 1, by omega⟩ := by ext; simp; omega
        have hls : (Fin.last (2 * (m + 1)) : Fin (2 * (m + 1) + 1)).succ =
            Fin.last (2 * (m + 1) + 1) := by ext; simp
        have hL : W (x i.succ) (A7 y z 0)
            ((A3 m true ((hT', hM'), (vT', vM'))).1.1 i.succ (0 : Fin (2 * (m + 1) + 1)).castSucc)
            ((A3 m true ((hT', hM'), (vT', vM'))).1.1 i.succ (0 : Fin (2 * (m + 1) + 1)).succ)
            ((A3 m true ((hT', hM'), (vT', vM'))).2.1 i.succ.castSucc 0)
            ((A3 m true ((hT', hM'), (vT', vM'))).2.1 i.succ.succ 0) =
            ω * y 0 - x i.succ := by
          rw [Ce, h0c, h0s, hics, Bu, Ao, Am, Am, (hB'.1 i).1]
          simp [W]
        have hR : W (x i.succ) (A7 y z (Fin.last (2 * (m + 1))))
            ((A3 m true ((hT', hM'), (vT', vM'))).1.1 i.succ (Fin.last (2 * (m + 1))).castSucc)
            ((A3 m true ((hT', hM'), (vT', vM'))).1.1 i.succ (Fin.last (2 * (m + 1))).succ)
            ((A3 m true ((hT', hM'), (vT', vM'))).2.1 i.succ.castSucc (Fin.last (2 * (m + 1))))
            ((A3 m true ((hT', hM'), (vT', vM'))).2.1 i.succ.succ (Fin.last (2 * (m + 1)))) =
            ω * y 0 - x i.succ := by
          rw [Cp, hlc, hls, hics, Ao, Bt, Az, Az, (hB'.1 i).2]
          simp [W]
        have hM : (∏ j : Fin (2 * m + 1),
            W (x i.succ) (A7 y z ⟨j.1 + 1, by omega⟩)
              ((A3 m true ((hT', hM'), (vT', vM'))).1.1 i.succ (⟨j.1 + 1, by omega⟩ : Fin (2 * (m + 1) + 1)).castSucc)
              ((A3 m true ((hT', hM'), (vT', vM'))).1.1 i.succ (⟨j.1 + 1, by omega⟩ : Fin (2 * (m + 1) + 1)).succ)
              ((A3 m true ((hT', hM'), (vT', vM'))).2.1 i.succ.castSucc ⟨j.1 + 1, by omega⟩)
              ((A3 m true ((hT', hM'), (vT', vM'))).2.1 i.succ.succ ⟨j.1 + 1, by omega⟩)) =
            ∏ j : Fin (2 * m + 1),
              W ((x ∘ Fin.succ) i) (A7 (y ∘ Fin.succ) z j)
                (hT' i j.castSucc) (hT' i j.succ) (vT' i.castSucc j) (vT' i.succ j) := by
          refine Finset.prod_congr rfl fun j _ => ?_
          have h1 : (⟨j.1 + 1, by omega⟩ : Fin (2 * (m + 1) + 1)).castSucc =
              ⟨j.castSucc.1 + 1, by omega⟩ := rfl
          have h2 : (⟨j.1 + 1, by omega⟩ : Fin (2 * (m + 1) + 1)).succ =
              ⟨j.succ.1 + 1, by omega⟩ := rfl
          rw [C8, h1, h2, hics, Ao, Ao, Ag, Ag]
          rfl
        rw [hL, hR, hM]; ring
      have hmid0 : W z (y 0)
          ((A3 m true ((hT', hM'), (vT', vM'))).1.2 (0 : Fin (m + 1)).castSucc)
          ((A3 m true ((hT', hM'), (vT', vM'))).1.2 (0 : Fin (m + 1)).succ)
          ((A3 m true ((hT', hM'), (vT', vM'))).2.1 (Fin.last (m + 1)) ⟨(0 : Fin (m + 1)).1, by omega⟩)
          ((A3 m true ((hT', hM'), (vT', vM'))).2.2 0) = ω * y 0 - z := by
        have hl : Fin.last (m + 1) = (Fin.last m).succ := rfl
        have h0 : (⟨(0 : Fin (m + 1)).1, by omega⟩ : Fin (2 * (m + 1) + 1)) = 0 := rfl
        rw [Fin.castSucc_zero, hl, h0, Bv, B0, Am, Br, hB'.2.1]
        simp [W]
      have hmidR : (∏ j : Fin m, W z (y j.succ)
          ((A3 m true ((hT', hM'), (vT', vM'))).1.2 j.succ.castSucc)
          ((A3 m true ((hT', hM'), (vT', vM'))).1.2 j.succ.succ)
          ((A3 m true ((hT', hM'), (vT', vM'))).2.1 (Fin.last (m + 1)) ⟨j.succ.1, by omega⟩)
          ((A3 m true ((hT', hM'), (vT', vM'))).2.2 j.succ)) =
          ∏ j : Fin m, W z ((y ∘ Fin.succ) j) (hM' j.castSucc) (hM' j.succ)
            (vT' (Fin.last m) ⟨j.1, by omega⟩) (vM' j) := by
        refine Finset.prod_congr rfl fun j _ => ?_
        have hl : Fin.last (m + 1) = (Fin.last m).succ := rfl
        have hcs : j.succ.castSucc = j.castSucc.succ := rfl
        have hj : (⟨j.succ.1, by omega⟩ : Fin (2 * (m + 1) + 1)) =
            ⟨(⟨j.1, by omega⟩ : Fin (2 * m + 1)).1 + 1, by omega⟩ := rfl
        rw [hl, hcs, hj, B0, B0, Ag, Bs]
        rfl
      rw [hrow0, hrows, hmid0, hmidR]; ring
    . rw [C9 m true x y z hT' hM' vT' vM' hB']
      simp [Ac, hB']
lemma ZOdd_freeze_ω {m : ℕ} (x y : Fin (m + 1) -> QOmega) (z : QOmega)
    (hx0 : x 0 = ω * y 0) :
    At (m + 1) x y z =
      ((ω - 1) * x 0 * (ω * x 0 - y 0) * (ω * x 0 - z) * (ω * z - y 0) * (∏ j : Fin m, (ω * x 0 - y j.succ) ^ 2) * (∏ i : Fin m, (ω * x i.succ - y 0) ^ 2)) * At m (x ∘ Fin.succ) (y ∘ Fin.succ) z := by
  rw [Bz, Bz]
  refine Bd
    (fun p : C2 (m + 1) => Ac x y z p.1.1 p.1.2 p.2.1 p.2.2)
    (fun q : C2 m => Ac (x ∘ Fin.succ) (y ∘ Fin.succ) z q.1.1 q.1.2 q.2.1 q.2.2)
    _ (A3 m false) (B2 m) (Di m false) ?_ ?_
  . rintro ⟨⟨hT, hM⟩, ⟨vT, vM⟩⟩ hne
    have hbdry : Aq hT hM vT vM := by
      by_contra hb; exact hne (by simp [Ac, hb])
    have hWT_ne : ∀ (i : Fin (m + 1)) (j : Fin (2 * (m + 1) + 1)),
        W (x i) (A7 y z j) (hT i j.castSucc) (hT i j.succ) (vT i.castSucc j) (vT i.succ j) ≠ 0 := by
      intro i j h0; apply hne
      simp only [Ac, hbdry, ↓reduceIte]
      rw [Finset.prod_eq_zero (Finset.mem_univ i) (Finset.prod_eq_zero (Finset.mem_univ j) h0), zero_mul]
    have hWM_ne : ∀ j : Fin (m + 1),
        W z (y j) (hM j.castSucc) (hM j.succ) (vT (Fin.last (m + 1)) ⟨j.1, by omega⟩) (vM j) ≠ 0 := by
      intro j h0; apply hne
      simp only [Ac, hbdry, ↓reduceIte]
      have hz : (∏ j : Fin (m + 1), W z (y j) (hM j.castSucc) (hM j.succ)
          (vT (Fin.last (m + 1)) ⟨j.1, by omega⟩) (vM j)) = 0 :=
        Finset.prod_eq_zero (Finset.mem_univ j) h0
      rw [hz, mul_zero]
    have hcorner : hT 0 ⟨2 * m + 2, by omega⟩ = false ∧
        vT ⟨1, by omega⟩ (Fin.last (2 * (m + 1))) = true := by
      have hw := hWT_ne 0 (Fin.last (2 * (m + 1)))
      have hlc : (Fin.last (2 * (m + 1)) : Fin (2 * (m + 1) + 1)).castSucc =
          ⟨2 * m + 2, by omega⟩ := by ext; simp; omega
      have hls : (Fin.last (2 * (m + 1)) : Fin (2 * (m + 1) + 1)).succ =
          Fin.last (2 * (m + 1) + 1) := by ext; simp
      rw [Fin.castSucc_zero, hx0, Cp, hlc, hls, (hbdry.1 0).2, hbdry.2.2.1 (Fin.last (2 * (m + 1)))] at hw
      exact W_corner_ω_ne_zero hw
    have hrow0 : ∀ (d : ℕ) (hd : d <= 2 * m + 1),
        hT 0 ⟨2 * m + 1 - d, by omega⟩ = false ∧
        vT ⟨1, by omega⟩ ⟨2 * m + 1 - d, by omega⟩ = false := by
      intro d
      induction d with
      | zero =>
        intro hd
        have hw := hWT_ne 0 ⟨2 * m + 1, by omega⟩
        have hcs : (⟨2 * m + 1, by omega⟩ : Fin (2 * (m + 1) + 1)).castSucc =
            ⟨2 * m + 1, by omega⟩ := rfl
        have hsc : (⟨2 * m + 1, by omega⟩ : Fin (2 * (m + 1) + 1)).succ =
            ⟨2 * m + 2, by omega⟩ := rfl
        rw [Fin.castSucc_zero, hcs, hsc, hcorner.1, hbdry.2.2.1 ⟨2 * m + 1, by omega⟩] at hw
        exact Bo hw
      | succ d ih =>
        intro hd
        have hprev : hT 0 ⟨2 * m + 1 - d, by omega⟩ = false := (ih (by omega)).1
        have hw := hWT_ne 0 ⟨2 * m + 1 - (d + 1), by omega⟩
        have hcs : (⟨2 * m + 1 - (d + 1), by omega⟩ : Fin (2 * (m + 1) + 1)).castSucc =
            ⟨2 * m + 1 - (d + 1), by omega⟩ := rfl
        have hsc : (⟨2 * m + 1 - (d + 1), by omega⟩ : Fin (2 * (m + 1) + 1)).succ =
            ⟨2 * m + 1 - d, by omega⟩ := by ext; simp; omega
        rw [Fin.castSucc_zero, hcs, hsc, hprev, hbdry.2.2.1 ⟨2 * m + 1 - (d + 1), by omega⟩] at hw
        exact Bo hw
    have hcolR : ∀ (i : ℕ) (hi : i < m + 1),
        0 < i -> hT ⟨i, hi⟩ ⟨2 * m + 2, by omega⟩ = true ∧
          vT ⟨i + 1, by omega⟩ (Fin.last (2 * (m + 1))) = true := by
      intro i
      induction i with
      | zero => intro _ h0; omega
      | succ i ih =>
        intro hi _
        have hprev : vT ⟨i + 1, by omega⟩ (Fin.last (2 * (m + 1))) = true := by
          cases i with
          | zero => exact hcorner.2
          | succ i' => exact (ih (by omega) (by omega)).2
        have hw := hWT_ne ⟨i + 1, hi⟩ (Fin.last (2 * (m + 1)))
        have hlc : (Fin.last (2 * (m + 1)) : Fin (2 * (m + 1) + 1)).castSucc =
            ⟨2 * m + 2, by omega⟩ := by ext; simp; omega
        have hls : (Fin.last (2 * (m + 1)) : Fin (2 * (m + 1) + 1)).succ =
            Fin.last (2 * (m + 1) + 1) := by ext; simp
        have hic : (⟨i + 1, hi⟩ : Fin (m + 1)).castSucc = ⟨i + 1, by omega⟩ := rfl
        have his : (⟨i + 1, hi⟩ : Fin (m + 1)).succ = ⟨i + 2, by omega⟩ := rfl
        rw [hlc, hls, hic, his, (hbdry.1 ⟨i + 1, hi⟩).2, hprev] at hw
        exact Cx hw
    have hvM0 : vM 0 = false := by
      have hs := hbdry.2.2.2.2 0
      have hL : (⟨2 * (m + 1) - (0 : Fin (m + 1)).1, by omega⟩ : Fin (2 * (m + 1) + 1)) =
          Fin.last (2 * (m + 1)) := by ext; simp
      have hbotR : vT (Fin.last (m + 1)) (Fin.last (2 * (m + 1))) = true := by
        cases m with
        | zero => exact hcorner.2
        | succ m' => exact (hcolR (m' + 1) (by omega) (by omega)).2
      rw [hL, hbotR] at hs
      cases hv : vM 0 <;> simp [hv] at hs ⊢
    have hmid0 : hM ⟨1, by omega⟩ = false /\ vT (Fin.last (m + 1)) 0 = false := by
      have hw := hWM_ne 0
      have h0j : (⟨(0 : Fin (m + 1)).1, by omega⟩ : Fin (2 * (m + 1) + 1)) = 0 := rfl
      rw [Fin.castSucc_zero, h0j, hbdry.2.1, hvM0] at hw
      exact Bh hw
    have hcolL : ∀ (d : ℕ) (hd : d < m),
        hT ⟨m - d, by omega⟩ ⟨1, by omega⟩ = false ∧
        vT ⟨m - d, by omega⟩ 0 = false := by
      intro d
      induction d with
      | zero =>
        intro hd
        have hw := hWT_ne ⟨m, by omega⟩ 0
        have h0c : (0 : Fin (2 * (m + 1) + 1)).castSucc = 0 := Fin.castSucc_zero
        have h0s : (0 : Fin (2 * (m + 1) + 1)).succ = ⟨1, by omega⟩ := rfl
        have his : (⟨m, by omega⟩ : Fin (m + 1)).succ = Fin.last (m + 1) := by ext; simp
        rw [h0c, h0s, his, (hbdry.1 ⟨m, by omega⟩).1, hmid0.2] at hw
        exact Bh hw
      | succ d ih =>
        intro hd
        have hprev : vT ⟨m - d, by omega⟩ 0 = false := (ih (by omega)).2
        have hw := hWT_ne ⟨m - (d + 1), by omega⟩ 0
        have h0c : (0 : Fin (2 * (m + 1) + 1)).castSucc = 0 := Fin.castSucc_zero
        have h0s : (0 : Fin (2 * (m + 1) + 1)).succ = ⟨1, by omega⟩ := rfl
        have his : (⟨m - (d + 1), by omega⟩ : Fin (m + 1)).succ = ⟨m - d, by omega⟩ := by
          ext; simp; omega
        rw [h0c, h0s, his, (hbdry.1 ⟨m - (d + 1), by omega⟩).1, hprev] at hw
        exact Bh hw
    apply Prod.ext <;> apply Prod.ext
    . funext i j
      dsimp [A3, B2]
      by_cases hi : i.1 = 0
      . rw [dif_pos hi]; have hi0 : i = 0 := Fin.ext hi; rw [hi0]
        by_cases hjL : j.1 = 2 * m + 3
        . simp only [hjL, decide_true]
          have hj' : j = Fin.last (2 * (m + 1) + 1) := Fin.ext (by simp; omega)
          rw [hj', (hbdry.1 0).2]
        . simp only [hjL, decide_false]
          by_cases hj1 : j.1 = 2 * m + 2
          . have hj' : j = ⟨2 * m + 2, by omega⟩ := Fin.ext hj1; rw [hj', hcorner.1]
          . have hj' : j = ⟨2 * m + 1 - (2 * m + 1 - j.1), by omega⟩ := Fin.ext (by dsimp; omega)
            rw [hj']; exact (hrow0 (2 * m + 1 - j.1) (by omega)).1.symm
      . rw [dif_neg hi]
        by_cases hj0 : j.1 = 0
        . rw [dif_pos hj0]; have hj' : j = 0 := Fin.ext hj0; rw [hj', (hbdry.1 i).1]
        . rw [dif_neg hj0]
          by_cases hjL : j.1 = 2 * m + 3
          . rw [dif_pos hjL]
            have hj' : j = Fin.last (2 * (m + 1) + 1) := Fin.ext (by simp; omega)
            rw [hj', (hbdry.1 i).2]
          . rw [dif_neg hjL]; congr 1 <;> (ext; dsimp; omega)
    . funext j
      dsimp [A3, B2]
      by_cases hj0 : j.1 = 0
      . rw [if_pos hj0]; have hj' : j = 0 := Fin.ext hj0; rw [hj', hbdry.2.1]
      . rw [if_neg hj0]; congr 1; ext; dsimp; omega
    . funext i j
      dsimp [A3, B2]
      by_cases hi : i.1 = 0
      . rw [if_pos hi]; have hi0 : i = 0 := Fin.ext hi; rw [hi0, hbdry.2.2.1 j]
      . rw [if_neg hi]
        by_cases hj0 : j.1 = 0
        . rw [if_pos hj0]; have hj' : j = 0 := Fin.ext hj0; rw [hj']
          by_cases hi1 : i.1 = 1
          . have hi' : i = ⟨1, by omega⟩ := Fin.ext hi1
            have h0 := (hrow0 (2 * m + 1) (le_refl _)).2
            have hz : (⟨2 * m + 1 - (2 * m + 1), by omega⟩ : Fin (2 * (m + 1) + 1)) = 0 := by
              ext; simp
            rw [hz] at h0; rw [hi', h0]
          . by_cases hiL : i.1 = m + 1
            . have hi' : i = Fin.last (m + 1) := Fin.ext hiL; rw [hi', hmid0.2]
            . have hi' : i = ⟨m - (m - i.1), by omega⟩ := Fin.ext (by dsimp; omega)
              rw [hi']; exact (hcolL (m - i.1) (by omega)).2.symm
        . rw [if_neg hj0]
          by_cases hjL : j.1 = 2 * m + 2
          . rw [dif_pos hjL]
            have hj' : j = Fin.last (2 * (m + 1)) := Fin.ext (by simp; omega); rw [hj']
            by_cases hi1 : i.1 = 1
            . have hi' : i = ⟨1, by omega⟩ := Fin.ext hi1; rw [hi', hcorner.2]; rfl
            . have hi' : i = ⟨(i.1 - 1) + 1, by omega⟩ := Fin.ext (by dsimp; omega)
              rw [hi']; exact (hcolR (i.1 - 1) (by omega) (by omega)).2.symm
          . rw [dif_neg hjL]; congr 1 <;> (ext; dsimp; omega)
    . funext j
      dsimp [A3, B2]
      by_cases hj0 : j.1 = 0
      . rw [dif_pos hj0]; have hj' : j = 0 := Fin.ext hj0; rw [hj', hvM0]
      . rw [dif_neg hj0]; congr 1; ext; dsimp; omega
  . rintro ⟨⟨hT', hM'⟩, ⟨vT', vM'⟩⟩
    by_cases hB' : Aq hT' hM' vT' vM'
    . have hB := D9 m false hT' hM' vT' vM' hB'
      simp only [Ac, hB, hB', ↓reduceIte]
      rw [Fin.prod_univ_succ]
      conv_lhs => arg 2; rw [Fin.prod_univ_succ]
      have hrow0 : (∏ j : Fin (2 * (m + 1) + 1),
          W (x 0) (A7 y z j)
            ((A3 m false ((hT', hM'), (vT', vM'))).1.1 0 j.castSucc)
            ((A3 m false ((hT', hM'), (vT', vM'))).1.1 0 j.succ)
            ((A3 m false ((hT', hM'), (vT', vM'))).2.1 (0 : Fin (m + 1)).castSucc j)
            ((A3 m false ((hT', hM'), (vT', vM'))).2.1 (0 : Fin (m + 1)).succ j)) =
          (ω - 1) * x 0 * (ω * x 0 - y 0) * (ω * x 0 - z) * ∏ j : Fin m, (ω * x 0 - y j.succ) ^ 2 := by
        rw [Cc]
        have h0 : W (x 0) (A7 y z 0)
            ((A3 m false ((hT', hM'), (vT', vM'))).1.1 0 (0 : Fin (2 * (m + 1) + 1)).castSucc)
            ((A3 m false ((hT', hM'), (vT', vM'))).1.1 0 (0 : Fin (2 * (m + 1) + 1)).succ)
            ((A3 m false ((hT', hM'), (vT', vM'))).2.1 (0 : Fin (m + 1)).castSucc 0)
            ((A3 m false ((hT', hM'), (vT', vM'))).2.1 (0 : Fin (m + 1)).succ 0) =
            ω * x 0 - y 0 := by
          rw [Fin.castSucc_zero, Fin.castSucc_zero, Ce, Ad, Ad, B6, Am]
          simp [Nat.mod_eq_of_lt (show 1 < 2 * (m + 1) + 2 by omega), W]
        have hL : W (x 0) (A7 y z (Fin.last (2 * (m + 1))))
            ((A3 m false ((hT', hM'), (vT', vM'))).1.1 0 (Fin.last (2 * (m + 1))).castSucc)
            ((A3 m false ((hT', hM'), (vT', vM'))).1.1 0 (Fin.last (2 * (m + 1))).succ)
            ((A3 m false ((hT', hM'), (vT', vM'))).2.1 (0 : Fin (m + 1)).castSucc (Fin.last (2 * (m + 1))))
            ((A3 m false ((hT', hM'), (vT', vM'))).2.1 (0 : Fin (m + 1)).succ (Fin.last (2 * (m + 1)))) =
            (ω - 1) * x 0 := by
          rw [Fin.castSucc_zero, Cp, Ad, Ad, B6, Az]
          have hne : ¬ (2 * (m + 1) = 2 * m + 3) := by omega
          have heq : 2 * (m + 1) + 1 = 2 * m + 3 := by omega
          simp [hne, heq, W]
        have hM : (∏ j : Fin (2 * m + 1),
            W (x 0) (A7 y z ⟨j.1 + 1, by omega⟩)
              ((A3 m false ((hT', hM'), (vT', vM'))).1.1 0 (⟨j.1 + 1, by omega⟩ : Fin (2 * (m + 1) + 1)).castSucc)
              ((A3 m false ((hT', hM'), (vT', vM'))).1.1 0 (⟨j.1 + 1, by omega⟩ : Fin (2 * (m + 1) + 1)).succ)
              ((A3 m false ((hT', hM'), (vT', vM'))).2.1 (0 : Fin (m + 1)).castSucc ⟨j.1 + 1, by omega⟩)
              ((A3 m false ((hT', hM'), (vT', vM'))).2.1 (0 : Fin (m + 1)).succ ⟨j.1 + 1, by omega⟩)) =
            (ω * x 0 - z) * ∏ j : Fin m, (ω * x 0 - y j.succ) ^ 2 := by
          have hterm : ∀ j : Fin (2 * m + 1),
              W (x 0) (A7 y z ⟨j.1 + 1, by omega⟩)
                ((A3 m false ((hT', hM'), (vT', vM'))).1.1 0 (⟨j.1 + 1, by omega⟩ : Fin (2 * (m + 1) + 1)).castSucc)
                ((A3 m false ((hT', hM'), (vT', vM'))).1.1 0 (⟨j.1 + 1, by omega⟩ : Fin (2 * (m + 1) + 1)).succ)
                ((A3 m false ((hT', hM'), (vT', vM'))).2.1 (0 : Fin (m + 1)).castSucc ⟨j.1 + 1, by omega⟩)
                ((A3 m false ((hT', hM'), (vT', vM'))).2.1 (0 : Fin (m + 1)).succ ⟨j.1 + 1, by omega⟩) =
              ω * x 0 - A7 (y ∘ Fin.succ) z j := by
            intro j
            rw [Fin.castSucc_zero, C8, Ad, Ad, B6, Ag, hB'.2.2.1 j]
            have hj1 : ¬ (j.1 = 2 * m + 2) := by omega
            have hj2 : ¬ (j.1 = 2 * m + 1) := by omega
            simp [hj1, hj2, W]
          simp_rw [hterm]
          rw [Eq (y ∘ Fin.succ) z (fun t => ω * x 0 - t), <- Finset.prod_pow]
          rfl
        rw [h0, hL, hM]; ring
      have hrows : (∏ i : Fin m, ∏ j : Fin (2 * (m + 1) + 1),
          W (x i.succ) (A7 y z j)
            ((A3 m false ((hT', hM'), (vT', vM'))).1.1 i.succ j.castSucc)
            ((A3 m false ((hT', hM'), (vT', vM'))).1.1 i.succ j.succ)
            ((A3 m false ((hT', hM'), (vT', vM'))).2.1 i.succ.castSucc j)
            ((A3 m false ((hT', hM'), (vT', vM'))).2.1 i.succ.succ j)) =
          (∏ i : Fin m, (ω * x i.succ - y 0) ^ 2) * (∏ i : Fin m, ∏ j : Fin (2 * m + 1),
            W ((x ∘ Fin.succ) i) (A7 (y ∘ Fin.succ) z j)
              (hT' i j.castSucc) (hT' i j.succ) (vT' i.castSucc j) (vT' i.succ j)) := by
        rw [<- Finset.prod_mul_distrib]
        refine Finset.prod_congr rfl fun i _ => ?_
        rw [Cc]
        have hics : i.succ.castSucc = i.castSucc.succ := rfl
        have h0c : (0 : Fin (2 * (m + 1) + 1)).castSucc = 0 := Fin.castSucc_zero
        have h0s : (0 : Fin (2 * (m + 1) + 1)).succ =
            ⟨(0 : Fin (2 * m + 2)).1 + 1, by omega⟩ := by ext; simp
        have hlc : (Fin.last (2 * (m + 1)) : Fin (2 * (m + 1) + 1)).castSucc =
            ⟨(Fin.last (2 * m + 1)).1 + 1, by omega⟩ := by ext; simp; omega
        have hls : (Fin.last (2 * (m + 1)) : Fin (2 * (m + 1) + 1)).succ =
            Fin.last (2 * (m + 1) + 1) := by ext; simp
        have hL : W (x i.succ) (A7 y z 0)
            ((A3 m false ((hT', hM'), (vT', vM'))).1.1 i.succ (0 : Fin (2 * (m + 1) + 1)).castSucc)
            ((A3 m false ((hT', hM'), (vT', vM'))).1.1 i.succ (0 : Fin (2 * (m + 1) + 1)).succ)
            ((A3 m false ((hT', hM'), (vT', vM'))).2.1 i.succ.castSucc 0)
            ((A3 m false ((hT', hM'), (vT', vM'))).2.1 i.succ.succ 0) =
            ω * x i.succ - y 0 := by
          rw [Ce, h0c, h0s, hics, Bu, Ao, Am, Am, (hB'.1 i).1]
          simp [W]
        have hR : W (x i.succ) (A7 y z (Fin.last (2 * (m + 1))))
            ((A3 m false ((hT', hM'), (vT', vM'))).1.1 i.succ (Fin.last (2 * (m + 1))).castSucc)
            ((A3 m false ((hT', hM'), (vT', vM'))).1.1 i.succ (Fin.last (2 * (m + 1))).succ)
            ((A3 m false ((hT', hM'), (vT', vM'))).2.1 i.succ.castSucc (Fin.last (2 * (m + 1))))
            ((A3 m false ((hT', hM'), (vT', vM'))).2.1 i.succ.succ (Fin.last (2 * (m + 1)))) =
            ω * x i.succ - y 0 := by
          rw [Cp, hlc, hls, hics, Ao, Bt, Az, Az, (hB'.1 i).2]
          simp [W]
        have hM : (∏ j : Fin (2 * m + 1),
            W (x i.succ) (A7 y z ⟨j.1 + 1, by omega⟩)
              ((A3 m false ((hT', hM'), (vT', vM'))).1.1 i.succ (⟨j.1 + 1, by omega⟩ : Fin (2 * (m + 1) + 1)).castSucc)
              ((A3 m false ((hT', hM'), (vT', vM'))).1.1 i.succ (⟨j.1 + 1, by omega⟩ : Fin (2 * (m + 1) + 1)).succ)
              ((A3 m false ((hT', hM'), (vT', vM'))).2.1 i.succ.castSucc ⟨j.1 + 1, by omega⟩)
              ((A3 m false ((hT', hM'), (vT', vM'))).2.1 i.succ.succ ⟨j.1 + 1, by omega⟩)) =
            ∏ j : Fin (2 * m + 1),
              W ((x ∘ Fin.succ) i) (A7 (y ∘ Fin.succ) z j)
                (hT' i j.castSucc) (hT' i j.succ) (vT' i.castSucc j) (vT' i.succ j) := by
          refine Finset.prod_congr rfl fun j _ => ?_
          have h1 : (⟨j.1 + 1, by omega⟩ : Fin (2 * (m + 1) + 1)).castSucc =
              ⟨j.castSucc.1 + 1, by omega⟩ := rfl
          have h2 : (⟨j.1 + 1, by omega⟩ : Fin (2 * (m + 1) + 1)).succ =
              ⟨j.succ.1 + 1, by omega⟩ := rfl
          rw [C8, h1, h2, hics, Ao, Ao, Ag, Ag]
          rfl
        rw [hL, hR, hM]; ring
      have hmid0 : W z (y 0)
          ((A3 m false ((hT', hM'), (vT', vM'))).1.2 (0 : Fin (m + 1)).castSucc)
          ((A3 m false ((hT', hM'), (vT', vM'))).1.2 (0 : Fin (m + 1)).succ)
          ((A3 m false ((hT', hM'), (vT', vM'))).2.1 (Fin.last (m + 1)) ⟨(0 : Fin (m + 1)).1, by omega⟩)
          ((A3 m false ((hT', hM'), (vT', vM'))).2.2 0) = ω * z - y 0 := by
        have hl : Fin.last (m + 1) = (Fin.last m).succ := rfl
        have h0 : (⟨(0 : Fin (m + 1)).1, by omega⟩ : Fin (2 * (m + 1) + 1)) = 0 := rfl
        rw [Fin.castSucc_zero, hl, h0, Bv, B0, Am, Br, hB'.2.1]
        simp [W]
      have hmidR : (∏ j : Fin m, W z (y j.succ)
          ((A3 m false ((hT', hM'), (vT', vM'))).1.2 j.succ.castSucc)
          ((A3 m false ((hT', hM'), (vT', vM'))).1.2 j.succ.succ)
          ((A3 m false ((hT', hM'), (vT', vM'))).2.1 (Fin.last (m + 1)) ⟨j.succ.1, by omega⟩)
          ((A3 m false ((hT', hM'), (vT', vM'))).2.2 j.succ)) =
          ∏ j : Fin m, W z ((y ∘ Fin.succ) j) (hM' j.castSucc) (hM' j.succ)
            (vT' (Fin.last m) ⟨j.1, by omega⟩) (vM' j) := by
        refine Finset.prod_congr rfl fun j _ => ?_
        have hl : Fin.last (m + 1) = (Fin.last m).succ := rfl
        have hcs : j.succ.castSucc = j.castSucc.succ := rfl
        have hj : (⟨j.succ.1, by omega⟩ : Fin (2 * (m + 1) + 1)) =
            ⟨(⟨j.1, by omega⟩ : Fin (2 * m + 1)).1 + 1, by omega⟩ := rfl
        rw [hl, hcs, hj, B0, B0, Ag, Bs]
        rfl
      rw [hrow0, hrows, hmid0, hmidR]; ring
    . rw [C9 m false x y z hT' hM' vT' vM' hB']
      simp [Ac, hB']
def De : ∀ {C : ℕ}, QOmega -> (Fin C -> QOmega) -> (Fin C -> Bool) -> (Bool × Bool × Bool -> QOmega) -> (Bool × Bool × Bool -> QOmega)
  | 0, _, _, _, vec => vec
  | _ + 1, u, y, s, vec =>
      Dz u (y (Fin.last _)) (s (Fin.last _))
        (De u (fun j => y j.castSucc) (fun j => s j.castSucc) vec)
lemma Ex {C : ℕ} (u : QOmega) (y : Fin C -> QOmega) (s : Fin C -> Bool)
    (vec : Bool × Bool × Bool -> QOmega) (hV : Cz vec) :
    Cz (De u y s vec) := by
  induction C with
  | zero => exact hV
  | succ C ih => exact Dm _ _ _ _ (ih _ _)
lemma Ew (b0 b1 b2 : Bool) (P : QOmega)
    (Q : Bool -> Bool -> Bool -> QOmega) :
    (∑ a0 : Bool, ∑ a1 : Bool, ∑ a2 : Bool,
      (if b0 = a0 /\ b1 = a1 /\ b2 = a2 then P else 0) * Q a0 a1 a2) = P * Q b0 b1 b2 := by
  rw [Finset.sum_eq_single b0]
  . rw [Finset.sum_eq_single b1]
    . rw [Finset.sum_eq_single b2]
      . simp
      . intro a2 _ h2; simp [Ne.symm h2]
      . intro h; exact absurd (Finset.mem_univ _) h
    . intro a1 _ h1; refine Finset.sum_eq_zero fun a2 _ => by simp [Ne.symm h1]
    . intro h; exact absurd (Finset.mem_univ _) h
  . intro a0 _ h0
    refine Finset.sum_eq_zero fun a1 _ => Finset.sum_eq_zero fun a2 _ => by simp [Ne.symm h0]
  . intro h; exact absurd (Finset.mem_univ _) h
lemma Ff {C : ℕ} (u : QOmega) (y : Fin C -> QOmega) (s : Fin C -> Bool)
    (e0 e1 e2 : Bool) :
    De u y s (fun h => if h = (false, false, false) then 1 else 0) (e0, e1, e2) =
      ∑ h0 : Fin (C + 1) -> Bool, ∑ h1 : Fin (C + 1) -> Bool, ∑ h2 : Fin (C + 1) -> Bool, ∑ m1 : Fin C -> Bool, ∑ m2 : Fin C -> Bool,
        if (h0 0 = false /\ h1 0 = false /\ h2 0 = false) ∧
            (h0 (Fin.last C) = e0 /\ h1 (Fin.last C) = e1 /\ h2 (Fin.last C) = e2) then
          ∏ j : Fin C,
            W u (y j) (h0 j.castSucc) (h0 j.succ) false (m1 j) * W (ω * u) (y j) (h1 j.castSucc) (h1 j.succ) (m1 j) (m2 j) * W (ω ^ 2 * u) (y j) (h2 j.castSucc) (h2 j.succ) (m2 j) (s j)
        else 0 := by
  induction C generalizing e0 e1 e2 with
  | zero =>
    simp only [De, Fin.prod_univ_zero]
    symm
    have huniq : ∀ (h0 h1 h2 : Fin 1 -> Bool),
        (∑ _m1 : Fin 0 -> Bool, ∑ _m2 : Fin 0 -> Bool,
          if (h0 0 = false /\ h1 0 = false /\ h2 0 = false) ∧
              (h0 (Fin.last 0) = e0 /\ h1 (Fin.last 0) = e1 /\ h2 (Fin.last 0) = e2) then (1 : QOmega)
          else 0) =
        if (h0 0 = false /\ h1 0 = false /\ h2 0 = false) ∧
            (h0 0 = e0 /\ h1 0 = e1 /\ h2 0 = e2) then 1 else 0 := fun h0 h1 h2 => by
      rw [Fintype.sum_unique, Fintype.sum_unique]; rfl
    simp_rw [huniq]
    have hfin1 : (∑ h0 : Fin 1 -> Bool, ∑ h1 : Fin 1 -> Bool, ∑ h2 : Fin 1 -> Bool,
        if (h0 0 = false /\ h1 0 = false /\ h2 0 = false) /\ (h0 0 = e0 /\ h1 0 = e1 /\ h2 0 = e2) then
          (1 : QOmega) else 0) =
        ∑ b0 : Bool, ∑ b1 : Bool, ∑ b2 : Bool,
          if (b0 = false /\ b1 = false /\ b2 = false) /\ (b0 = e0 /\ b1 = e1 /\ b2 = e2) then
            (1 : QOmega) else 0 := by
      refine Fintype.sum_equiv (Equiv.funUnique (Fin 1) Bool) _ _ fun h0 => ?_
      refine Fintype.sum_equiv (Equiv.funUnique (Fin 1) Bool) _ _ fun h1 => ?_
      refine Fintype.sum_equiv (Equiv.funUnique (Fin 1) Bool) _ _ fun h2 => rfl
    rw [hfin1]
    cases e0 <;> cases e1 <;> cases e2 <;> simp only [Fintype.sum_bool] <;> simp
  | succ C ih =>
    simp only [De, Dz]
    simp_rw [ih]
    let eH : (Fin (C + 1) -> Bool) × Bool ≃ (Fin (C + 2) -> Bool) := Al (C + 1)
    let eM : (Fin C -> Bool) × Bool ≃ (Fin (C + 1) -> Bool) := Al C
    have h0_snoc : ∀ (f : Fin (C + 1) -> Bool) (b : Bool),
        eH (f, b) 0 = f 0 := fun f b => by
      dsimp [eH, Al]
      rw [show (0 : Fin (C + 2)) = (0 : Fin (C + 1)).castSucc from rfl, Fin.snoc_castSucc]
    have hL_snoc : ∀ (f : Fin (C + 1) -> Bool) (b : Bool),
        eH (f, b) (Fin.last (C + 1)) = b := fun f b => by
      dsimp [eH, Al]; exact Fin.snoc_last _ _
    symm
    let G5 (h0 h1 h2 : Fin (C + 2) -> Bool) (m1 m2 : Fin (C + 1) -> Bool) : QOmega :=
      if (h0 0 = false /\ h1 0 = false /\ h2 0 = false) ∧
          (h0 (Fin.last (C + 1)) = e0 /\ h1 (Fin.last (C + 1)) = e1 /\ h2 (Fin.last (C + 1)) = e2) then
        ∏ j : Fin (C + 1),
          W u (y j) (h0 j.castSucc) (h0 j.succ) false (m1 j) * W (ω * u) (y j) (h1 j.castSucc) (h1 j.succ) (m1 j) (m2 j) * W (ω ^ 2 * u) (y j) (h2 j.castSucc) (h2 j.succ) (m2 j) (s j)
      else 0
    have hreidx5 : (∑ h0, ∑ h1, ∑ h2, ∑ m1, ∑ m2, G5 h0 h1 h2 m1 m2) =
        ∑ h0I : Fin (C + 1) -> Bool, ∑ h0L : Bool, ∑ h1I : Fin (C + 1) -> Bool, ∑ h1L : Bool, ∑ h2I : Fin (C + 1) -> Bool, ∑ h2L : Bool, ∑ m1I : Fin C -> Bool, ∑ m1L : Bool, ∑ m2I : Fin C -> Bool, ∑ m2L : Bool,
          G5 (eH (h0I, h0L)) (eH (h1I, h1L)) (eH (h2I, h2L)) (eM (m1I, m1L)) (eM (m2I, m2L)) := by
      rw [Fintype.sum_equiv eH.symm _ (fun p0 => ∑ h1, ∑ h2, ∑ m1, ∑ m2, G5 (eH p0) h1 h2 m1 m2) (fun _ => by simp)]
      rw [Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun h0I _ => Finset.sum_congr rfl fun h0L _ => ?_
      rw [Fintype.sum_equiv eH.symm _ (fun p1 => ∑ h2, ∑ m1, ∑ m2, G5 (eH (h0I, h0L)) (eH p1) h2 m1 m2) (fun _ => by simp)]
      rw [Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun h1I _ => Finset.sum_congr rfl fun h1L _ => ?_
      rw [Fintype.sum_equiv eH.symm _ (fun p2 => ∑ m1, ∑ m2, G5 (eH (h0I, h0L)) (eH (h1I, h1L)) (eH p2) m1 m2) (fun _ => by simp)]
      rw [Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun h2I _ => Finset.sum_congr rfl fun h2L _ => ?_
      rw [Fintype.sum_equiv eM.symm _ (fun q1 => ∑ m2, G5 (eH (h0I, h0L)) (eH (h1I, h1L)) (eH (h2I, h2L)) (eM q1) m2) (fun _ => by simp)]
      rw [Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun m1I _ => Finset.sum_congr rfl fun m1L _ => ?_
      rw [Fintype.sum_equiv eM.symm _ (fun q2 =>
        G5 (eH (h0I, h0L)) (eH (h1I, h1L)) (eH (h2I, h2L)) (eM (m1I, m1L)) (eM q2)) (fun _ => by simp)]
      rw [Fintype.sum_prod_type]
    change (∑ h0, ∑ h1, ∑ h2, ∑ m1, ∑ m2, G5 h0 h1 h2 m1 m2) = _
    rw [hreidx5]
    have hG5 : ∀ h0I h0L h1I h1L h2I h2L m1I m1L m2I m2L,
        G5 (eH (h0I, h0L)) (eH (h1I, h1L)) (eH (h2I, h2L)) (eM (m1I, m1L)) (eM (m2I, m2L)) =
        if (h0I 0 = false /\ h1I 0 = false /\ h2I 0 = false) ∧
            (h0L = e0 /\ h1L = e1 /\ h2L = e2) then
          ∏ j : Fin (C + 1),
            W u (y j) (eH (h0I, h0L) j.castSucc) (eH (h0I, h0L) j.succ) false (eM (m1I, m1L) j) * W (ω * u) (y j) (eH (h1I, h1L) j.castSucc) (eH (h1I, h1L) j.succ)
              (eM (m1I, m1L) j) (eM (m2I, m2L) j) * W (ω ^ 2 * u) (y j) (eH (h2I, h2L) j.castSucc) (eH (h2I, h2L) j.succ)
              (eM (m2I, m2L) j) (s j)
        else 0 := by
      intro h0I h0L h1I h1L h2I h2L m1I m1L m2I m2L
      dsimp only [G5]
      rw [h0_snoc, h0_snoc, h0_snoc, hL_snoc, hL_snoc, hL_snoc]
    have hkill : ∀ h0I : Fin (C + 1) -> Bool,
        (∑ h0L : Bool, ∑ h1I : Fin (C + 1) -> Bool, ∑ h1L : Bool, ∑ h2I : Fin (C + 1) -> Bool, ∑ h2L : Bool, ∑ m1I : Fin C -> Bool, ∑ m1L : Bool, ∑ m2I : Fin C -> Bool, ∑ m2L : Bool,
           G5 (eH (h0I, h0L)) (eH (h1I, h1L)) (eH (h2I, h2L)) (eM (m1I, m1L)) (eM (m2I, m2L))) =
        ∑ h1I : Fin (C + 1) -> Bool, ∑ h2I : Fin (C + 1) -> Bool, ∑ m1I : Fin C -> Bool, ∑ m1L : Bool, ∑ m2I : Fin C -> Bool, ∑ m2L : Bool, ∑ a0 : Bool, ∑ a1 : Bool, ∑ a2 : Bool,
            (if (h0I 0 = false /\ h1I 0 = false /\ h2I 0 = false) ∧
                (h0I (Fin.last C) = a0 /\ h1I (Fin.last C) = a1 /\ h2I (Fin.last C) = a2) then
              ∏ j : Fin C,
                W u (y j.castSucc) (h0I j.castSucc) (h0I j.succ) false (m1I j) * W (ω * u) (y j.castSucc) (h1I j.castSucc) (h1I j.succ) (m1I j) (m2I j) * W (ω ^ 2 * u) (y j.castSucc) (h2I j.castSucc) (h2I j.succ) (m2I j) (s j.castSucc)
            else 0) * (W u (y (Fin.last C)) a0 e0 false m1L * W (ω * u) (y (Fin.last C)) a1 e1 m1L m2L * W (ω ^ 2 * u) (y (Fin.last C)) a2 e2 m2L (s (Fin.last C))) := by
      intro h0I
      rw [Finset.sum_eq_single e0]
      . refine Finset.sum_congr rfl fun h1I _ => ?_
        rw [Finset.sum_eq_single e1]
        . refine Finset.sum_congr rfl fun h2I _ => ?_
          rw [Finset.sum_eq_single e2]
          . refine Finset.sum_congr rfl fun m1I _ => Finset.sum_congr rfl fun m1L _ =>
              Finset.sum_congr rfl fun m2I _ => Finset.sum_congr rfl fun m2L _ => ?_
            rw [hG5]
            have hprod : (∏ j : Fin (C + 1),
                W u (y j) (eH (h0I, e0) j.castSucc) (eH (h0I, e0) j.succ) false (eM (m1I, m1L) j) * W (ω * u) (y j) (eH (h1I, e1) j.castSucc) (eH (h1I, e1) j.succ)
                  (eM (m1I, m1L) j) (eM (m2I, m2L) j) * W (ω ^ 2 * u) (y j) (eH (h2I, e2) j.castSucc) (eH (h2I, e2) j.succ)
                  (eM (m2I, m2L) j) (s j)) =
                (∏ j : Fin C,
                  W u (y j.castSucc) (h0I j.castSucc) (h0I j.succ) false (m1I j) * W (ω * u) (y j.castSucc) (h1I j.castSucc) (h1I j.succ) (m1I j) (m2I j) * W (ω ^ 2 * u) (y j.castSucc) (h2I j.castSucc) (h2I j.succ) (m2I j) (s j.castSucc)) * (W u (y (Fin.last C)) (h0I (Fin.last C)) e0 false m1L * W (ω * u) (y (Fin.last C)) (h1I (Fin.last C)) e1 m1L m2L * W (ω ^ 2 * u) (y (Fin.last C)) (h2I (Fin.last C)) e2 m2L (s (Fin.last C))) := by
              rw [Fin.prod_univ_castSucc]
              refine congrArg₂ (· * ·) ?_ ?_
              . refine Finset.prod_congr rfl fun j _ => ?_
                have hsc : j.castSucc.succ = j.succ.castSucc := rfl
                simp only [eH, eM, Al, Equiv.coe_fn_mk, hsc, Fin.snoc_castSucc]
              . have hscL : (Fin.last C).succ = Fin.last (C + 1) := rfl
                simp only [eH, eM, Al, Equiv.coe_fn_mk, hscL, Fin.snoc_castSucc, Fin.snoc_last]
            by_cases hc : h0I 0 = false /\ h1I 0 = false /\ h2I 0 = false
            . simp only [hc, true_and, and_self, ↓reduceIte, hprod]
              exact (Ew (h0I (Fin.last C)) (h1I (Fin.last C)) (h2I (Fin.last C)) _
                (fun a0 a1 a2 =>
                  W u (y (Fin.last C)) a0 e0 false m1L * W (ω * u) (y (Fin.last C)) a1 e1 m1L m2L * W (ω ^ 2 * u) (y (Fin.last C)) a2 e2 m2L (s (Fin.last C)))).symm
            . simp only [hc, false_and, ↓reduceIte, zero_mul, Finset.sum_const_zero]
          . intro b _ hb
            refine Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ =>
              Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ => by rw [hG5]; simp [hb]
          . intro h; exact absurd (Finset.mem_univ _) h
        . intro b _ hb
          refine Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ =>
            Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ =>
            Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ => by rw [hG5]; simp [hb]
        . intro h; exact absurd (Finset.mem_univ _) h
      . intro b _ hb
        refine Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ =>
          Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ =>
          Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ =>
          Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ => by rw [hG5]; simp [hb]
      . intro h; exact absurd (Finset.mem_univ _) h
    trans (∑ h0I : Fin (C + 1) -> Bool, ∑ h1I : Fin (C + 1) -> Bool, ∑ h2I : Fin (C + 1) -> Bool, ∑ m1I : Fin C -> Bool, ∑ m1L : Bool, ∑ m2I : Fin C -> Bool, ∑ m2L : Bool, ∑ a0 : Bool, ∑ a1 : Bool, ∑ a2 : Bool,
          (if (h0I 0 = false /\ h1I 0 = false /\ h2I 0 = false) ∧
              (h0I (Fin.last C) = a0 /\ h1I (Fin.last C) = a1 /\ h2I (Fin.last C) = a2) then
            ∏ j : Fin C,
              W u (y j.castSucc) (h0I j.castSucc) (h0I j.succ) false (m1I j) * W (ω * u) (y j.castSucc) (h1I j.castSucc) (h1I j.succ) (m1I j) (m2I j) * W (ω ^ 2 * u) (y j.castSucc) (h2I j.castSucc) (h2I j.succ) (m2I j) (s j.castSucc)
          else 0) * (W u (y (Fin.last C)) a0 e0 false m1L * W (ω * u) (y (Fin.last C)) a1 e1 m1L m2L * W (ω ^ 2 * u) (y (Fin.last C)) a2 e2 m2L (s (Fin.last C))))
    . exact Finset.sum_congr rfl fun h0I _ => hkill h0I
    let Inner := (((Fin (C + 1) -> Bool) × (Fin (C + 1) -> Bool)) × (Fin (C + 1) -> Bool)) ×
                 ((Fin C -> Bool) × (Fin C -> Bool))
    let Outer := ((Bool × Bool) × Bool) × (Bool × Bool)
    let F (p : Inner) (q : Outer) : QOmega :=
      (if (p.1.1.1 0 = false /\ p.1.1.2 0 = false /\ p.1.2 0 = false) ∧
          (p.1.1.1 (Fin.last C) = q.1.1.1 /\ p.1.1.2 (Fin.last C) = q.1.1.2 ∧
            p.1.2 (Fin.last C) = q.1.2) then
        ∏ j : Fin C,
          W u (y j.castSucc) (p.1.1.1 j.castSucc) (p.1.1.1 j.succ) false (p.2.1 j) * W (ω * u) (y j.castSucc) (p.1.1.2 j.castSucc) (p.1.1.2 j.succ) (p.2.1 j) (p.2.2 j) * W (ω ^ 2 * u) (y j.castSucc) (p.1.2 j.castSucc) (p.1.2 j.succ) (p.2.2 j) (s j.castSucc)
      else 0) * (W u (y (Fin.last C)) q.1.1.1 e0 false q.2.1 * W (ω * u) (y (Fin.last C)) q.1.1.2 e1 q.2.1 q.2.2 * W (ω ^ 2 * u) (y (Fin.last C)) q.1.2 e2 q.2.2 (s (Fin.last C)))
    have hL : (∑ h0I : Fin (C + 1) -> Bool, ∑ h1I : Fin (C + 1) -> Bool, ∑ h2I : Fin (C + 1) -> Bool, ∑ m1I : Fin C -> Bool, ∑ m1L : Bool, ∑ m2I : Fin C -> Bool, ∑ m2L : Bool, ∑ a0 : Bool, ∑ a1 : Bool, ∑ a2 : Bool,
          F (((h0I, h1I), h2I), (m1I, m2I)) (((a0, a1), a2), (m1L, m2L))) =
        ∑ p : Inner, ∑ q : Outer, F p q := by
      symm
      have hswap : ∀ p : Inner,
          (∑ q : Outer, F p q) =
            ∑ m1L : Bool, ∑ m2L : Bool, ∑ a0 : Bool, ∑ a1 : Bool, ∑ a2 : Bool,
              F p (((a0, a1), a2), (m1L, m2L)) := fun p => by
        dsimp only [Outer]
        rw [Fintype.sum_prod_type, Finset.sum_comm]
        simp_rw [Fintype.sum_prod_type]
      simp_rw [hswap]
      dsimp only [Inner]
      simp_rw [Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun h0I _ => Finset.sum_congr rfl fun h1I _ =>
        Finset.sum_congr rfl fun h2I _ => Finset.sum_congr rfl fun m1I _ => ?_
      rw [Finset.sum_comm]
    have hR : (∑ a0 : Bool, ∑ a1 : Bool, ∑ a2 : Bool, ∑ m1L : Bool, ∑ m2L : Bool,
        (∑ h0I : Fin (C + 1) -> Bool, ∑ h1I : Fin (C + 1) -> Bool, ∑ h2I : Fin (C + 1) -> Bool, ∑ m1I : Fin C -> Bool, ∑ m2I : Fin C -> Bool,
           if (h0I 0 = false /\ h1I 0 = false /\ h2I 0 = false) ∧
               (h0I (Fin.last C) = a0 /\ h1I (Fin.last C) = a1 /\ h2I (Fin.last C) = a2) then
             ∏ j : Fin C,
               W u (y j.castSucc) (h0I j.castSucc) (h0I j.succ) false (m1I j) * W (ω * u) (y j.castSucc) (h1I j.castSucc) (h1I j.succ) (m1I j) (m2I j) * W (ω ^ 2 * u) (y j.castSucc) (h2I j.castSucc) (h2I j.succ) (m2I j) (s j.castSucc)
           else 0) * W u (y (Fin.last C)) a0 e0 false m1L * W (ω * u) (y (Fin.last C)) a1 e1 m1L m2L * W (ω ^ 2 * u) (y (Fin.last C)) a2 e2 m2L (s (Fin.last C))) =
        ∑ q : Outer, ∑ p : Inner, F p q := by
      symm
      have hOuter : (∑ q : Outer, ∑ p : Inner, F p q) =
          ∑ a0 : Bool, ∑ a1 : Bool, ∑ a2 : Bool, ∑ m1L : Bool, ∑ m2L : Bool, ∑ p : Inner, F p (((a0, a1), a2), (m1L, m2L)) := by
        dsimp only [Outer]; simp_rw [Fintype.sum_prod_type]
      rw [hOuter]
      refine Finset.sum_congr rfl fun a0 _ => Finset.sum_congr rfl fun a1 _ =>
        Finset.sum_congr rfl fun a2 _ => Finset.sum_congr rfl fun m1L _ =>
        Finset.sum_congr rfl fun m2L _ => ?_
      have hInner : (∑ p : Inner, F p (((a0, a1), a2), (m1L, m2L))) =
          ∑ h0I : Fin (C + 1) -> Bool, ∑ h1I : Fin (C + 1) -> Bool, ∑ h2I : Fin (C + 1) -> Bool, ∑ m1I : Fin C -> Bool, ∑ m2I : Fin C -> Bool,
            F (((h0I, h1I), h2I), (m1I, m2I)) (((a0, a1), a2), (m1L, m2L)) := by
        dsimp only [Inner]; simp_rw [Fintype.sum_prod_type]
      rw [hInner]
      dsimp only [F]
      simp_rw [<- Finset.sum_mul]
      ring
    change (∑ h0I, ∑ h1I, ∑ h2I, ∑ m1I, ∑ m1L, ∑ m2I, ∑ m2L, ∑ a0, ∑ a1, ∑ a2,
      F (((h0I, h1I), h2I), (m1I, m2I)) (((a0, a1), a2), (m1L, m2L))) = _
    rw [hL, hR, Finset.sum_comm]
lemma Fk (m : ℕ) (x y : Fin (m + 3) -> QOmega) (z u : QOmega)
    (hx0 : x 0 = u) (hx1 : x 1 = ω * u) (hx2 : x 2 = ω ^ 2 * u) :
    At (m + 3) x y z = 0 := by
  let C := 2 * (m + 3) + 1
  let eH : (Fin (m + 3) -> Fin (C + 1) -> Bool) ≃
      ((Fin (C + 1) -> Bool) × (Fin (C + 1) -> Bool) × (Fin (C + 1) -> Bool)) ×
        (Fin m -> Fin (C + 1) -> Bool) :=
    { toFun := fun h => ((h 0, h 1, h 2), fun i => h i.succ.succ.succ)
      invFun := fun p => Fin.cons p.1.1 (Fin.cons p.1.2.1 (Fin.cons p.1.2.2 p.2))
      left_inv := fun h => by
        funext i
        have h2eq : (2 : Fin (m + 3)) = (0 : Fin (m + 1)).succ.succ := by
          ext; simp [Nat.mod_eq_of_lt (show 2 < m + 3 by omega)]
        refine Fin.cases (by simp) (fun i1 => Fin.cases (by simp) (fun i2 =>
          Fin.cases (by dsimp only; rw [Fin.cons_succ, Fin.cons_succ, Fin.cons_zero, <- h2eq])
            (fun i3 => by simp) i2) i1) i
      right_inv := fun p => by
        rcases p with ⟨⟨h0, h1, h2⟩, hR⟩
        dsimp only
        have h1eq : (1 : Fin (m + 3)) = (0 : Fin (m + 2)).succ := by
          ext; simp [Nat.mod_eq_of_lt (show 1 < m + 3 by omega)]
        have h2eq : (2 : Fin (m + 3)) = (0 : Fin (m + 1)).succ.succ := by
          ext; simp [Nat.mod_eq_of_lt (show 2 < m + 3 by omega)]
        apply Prod.ext
        . dsimp only
          apply Prod.ext
          . dsimp only; exact Fin.cons_zero _ _
          . dsimp only
            apply Prod.ext
            . dsimp only; rw [h1eq, Fin.cons_succ, Fin.cons_zero]
            . dsimp only; rw [h2eq, Fin.cons_succ, Fin.cons_succ, Fin.cons_zero]
        . funext i; simp }
  let eV : (Fin (m + 4) -> Fin C -> Bool) ≃
      ((Fin C -> Bool) × (Fin C -> Bool) × (Fin C -> Bool)) × (Fin (m + 1) -> Fin C -> Bool) :=
    { toFun := fun v => ((v 0, v 1, v 2), fun i => v i.succ.succ.succ)
      invFun := fun p => Fin.cons p.1.1 (Fin.cons p.1.2.1 (Fin.cons p.1.2.2 p.2))
      left_inv := fun v => by
        funext i
        have h2eq : (2 : Fin (m + 4)) = (0 : Fin (m + 2)).succ.succ := by
          ext; simp [Nat.mod_eq_of_lt (show 2 < m + 4 by omega)]
        refine Fin.cases (by simp) (fun i1 => Fin.cases (by simp) (fun i2 =>
          Fin.cases (by dsimp only; rw [Fin.cons_succ, Fin.cons_succ, Fin.cons_zero, <- h2eq])
            (fun i3 => by simp) i2) i1) i
      right_inv := fun p => by
        rcases p with ⟨⟨v0, v1, v2⟩, vR⟩
        dsimp only
        have h1eq : (1 : Fin (m + 4)) = (0 : Fin (m + 3)).succ := by
          ext; simp [Nat.mod_eq_of_lt (show 1 < m + 4 by omega)]
        have h2eq : (2 : Fin (m + 4)) = (0 : Fin (m + 2)).succ.succ := by
          ext; simp [Nat.mod_eq_of_lt (show 2 < m + 4 by omega)]
        apply Prod.ext
        . dsimp only
          apply Prod.ext
          . dsimp only; exact Fin.cons_zero _ _
          . dsimp only
            apply Prod.ext
            . dsimp only; rw [h1eq, Fin.cons_succ, Fin.cons_zero]
            . dsimp only; rw [h2eq, Fin.cons_succ, Fin.cons_succ, Fin.cons_zero]
        . funext i; simp }
  unfold At
  rw [Fintype.sum_equiv eH _ (fun pH => ∑ hM, ∑ vT, ∑ vM, Ac x y z (eH.symm pH) hM vT vM)
    (fun _ => by simp)]
  rw [Fintype.sum_prod_type, Finset.sum_comm]
  refine Finset.sum_eq_zero fun hR _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_eq_zero fun hM _ => ?_
  trans (∑ pV, ∑ pH3, ∑ vM, Ac x y z (eH.symm (pH3, hR)) hM (eV.symm pV) vM)
  . rw [Finset.sum_comm]; refine Fintype.sum_equiv eV _ _ (fun _ => by simp)
  rw [Fintype.sum_prod_type, Finset.sum_comm]
  refine Finset.sum_eq_zero fun vR _ => ?_
  conv_lhs => arg 2; ext pV3; rw [Finset.sum_comm]
  rw [Finset.sum_comm]
  refine Finset.sum_eq_zero fun vM _ => ?_
  simp_rw [Fintype.sum_prod_type]
  rw [Finset.sum_eq_single (fun _ : Fin C => false)]
  . let RestBdry : Prop :=
      (∀ i : Fin m, hR i 0 = false /\ hR i (Fin.last C) = true) ∧
      (hM 0 = false) ∧
      (hM (Fin.last (m + 3)) = vR (Fin.last m) ⟨m + 3, by omega⟩) ∧
      (∀ j : Fin (m + 3), vR (Fin.last m) ⟨2 * (m + 3) - j.1, by omega⟩ = !(vM j))
    by_cases hRB : RestBdry
    . let restW : QOmega :=
        (∏ i : Fin m, ∏ j : Fin C,
          W (x i.succ.succ.succ) (A7 y z j) (hR i j.castSucc) (hR i j.succ)
            (vR i.castSucc j) (vR i.succ j)) * (∏ j : Fin (m + 3),
          W z (y j) (hM j.castSucc) (hM j.succ) (vR (Fin.last m) ⟨j.1, by omega⟩) (vM j))
      have hterm : ∀ (h0 h1 h2 : Fin (C + 1) -> Bool) (v1 v2 : Fin C -> Bool),
          Ac x y z (eH.symm ((h0, h1, h2), hR)) hM
            (eV.symm (((fun _ => false), v1, v2), vR)) vM =
          restW * (if (h0 0 = false /\ h1 0 = false /\ h2 0 = false) ∧
                (h0 (Fin.last C) = true /\ h1 (Fin.last C) = true /\ h2 (Fin.last C) = true) then
              ∏ j : Fin C,
                W u (A7 y z j) (h0 j.castSucc) (h0 j.succ) false (v1 j) * W (ω * u) (A7 y z j) (h1 j.castSucc) (h1 j.succ) (v1 j) (v2 j) * W (ω ^ 2 * u) (A7 y z j) (h2 j.castSucc) (h2 j.succ) (v2 j) (vR 0 j)
            else 0) := by
        intro h0 h1 h2 v1 v2
        unfold Ac
        have hbdry_iff : Aq (eH.symm ((h0, h1, h2), hR)) hM
            (eV.symm (((fun _ => false), v1, v2), vR)) vM ↔ (h0 0 = false /\ h1 0 = false /\ h2 0 = false) ∧
            (h0 (Fin.last C) = true /\ h1 (Fin.last C) = true /\ h2 (Fin.last C) = true) := by
          constructor
          . rintro ⟨hbH, _, _, _, _⟩
            exact ⟨⟨(hbH 0).1, (hbH 1).1, (hbH 2).1⟩, ⟨(hbH 0).2, (hbH 1).2, (hbH 2).2⟩⟩
          . rintro ⟨⟨h00, h10, h20⟩, ⟨h0L, h1L, h2L⟩⟩
            refine ⟨?_, hRB.2.1, fun _ => rfl, hRB.2.2.1, hRB.2.2.2⟩
            intro i
            refine Fin.cases ⟨h00, h0L⟩ (fun i1 => Fin.cases ⟨h10, h1L⟩ (fun i2 =>
              Fin.cases ⟨h20, h2L⟩ (fun i3 => hRB.1 i3) i2) i1) i
        by_cases hcond : (h0 0 = false /\ h1 0 = false /\ h2 0 = false) ∧
            (h0 (Fin.last C) = true /\ h1 (Fin.last C) = true /\ h2 (Fin.last C) = true)
        . rw [if_pos (hbdry_iff.mpr hcond), if_pos hcond]
          rw [Fin.prod_univ_succ]
          conv_lhs => arg 1; arg 2; rw [Fin.prod_univ_succ]
          conv_lhs => arg 1; arg 2; arg 2; rw [Fin.prod_univ_succ]
          have htop : (∏ j : Fin C, W (x 0) (A7 y z j) (h0 j.castSucc) (h0 j.succ) false (v1 j)) * ((∏ j : Fin C, W (x 1) (A7 y z j) (h1 j.castSucc) (h1 j.succ) (v1 j) (v2 j)) * (∏ j : Fin C, W (x 2) (A7 y z j) (h2 j.castSucc) (h2 j.succ) (v2 j) (vR 0 j))) =
              ∏ j : Fin C,
                W u (A7 y z j) (h0 j.castSucc) (h0 j.succ) false (v1 j) * W (ω * u) (A7 y z j) (h1 j.castSucc) (h1 j.succ) (v1 j) (v2 j) * W (ω ^ 2 * u) (A7 y z j) (h2 j.castSucc) (h2 j.succ) (v2 j) (vR 0 j) := by
            simp_rw [Finset.prod_mul_distrib, hx0, hx1, hx2]; ring
          have h1eq : (1 : Fin (m + 3)) = (0 : Fin (m + 2)).succ := by
            ext; simp [Nat.mod_eq_of_lt (show 1 < m + 3 by omega)]
          have h2eq : (2 : Fin (m + 3)) = (0 : Fin (m + 1)).succ.succ := by
            ext; simp [Nat.mod_eq_of_lt (show 2 < m + 3 by omega)]
          change ((∏ j : Fin C, W (x 0) (A7 y z j) (h0 j.castSucc) (h0 j.succ) false (v1 j)) * ((∏ j : Fin C, W (x (0 : Fin (m + 2)).succ) (A7 y z j) (h1 j.castSucc) (h1 j.succ) (v1 j) (v2 j)) * ((∏ j : Fin C, W (x (0 : Fin (m + 1)).succ.succ) (A7 y z j) (h2 j.castSucc) (h2 j.succ) (v2 j) (vR 0 j)) * (∏ i : Fin m, ∏ j : Fin C, W (x i.succ.succ.succ) (A7 y z j) (hR i j.castSucc) (hR i j.succ)
                  (vR i.castSucc j) (vR i.succ j))))) * (∏ j : Fin (m + 3), W z (y j) (hM j.castSucc) (hM j.succ) (vR (Fin.last m) ⟨j.1, by omega⟩) (vM j)) = _
          rw [<- h1eq, <- h2eq]
          dsimp only [restW]
          calc ((∏ j : Fin C, W (x 0) (A7 y z j) (h0 j.castSucc) (h0 j.succ) false (v1 j)) *
                ((∏ j : Fin C, W (x 1) (A7 y z j) (h1 j.castSucc) (h1 j.succ) (v1 j) (v2 j)) * ((∏ j : Fin C, W (x 2) (A7 y z j) (h2 j.castSucc) (h2 j.succ) (v2 j) (vR 0 j)) * (∏ i : Fin m, ∏ j : Fin C, W (x i.succ.succ.succ) (A7 y z j) (hR i j.castSucc) (hR i j.succ)
                    (vR i.castSucc j) (vR i.succ j))))) * (∏ j : Fin (m + 3), W z (y j) (hM j.castSucc) (hM j.succ) (vR (Fin.last m) ⟨j.1, by omega⟩) (vM j))
              = ((∏ i : Fin m, ∏ j : Fin C, W (x i.succ.succ.succ) (A7 y z j) (hR i j.castSucc) (hR i j.succ)
                    (vR i.castSucc j) (vR i.succ j)) * (∏ j : Fin (m + 3), W z (y j) (hM j.castSucc) (hM j.succ) (vR (Fin.last m) ⟨j.1, by omega⟩) (vM j))) * ((∏ j : Fin C, W (x 0) (A7 y z j) (h0 j.castSucc) (h0 j.succ) false (v1 j)) * ((∏ j : Fin C, W (x 1) (A7 y z j) (h1 j.castSucc) (h1 j.succ) (v1 j) (v2 j)) * (∏ j : Fin C, W (x 2) (A7 y z j) (h2 j.castSucc) (h2 j.succ) (v2 j) (vR 0 j)))) := by ring
            _ = _ := by rw [htop]
        . rw [if_neg (fun h => hcond (hbdry_iff.mp h)), if_neg hcond, mul_zero]
      have hreord : (∑ v1 : Fin C -> Bool, ∑ v2 : Fin C -> Bool, ∑ h0 : Fin (C + 1) -> Bool, ∑ h1 : Fin (C + 1) -> Bool, ∑ h2 : Fin (C + 1) -> Bool,
            Ac x y z (eH.symm ((h0, h1, h2), hR)) hM
              (eV.symm (((fun _ => false), v1, v2), vR)) vM) =
          restW * De u (A7 y z) (vR 0)
            (fun h => if h = (false, false, false) then 1 else 0) (true, true, true) := by
        simp_rw [hterm, <- Finset.mul_sum]
        congr 1
        rw [Ff]
        let A := ((Fin (C + 1) -> Bool) × (Fin (C + 1) -> Bool)) × (Fin (C + 1) -> Bool)
        let B := (Fin C -> Bool) × (Fin C -> Bool)
        let G (a : A) (b : B) : QOmega :=
          if (a.1.1 0 = false /\ a.1.2 0 = false /\ a.2 0 = false) ∧
              (a.1.1 (Fin.last C) = true /\ a.1.2 (Fin.last C) = true /\ a.2 (Fin.last C) = true) then
            ∏ j : Fin C,
              W u (A7 y z j) (a.1.1 j.castSucc) (a.1.1 j.succ) false (b.1 j) * W (ω * u) (A7 y z j) (a.1.2 j.castSucc) (a.1.2 j.succ) (b.1 j) (b.2 j) * W (ω ^ 2 * u) (A7 y z j) (a.2 j.castSucc) (a.2 j.succ) (b.2 j) (vR 0 j)
          else 0
        have h1 : (∑ v1, ∑ v2, ∑ h0, ∑ h1, ∑ h2, G ((h0, h1), h2) (v1, v2)) =
            ∑ b : B, ∑ a : A, G a b := by
          symm; dsimp only [A, B]; simp_rw [Fintype.sum_prod_type]
        have h2 : (∑ h0, ∑ h1, ∑ h2, ∑ v1, ∑ v2, G ((h0, h1), h2) (v1, v2)) =
            ∑ a : A, ∑ b : B, G a b := by
          symm; dsimp only [A, B]; simp_rw [Fintype.sum_prod_type]
        change (∑ v1, ∑ v2, ∑ h0, ∑ h1, ∑ h2, G ((h0, h1), h2) (v1, v2)) =
          ∑ h0, ∑ h1, ∑ h2, ∑ v1, ∑ v2, G ((h0, h1), h2) (v1, v2)
        rw [h1, h2, Finset.sum_comm]
      rw [hreord, (Ex u (A7 y z) (vR 0) _ Ei).2.2, mul_zero]
    . refine Finset.sum_eq_zero fun v1 _ => Finset.sum_eq_zero fun v2 _ =>
        Finset.sum_eq_zero fun h0 _ => Finset.sum_eq_zero fun h1 _ =>
        Finset.sum_eq_zero fun h2 _ => ?_
      unfold Ac
      rw [if_neg]
      rintro ⟨hbH, hbM, _, hbT, hbS⟩
      exact hRB ⟨fun i => hbH i.succ.succ.succ, hbM, hbT, hbS⟩
  . intro v0 _ hv0
    refine Finset.sum_eq_zero fun v1 _ => Finset.sum_eq_zero fun v2 _ =>
      Finset.sum_eq_zero fun h0 _ => Finset.sum_eq_zero fun h1 _ =>
      Finset.sum_eq_zero fun h2 _ => ?_
    unfold Ac
    rw [if_neg]
    rintro ⟨_, _, hbV0, _, _⟩
    exact hv0 (funext hbV0)
  . intro h; exact absurd (Finset.mem_univ _) h
lemma Fj (x y : Fin 2 -> QOmega) (z u : QOmega)
    (hx0 : x 0 = u) (hx1 : x 1 = ω * u) (hz : z = ω ^ 2 * u) :
    At 2 x y z = 0 := by
  unfold At
  let A2 := (Fin 2 -> Fin 6 -> Bool) × (Fin 3 -> Bool) × (Fin 3 -> Fin 5 -> Bool)
  have hrepack : (∑ hT : Fin 2 -> Fin 6 -> Bool, ∑ hM : Fin 3 -> Bool, ∑ vT : Fin 3 -> Fin 5 -> Bool, ∑ vM : Fin 2 -> Bool, Ac x y z hT hM vT vM) =
      ∑ vM : Fin 2 -> Bool, ∑ p : A2, Ac x y z p.1 p.2.1 p.2.2 vM := by
    trans (∑ p : A2, ∑ vM : Fin 2 -> Bool, Ac x y z p.1 p.2.1 p.2.2 vM)
    . symm; dsimp only [A2]; simp_rw [Fintype.sum_prod_type]
    . exact Finset.sum_comm
  rw [hrepack]
  refine Finset.sum_eq_zero fun vM _ => ?_
  let Free17 :=
    (((Bool × Bool) × (Bool × Bool)) × ((Bool × Bool) × (Bool × Bool))) ×
    ((Bool × Bool) × (((Bool × Bool) × (Bool × Bool)) × Bool) × (Bool × Bool))
  let embed : Free17 -> A2 := fun q =>
    let h01 := q.1.1.1.1; let h02 := q.1.1.1.2; let h03 := q.1.1.2.1; let h04 := q.1.1.2.2
    let h11 := q.1.2.1.1; let h12 := q.1.2.1.2; let h13 := q.1.2.2.1; let h14 := q.1.2.2.2
    let hM1 := q.2.1.1; let hM2 := q.2.1.2
    let v10 := q.2.2.1.1.1.1; let v11 := q.2.2.1.1.1.2; let v12 := q.2.2.1.1.2.1
    let v13 := q.2.2.1.1.2.2; let v14 := q.2.2.1.2
    let v20 := q.2.2.2.1; let v21 := q.2.2.2.2
    (fun i j =>
      match i.1, j.1 with
      | 0, 0 => false | 0, 1 => h01 | 0, 2 => h02 | 0, 3 => h03 | 0, 4 => h04 | 0, _ => true
      | _, 0 => false | _, 1 => h11 | _, 2 => h12 | _, 3 => h13 | _, 4 => h14 | _, _ => true,
     fun j =>
      match j.1 with
      | 0 => false | 1 => hM1 | _ => hM2,
     fun i j =>
      match i.1, j.1 with
      | 0, _ => false
      | 1, 0 => v10 | 1, 1 => v11 | 1, 2 => v12 | 1, 3 => v13 | 1, _ => v14
      | _, 0 => v20 | _, 1 => v21 | _, 2 => hM2 | _, 3 => !(vM 1) | _, _ => !(vM 0))
  let proj : A2 -> Free17 := fun p =>
    let hT := p.1; let hM := p.2.1; let vT := p.2.2
    ((((hT 0 1, hT 0 2), (hT 0 3, hT 0 4)), ((hT 1 1, hT 1 2), (hT 1 3, hT 1 4))),
     ((hM 1, hM 2), (((vT 1 0, vT 1 1), (vT 1 2, vT 1 3)), vT 1 4), (vT 2 0, vT 2 1)))
  let weight17 (q : Free17) : QOmega :=
    let h01 := q.1.1.1.1; let h02 := q.1.1.1.2; let h03 := q.1.1.2.1; let h04 := q.1.1.2.2
    let h11 := q.1.2.1.1; let h12 := q.1.2.1.2; let h13 := q.1.2.2.1; let h14 := q.1.2.2.2
    let hM1 := q.2.1.1; let hM2 := q.2.1.2
    let v10 := q.2.2.1.1.1.1; let v11 := q.2.2.1.1.1.2; let v12 := q.2.2.1.1.2.1
    let v13 := q.2.2.1.1.2.2; let v14 := q.2.2.1.2
    let v20 := q.2.2.2.1; let v21 := q.2.2.2.2
    (W u (y 0) false h01 false v10 * W (ω * u) (y 0) false h11 v10 v20 * W (ω ^ 2 * u) (y 0) false hM1 v20 (vM 0)) * (W u (y 1) h01 h02 false v11 * W (ω * u) (y 1) h11 h12 v11 v21 * W (ω ^ 2 * u) (y 1) hM1 hM2 v21 (vM 1)) * (W u (ω ^ 2 * u) h02 h03 false v12 * W (ω * u) (ω ^ 2 * u) h12 h13 v12 hM2) * (W u (y 1) h03 h04 false v13 * W (ω * u) (y 1) h13 h14 v13 (!(vM 1))) * (W u (y 0) h04 true false v14 * W (ω * u) (y 0) h14 true v14 (!(vM 0)))
  have hsum_eq : (∑ p : A2, Ac x y z p.1 p.2.1 p.2.2 vM) = 1 * ∑ q : Free17, weight17 q := by
    refine Bd (fun p : A2 => Ac x y z p.1 p.2.1 p.2.2 vM)
      weight17 1 embed proj (fun q => rfl) ?_ ?_
    . rintro ⟨hT, hM, vT⟩ hne
      have hB : Aq hT hM vT vM := by by_contra h; exact hne (by simp [Ac, h])
      apply Prod.ext
      . funext i j
        fin_cases i <;> fin_cases j <;>
          first | rfl | exact (hB.1 0).1.symm | exact (hB.1 0).2.symm |
                  exact (hB.1 1).1.symm | exact (hB.1 1).2.symm
      . apply Prod.ext
        . funext j; fin_cases j <;> first | rfl | exact hB.2.1.symm
        . funext i j
          fin_cases i <;> fin_cases j <;>
            first | rfl | exact (hB.2.2.1 _).symm | exact hB.2.2.2.1 |
                    exact (hB.2.2.2.2 0).symm | exact (hB.2.2.2.2 1).symm
    . intro q
      rw [one_mul]
      unfold Ac
      have hB : Aq (embed q).1 (embed q).2.1 (embed q).2.2 vM := by
        refine ⟨fun i => by fin_cases i <;> exact ⟨rfl, rfl⟩, rfl,
          fun j => by fin_cases j <;> rfl, rfl, fun j => by fin_cases j <;> rfl⟩
      rw [if_pos hB]
      change (∏ i : Fin 2, ∏ j : Fin 5,
          W (x i) (A7 y z j) ((embed q).1 i j.castSucc) ((embed q).1 i j.succ)
            ((embed q).2.2 i.castSucc j) ((embed q).2.2 i.succ j)) * (∏ j : Fin 2, W z (y j) ((embed q).2.1 j.castSucc) ((embed q).2.1 j.succ)
            ((embed q).2.2 (Fin.last 2) ⟨j.1, by omega⟩) (vM j)) = _
      simp [Fin.prod_univ_two, Fin.prod_univ_five, embed, A7, hx0, hx1, hz, weight17]
      ring
  rw [hsum_eq, one_mul]
  let init : Bool × Bool × Bool -> QOmega := fun h => if h = (false, false, false) then 1 else 0
  let V1 := Dz u (y 0) (vM 0) init
  let V2 := Dz u (y 1) (vM 1) V1
  let V3 := Dq u V2
  let V4 := En u (y 1) (!(vM 1)) V3
  let V5 := En u (y 0) (!(vM 0)) V4
  have hV5_zero : V5 (true, true) = 0 :=
    (E4 _ _ _ _ (E4 _ _ _ _
      (Ey u _ (Dm _ _ _ _ (Dm _ _ _ _ Ei))))).2.1
  let P1 := Bool × Bool
  let P2 := (Bool × Bool × Bool × Bool × Bool) × P1
  let P3 := (Bool × Bool × Bool × Bool) × P2
  let P4 := (Bool × Bool × Bool) × P3
  let P5 := (Bool × Bool × Bool) × P4
  have hV1 : ∀ a0 a1 a2 : Bool,
      V1 (a0, a1, a2) = ∑ p1 : P1,
        W u (y 0) false a0 false p1.1 * W (ω * u) (y 0) false a1 p1.1 p1.2 * W (ω ^ 2 * u) (y 0) false a2 p1.2 (vM 0) := by
    intro a0 a1 a2
    rw [Fintype.sum_prod_type]
    unfold V1 Dz init
    rw [Finset.sum_eq_single false]
    . rw [Finset.sum_eq_single false]
      . rw [Finset.sum_eq_single false]
        . refine Finset.sum_congr rfl fun v10 _ => Finset.sum_congr rfl fun v20 _ => by simp
        . intro b _ hb; refine Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ => by simp [hb]
        . intro h; exact absurd (Finset.mem_univ _) h
      . intro b _ hb
        refine Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ =>
          Finset.sum_eq_zero fun _ _ => by simp [hb]
      . intro h; exact absurd (Finset.mem_univ _) h
    . intro b _ hb
      refine Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ =>
        Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ => by simp [hb]
    . intro h; exact absurd (Finset.mem_univ _) h
  let w2 (b0 b1 b2 : Bool) (p2 : P2) : QOmega :=
    (W u (y 0) false p2.1.1 false p2.2.1 * W (ω * u) (y 0) false p2.1.2.1 p2.2.1 p2.2.2 * W (ω ^ 2 * u) (y 0) false p2.1.2.2.1 p2.2.2 (vM 0)) * (W u (y 1) p2.1.1 b0 false p2.1.2.2.2.1 * W (ω * u) (y 1) p2.1.2.1 b1 p2.1.2.2.2.1 p2.1.2.2.2.2 * W (ω ^ 2 * u) (y 1) p2.1.2.2.1 b2 p2.1.2.2.2.2 (vM 1))
  have hV2 : ∀ b0 b1 b2 : Bool, V2 (b0, b1, b2) = ∑ p2 : P2, w2 b0 b1 b2 p2 := by
    intro b0 b1 b2
    dsimp only [V2, Dz]
    simp_rw [hV1, Finset.sum_mul]
    symm
    dsimp only [P2]
    rw [Fintype.sum_prod_type]
    simp_rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun a0 _ => Finset.sum_congr rfl fun a1 _ =>
      Finset.sum_congr rfl fun a2 _ => Finset.sum_congr rfl fun v11 _ =>
      Finset.sum_congr rfl fun v21 _ => Finset.sum_congr rfl fun p1 _ => ?_
    dsimp only [w2]; ring
  let w3 (c0 c1 : Bool) (p3 : P3) : QOmega :=
    w2 p3.1.1 p3.1.2.1 p3.1.2.2.1 p3.2 * (W u (ω ^ 2 * u) p3.1.1 c0 false p3.1.2.2.2 * W (ω * u) (ω ^ 2 * u) p3.1.2.1 c1 p3.1.2.2.2 p3.1.2.2.1)
  have hV3 : ∀ c0 c1 : Bool, V3 (c0, c1) = ∑ p3 : P3, w3 c0 c1 p3 := by
    intro c0 c1
    dsimp only [V3, Dq]
    simp_rw [hV2, Finset.sum_mul]
    symm
    dsimp only [P3]
    rw [Fintype.sum_prod_type]
    simp_rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun b0 _ => Finset.sum_congr rfl fun b1 _ =>
      Finset.sum_congr rfl fun b2 _ => Finset.sum_congr rfl fun v12 _ =>
      Finset.sum_congr rfl fun p2 _ => ?_
    dsimp only [w3]; ring
  let w4 (d0 d1 : Bool) (p4 : P4) : QOmega :=
    w3 p4.1.1 p4.1.2.1 p4.2 * (W u (y 1) p4.1.1 d0 false p4.1.2.2 * W (ω * u) (y 1) p4.1.2.1 d1 p4.1.2.2 (!(vM 1)))
  have hV4 : ∀ d0 d1 : Bool, V4 (d0, d1) = ∑ p4 : P4, w4 d0 d1 p4 := by
    intro d0 d1
    dsimp only [V4, En]
    simp_rw [hV3, Finset.sum_mul]
    symm
    dsimp only [P4]
    rw [Fintype.sum_prod_type]
    simp_rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun c0 _ => Finset.sum_congr rfl fun c1 _ =>
      Finset.sum_congr rfl fun v13 _ => Finset.sum_congr rfl fun p3 _ => ?_
    dsimp only [w4]; ring
  let w5 (p5 : P5) : QOmega :=
    w4 p5.1.1 p5.1.2.1 p5.2 * (W u (y 0) p5.1.1 true false p5.1.2.2 * W (ω * u) (y 0) p5.1.2.1 true p5.1.2.2 (!(vM 0)))
  have hV5 : V5 (true, true) = ∑ p5 : P5, w5 p5 := by
    dsimp only [V5, En]
    simp_rw [hV4, Finset.sum_mul]
    symm
    dsimp only [P5]
    rw [Fintype.sum_prod_type]
    simp_rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun d0 _ => Finset.sum_congr rfl fun d1 _ =>
      Finset.sum_congr rfl fun v14 _ => Finset.sum_congr rfl fun p4 _ => ?_
    dsimp only [w5]; ring
  let e17 : Free17 ≃ P5 :=
    { toFun := fun q =>
        ((q.1.1.2.2, q.1.2.2.2, q.2.2.1.2),
         (q.1.1.2.1, q.1.2.2.1, q.2.2.1.1.2.2),
         (q.1.1.1.2, q.1.2.1.2, q.2.1.2, q.2.2.1.1.2.1),
         (q.1.1.1.1, q.1.2.1.1, q.2.1.1, q.2.2.1.1.1.2, q.2.2.2.2),
         (q.2.2.1.1.1.1, q.2.2.2.1))
      invFun := fun r =>
        ((((r.2.2.2.1.1, r.2.2.1.1), (r.2.1.1, r.1.1)),
          ((r.2.2.2.1.2.1, r.2.2.1.2.1), (r.2.1.2.1, r.1.2.1))),
         ((r.2.2.2.1.2.2.1, r.2.2.1.2.2.1),
          (((r.2.2.2.2.1, r.2.2.2.1.2.2.2.1), (r.2.2.1.2.2.2, r.2.1.2.2)), r.1.2.2),
          (r.2.2.2.2.2, r.2.2.2.1.2.2.2.2)))
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  have hV5_eq : ∑ q : Free17, weight17 q = V5 (true, true) := by
    rw [hV5]
    refine Fintype.sum_equiv e17 weight17 w5 fun q => ?_
    dsimp only [weight17, w5, w4, w3, w2, e17, Equiv.coe_fn_mk]
  rw [hV5_eq, hV5_zero]
def A8 {m : ℕ} (x y : Fin m -> QOmega) (z : QOmega) (k : Fin (2 * m + 1)) : QOmega :=
  if h1 : k.1 < m then x ⟨k.1, h1⟩
  else if h2 : k.1 < 2 * m then y ⟨k.1 - m, by omega⟩
  else z
noncomputable def Ay (m : ℕ) (x y : Fin m -> QOmega) (z : QOmega) : QOmega :=
  (-ω) ^ (m * (m + 1)) * (3 : QOmega) ^ m * (∏ i : Fin m, x i) * A6 (A4 (2 * m + 1) 1) (A8 x y z) * A6 (A4 (2 * m + 1) 2) (A8 x y z)
lemma Er {m : ℕ} (x y : Fin m -> QOmega) (z : QOmega) (f : QOmega -> QOmega) :
    (∏ k : Fin (2 * m + 1), f (A8 x y z k)) =
      (∏ i : Fin m, f (x i)) * (∏ j : Fin m, f (y j)) * f z := by
  rw [Fin.prod_univ_castSucc]
  have hlast : A8 x y z (Fin.last (2 * m)) = z := by
    unfold A8; rw [dif_neg (by simp; omega), dif_neg (by simp)]
  rw [hlast]
  congr 1
  have hsplit := (Finset.prod_filter_mul_prod_filter_not (Finset.univ : Finset (Fin (2 * m)))
    (fun k : Fin (2 * m) => k.1 < m) (fun k => f (A8 x y z k.castSucc))).symm
  rw [hsplit]
  congr 1
  . refine Finset.prod_bij (fun k hk => ⟨k.1, (Finset.mem_filter.mp hk).2⟩) ?_ ?_ ?_ ?_
    . intro _ _; exact Finset.mem_univ _
    . intro a _ b _ hab; exact Fin.ext (by simpa using congrArg Fin.val hab)
    . intro i _; exact ⟨⟨i.1, by omega⟩, by simp [i.2], by ext; rfl⟩
    . intro k hk
      unfold A8; simp [(Finset.mem_filter.mp hk).2]
  . refine Finset.prod_bij (fun k hk => ⟨k.1 - m, by
        have := (Finset.mem_filter.mp hk).2; omega⟩) ?_ ?_ ?_ ?_
    . intro _ _; exact Finset.mem_univ _
    . intro a ha b hb hab
      have h1 := (Finset.mem_filter.mp ha).2; have h2 := (Finset.mem_filter.mp hb).2
      have hv := congrArg Fin.val hab; dsimp at hv; exact Fin.ext (by omega)
    . intro j _; exact ⟨⟨j.1 + m, by omega⟩, by simp, by ext; dsimp; omega⟩
    . intro k hk
      have h1 : ¬ (k.1 < m) := (Finset.mem_filter.mp hk).2
      have h2 : k.1 < 2 * m := k.2
      unfold A8; simp [h1, h2]
lemma Es {m : ℕ} (x y : Fin m -> QOmega) (z : QOmega)
    (σ : Equiv.Perm (Fin m)) :
    Ay m (x ∘ σ) y z = Ay m x y z := by
  let τ : Equiv.Perm (Fin (2 * m + 1)) :=
    { toFun := fun k => if h1 : k.1 < m then ⟨(σ ⟨k.1, h1⟩).1, by omega⟩ else k
      invFun := fun k => if h1 : k.1 < m then ⟨(σ.symm ⟨k.1, h1⟩).1, by omega⟩ else k
      left_inv := fun k => by
        by_cases h1 : k.1 < m
        . simp [h1, (σ ⟨k.1, h1⟩).2]
        . simp [h1]
      right_inv := fun k => by
        by_cases h1 : k.1 < m
        . simp [h1, (σ.symm ⟨k.1, h1⟩).2]
        . simp [h1] }
  have hτ_lt : ∀ (k : Fin (2 * m + 1)) (h1 : k.1 < m), τ k = ⟨(σ ⟨k.1, h1⟩).1, by omega⟩ :=
    fun k h1 => dif_pos h1
  have hτ_ge : ∀ (k : Fin (2 * m + 1)), ¬ (k.1 < m) -> τ k = k := fun k h1 => dif_neg h1
  have hjoin : A8 (x ∘ σ) y z = (A8 x y z) ∘ τ := by
    funext k; dsimp only [Function.comp_apply]
    by_cases h1 : k.1 < m
    . rw [hτ_lt k h1]; unfold A8; rw [dif_pos h1, dif_pos (σ ⟨k.1, h1⟩).2]; rfl
    . rw [hτ_ge k h1]; unfold A8; rw [dif_neg h1, dif_neg h1]
  have hprod : (∏ i : Fin m, (x ∘ σ) i) = ∏ i : Fin m, x i :=
    Fintype.prod_equiv σ _ _ (fun _ => rfl)
  unfold Ay
  rw [hprod, hjoin, Af, Af]
lemma Dh {m : ℕ} (x y : Fin m -> QOmega) (z : QOmega)
    (σ : Equiv.Perm (Fin m)) :
    Ay m x (y ∘ σ) z = Ay m x y z := by
  let τ : Equiv.Perm (Fin (2 * m + 1)) :=
    { toFun := fun k =>
        if h1 : k.1 < m then k
        else if h2 : k.1 < 2 * m then ⟨(σ ⟨k.1 - m, by omega⟩).1 + m, by omega⟩
        else k
      invFun := fun k =>
        if h1 : k.1 < m then k
        else if h2 : k.1 < 2 * m then ⟨(σ.symm ⟨k.1 - m, by omega⟩).1 + m, by omega⟩
        else k
      left_inv := fun k => by
        by_cases h1 : k.1 < m
        . simp [h1]
        . by_cases h2 : k.1 < 2 * m
          . have ha : ¬ ((σ ⟨k.1 - m, by omega⟩).1 + m < m) := by omega
            have hb : (σ ⟨k.1 - m, by omega⟩).1 + m < 2 * m := by
              have := (σ ⟨k.1 - m, by omega⟩).2; omega
            simp only [h1, h2, ↓reduceDIte, ha, hb]
            ext; dsimp
            have heq : (⟨(σ ⟨k.1 - m, by omega⟩).1 + m - m, by omega⟩ : Fin m) =
                σ ⟨k.1 - m, by omega⟩ := by ext; dsimp; omega
            rw [heq, Equiv.symm_apply_apply]; dsimp; omega
          . simp [h1, h2]
      right_inv := fun k => by
        by_cases h1 : k.1 < m
        . simp [h1]
        . by_cases h2 : k.1 < 2 * m
          . have ha : ¬ ((σ.symm ⟨k.1 - m, by omega⟩).1 + m < m) := by omega
            have hb : (σ.symm ⟨k.1 - m, by omega⟩).1 + m < 2 * m := by
              have := (σ.symm ⟨k.1 - m, by omega⟩).2; omega
            simp only [h1, h2, ↓reduceDIte, ha, hb]
            ext; dsimp
            have heq : (⟨(σ.symm ⟨k.1 - m, by omega⟩).1 + m - m, by omega⟩ : Fin m) =
                σ.symm ⟨k.1 - m, by omega⟩ := by ext; dsimp; omega
            rw [heq, Equiv.apply_symm_apply]; dsimp; omega
          . simp [h1, h2] }
  have hτ_1 : ∀ (k : Fin (2 * m + 1)), k.1 < m -> τ k = k := fun k h1 => dif_pos h1
  have hτ_2 : ∀ (k : Fin (2 * m + 1)) (h1 : ¬ k.1 < m) (h2 : k.1 < 2 * m),
      τ k = ⟨(σ ⟨k.1 - m, by omega⟩).1 + m, by omega⟩ := fun k h1 h2 => by
    change (if h1 : k.1 < m then k
      else if h2 : k.1 < 2 * m then ⟨(σ ⟨k.1 - m, by omega⟩).1 + m, by omega⟩ else k) = _
    rw [dif_neg h1, dif_pos h2]
  have hτ_3 : ∀ (k : Fin (2 * m + 1)), ¬ k.1 < m -> ¬ k.1 < 2 * m -> τ k = k := fun k h1 h2 => by
    change (if h1 : k.1 < m then k
      else if h2 : k.1 < 2 * m then ⟨(σ ⟨k.1 - m, by omega⟩).1 + m, by omega⟩ else k) = _
    rw [dif_neg h1, dif_neg h2]
  have hjoin : A8 x (y ∘ σ) z = (A8 x y z) ∘ τ := by
    funext k; dsimp only [Function.comp_apply]
    by_cases h1 : k.1 < m
    . rw [hτ_1 k h1]; unfold A8; rw [dif_pos h1, dif_pos h1]
    . by_cases h2 : k.1 < 2 * m
      . rw [hτ_2 k h1 h2]; unfold A8
        have ha : ¬ ((σ ⟨k.1 - m, by omega⟩).1 + m < m) := by omega
        have hb : (σ ⟨k.1 - m, by omega⟩).1 + m < 2 * m := by
          have := (σ ⟨k.1 - m, by omega⟩).2; omega
        rw [dif_neg h1, dif_pos h2, dif_neg ha, dif_pos hb]
        dsimp only [Function.comp_apply]
        congr 1; ext; dsimp; omega
      . rw [hτ_3 k h1 h2]; unfold A8; rw [dif_neg h1, dif_neg h2, dif_neg h1, dif_neg h2]
  unfold Ay
  rw [hjoin, Af, Af]
lemma Dj {m : ℕ} (x y : Fin (m + 1) -> QOmega) (z : QOmega) :
    ∃ τ : Equiv.Perm (Fin (2 * (m + 1) + 1)),
      Ax (x 0) (y 0) (A8 (x ∘ Fin.succ) (y ∘ Fin.succ) z) = (A8 x y z) ∘ τ := by
  let f : Fin (2 * (m + 1) + 1) -> Fin (2 * (m + 1) + 1) := fun k =>
    if h0 : k.1 = 0 then ⟨0, by omega⟩
    else if h1 : k.1 = 1 then ⟨m + 1, by omega⟩
    else if h2 : k.1 < m + 2 then ⟨k.1 - 1, by omega⟩
    else k
  let g : Fin (2 * (m + 1) + 1) -> Fin (2 * (m + 1) + 1) := fun k =>
    if h0 : k.1 = 0 then ⟨0, by omega⟩
    else if h1 : k.1 < m + 1 then ⟨k.1 + 1, by omega⟩
    else if h2 : k.1 = m + 1 then ⟨1, by omega⟩
    else k
  let τ : Equiv.Perm (Fin (2 * (m + 1) + 1)) :=
    { toFun := f
      invFun := g
      left_inv := fun k => by
        apply Fin.ext
        dsimp only [f, g]
        by_cases h0 : k.1 = 0
        . rw [dif_pos h0]; simp [h0]
        . by_cases h1 : k.1 = 1
          . rw [dif_neg h0, dif_pos h1]
            dsimp only
            have ha : ¬ (m + 1 = 0) := by omega
            have hb : ¬ (m + 1 < m + 1) := lt_irrefl _
            have hc : m + 1 = m + 1 := rfl
            rw [dif_neg ha, dif_neg hb, dif_pos hc]
            exact h1.symm
          . by_cases h2 : k.1 < m + 2
            . rw [dif_neg h0, dif_neg h1, dif_pos h2]
              have ha : ¬ (k.1 - 1 = 0) := by omega
              have hb : k.1 - 1 < m + 1 := by omega
              rw [dif_neg ha, dif_pos hb]; dsimp; omega
            . rw [dif_neg h0, dif_neg h1, dif_neg h2]
              have ha : ¬ (k.1 < m + 1) := by omega
              have hb : ¬ (k.1 = m + 1) := by omega
              rw [dif_neg h0, dif_neg ha, dif_neg hb]
      right_inv := fun k => by
        apply Fin.ext
        dsimp only [f, g]
        by_cases h0 : k.1 = 0
        . rw [dif_pos h0]; simp [h0]
        . by_cases h1 : k.1 < m + 1
          . rw [dif_neg h0, dif_pos h1]
            have ha : ¬ (k.1 + 1 = 0) := by omega
            have hb : ¬ (k.1 + 1 = 1) := by omega
            have hc : k.1 + 1 < m + 2 := by omega
            rw [dif_neg ha, dif_neg hb, dif_pos hc]; dsimp
          . by_cases h2 : k.1 = m + 1
            . rw [dif_neg h0, dif_neg h1, dif_pos h2]
              have ha : ¬ (1 = 0) := by omega
              rw [dif_neg ha, dif_pos rfl]; dsimp; omega
            . rw [dif_neg h0, dif_neg h1, dif_neg h2]
              have ha : ¬ (k.1 = 1) := by omega
              have hb : ¬ (k.1 < m + 2) := by omega
              rw [dif_neg h0, dif_neg ha, dif_neg hb] }
  have hτ0 : ∀ k : Fin (2 * (m + 1) + 1), k.1 = 0 -> τ k = ⟨0, by omega⟩ := fun k h0 => dif_pos h0
  have hτ1 : ∀ k : Fin (2 * (m + 1) + 1), k.1 ≠ 0 -> k.1 = 1 -> τ k = ⟨m + 1, by omega⟩ :=
    fun k h0 h1 => by change f k = _; dsimp only [f]; rw [dif_neg h0, dif_pos h1]
  have hτ2 : ∀ k : Fin (2 * (m + 1) + 1), k.1 ≠ 0 -> k.1 ≠ 1 -> k.1 < m + 2 -> τ k = ⟨k.1 - 1, by omega⟩ := fun k h0 h1 h2 => by
    change f k = _; dsimp only [f]; rw [dif_neg h0, dif_neg h1, dif_pos h2]
  have hτ3 : ∀ k : Fin (2 * (m + 1) + 1), k.1 ≠ 0 -> k.1 ≠ 1 -> ¬ k.1 < m + 2 -> τ k = k :=
    fun k h0 h1 h2 => by change f k = _; dsimp only [f]; rw [dif_neg h0, dif_neg h1, dif_neg h2]
  refine ⟨τ, ?_⟩
  funext k
  dsimp only [Function.comp_apply]
  have hk_cast : (k : Fin (2 * (m + 1) + 1)).1 = k.1 := rfl
  by_cases h0 : k.1 = 0
  . rw [hτ0 k h0]; unfold Ax A8; rw [dif_pos h0, dif_pos (by dsimp; omega)]; rfl
  . by_cases h1 : k.1 = 1
    . rw [hτ1 k h0 h1]; unfold Ax A8
      rw [dif_neg h0, dif_pos h1, dif_neg (lt_irrefl _), dif_pos (by dsimp; omega)]
      congr 1; ext; simp
    . by_cases h2 : k.1 < m + 2
      . rw [hτ2 k h0 h1 h2]; unfold Ax A8
        rw [dif_neg h0, dif_neg h1, dif_pos (by dsimp; omega), dif_pos (by dsimp; omega)]
        dsimp only [Function.comp_apply]
        congr 1; ext; dsimp; omega
      . rw [hτ3 k h0 h1 h2]; unfold Ax A8
        have ha : ¬ (k.1 - 2 < m) := by omega
        have hb : ¬ (k.1 < m + 1) := by omega
        rw [dif_neg h0, dif_neg h1, dif_neg ha, dif_neg hb]
        by_cases h3 : k.1 < 2 * (m + 1)
        . have hc : k.1 - 2 < 2 * m := by omega
          rw [dif_pos hc, dif_pos h3]
          dsimp only [Function.comp_apply]
          congr 1; ext; dsimp; omega
        . have hc : ¬ (k.1 - 2 < 2 * m) := by omega
          rw [dif_neg hc, dif_neg h3]
lemma oddRHS_freeze_ω_sq {m : ℕ} (x y : Fin (m + 1) -> QOmega) (z : QOmega)
    (hx0 : x 0 = ω ^ 2 * y 0) :
    Ay (m + 1) x y z =
      ((ω - 1) * x 0 * (ω * y 0 - x 0) * (ω * z - x 0) * (ω * y 0 - z) * (∏ j : Fin m, (ω * y j.succ - x 0) ^ 2) * (∏ i : Fin m, (ω * y 0 - x i.succ) ^ 2)) * Ay m (x ∘ Fin.succ) (y ∘ Fin.succ) z := by
  obtain ⟨τ, hτ⟩ := Dj x y z
  have hs1 : A6 (A4 (2 * (m + 1) + 1) 1) (A8 x y z) =
      (∏ k : Fin (2 * m + 1), (A8 (x ∘ Fin.succ) (y ∘ Fin.succ) z k - ω * y 0)) * A6 (A4 (2 * m + 1) 1) (A8 (x ∘ Fin.succ) (y ∘ Fin.succ) z) := by
    rw [<- Af _ _ τ, <- hτ, hx0]
    have hred := Av (N := 2 * m + 1) (r := 1) (a := 2)
      (Or.inl rfl) (Or.inr rfl) (y 0) (A8 (x ∘ Fin.succ) (y ∘ Fin.succ) z)
    simpa [Nat.mul_succ, ω_pow_four] using hred
  have hs2 : A6 (A4 (2 * (m + 1) + 1) 2) (A8 x y z) =
      (-ω * y 0) * (∏ k : Fin (2 * m + 1), (A8 (x ∘ Fin.succ) (y ∘ Fin.succ) z k - ω * y 0)) * A6 (A4 (2 * m + 1) 2) (A8 (x ∘ Fin.succ) (y ∘ Fin.succ) z) := by
    rw [<- Af _ _ τ, <- hτ, hx0]
    have hred := Av (N := 2 * m + 1) (r := 2) (a := 2)
      (Or.inr rfl) (Or.inr rfl) (y 0) (A8 (x ∘ Fin.succ) (y ∘ Fin.succ) z)
    simpa [Nat.mul_succ, ω_pow_four] using hred
  unfold Ay
  rw [hs1, hs2, Fin.prod_univ_succ]
  have hprod_sq : (∏ k : Fin (2 * m + 1), (A8 (x ∘ Fin.succ) (y ∘ Fin.succ) z k - ω * y 0)) * (∏ k : Fin (2 * m + 1), (A8 (x ∘ Fin.succ) (y ∘ Fin.succ) z k - ω * y 0)) =
      (∏ i : Fin m, (ω * y 0 - x i.succ) ^ 2) * (∏ j : Fin m, (y j.succ - ω * y 0) ^ 2) * (z - ω * y 0) ^ 2 := by
    rw [<- sq, <- Finset.prod_pow, Er (x ∘ Fin.succ) (y ∘ Fin.succ) z (fun t => (t - ω * y 0) ^ 2)]
    refine congrArg₂ (· * ·) (congrArg₂ (· * ·) ?_ rfl) rfl
    refine Finset.prod_congr rfl fun i _ => by dsimp; ring
  have hy_prod : (∏ j : Fin m, (ω * y j.succ - x 0) ^ 2) =
      ω ^ (2 * m) * ∏ j : Fin m, (y j.succ - ω * y 0) ^ 2 := by
    have hterm : ∀ j : Fin m, (ω * y j.succ - x 0) ^ 2 = ω ^ 2 * (y j.succ - ω * y 0) ^ 2 := by
      intro j; rw [hx0]; ring
    simp_rw [hterm, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin, <- pow_mul]
  have hz_fac : (ω * z - x 0) * (ω * y 0 - z) = -ω * (z - ω * y 0) ^ 2 := by
    rw [hx0]; ring
  have hscalar : (-ω) ^ ((m + 1) * (m + 2)) * (3 : QOmega) ^ (m + 1) * x 0 * (-ω * y 0) =
      ((ω - 1) * x 0 * (ω * y 0 - x 0) * (-ω) * ω ^ (2 * m)) * ((-ω) ^ (m * (m + 1)) * (3 : QOmega) ^ m) := by
    have heven : (-ω) ^ (2 * m + 2) = ω ^ (2 * m) * ω ^ 2 := by
      rw [neg_pow, show (-1 : QOmega) ^ (2 * m + 2) = 1 by
        rw [show 2 * m + 2 = 2 * (m + 1) by omega, pow_mul]; norm_num, one_mul, pow_add]
    have hpow : (-ω) ^ ((m + 1) * (m + 2)) = (-ω) ^ (m * (m + 1)) * (-ω) ^ (2 * m + 2) := by
      rw [<- pow_add]; congr 1; ring
    rw [hpow, heven, pow_succ, hx0]
    have hfront : (ω - 1) * (ω ^ 2 * y 0) * (ω * y 0 - ω ^ 2 * y 0) * (-ω) =
        -3 * (ω ^ 2 * y 0) * y 0 := by
      ring_nf; simp only [ω_sq, ω_cube, ω_pow_four, ω_pow_five, ω_pow_six]; ring
    rw [hfront]
    have h3 : ω ^ 2 * ω = 1 := by rw [<- pow_succ, ω_cube]
    calc (-ω) ^ (m * (m + 1)) * (ω ^ (2 * m) * ω ^ 2) * (3 ^ m * 3) * (ω ^ 2 * y 0) * (-ω * y 0)
        = (ω ^ 2 * ω) * ((-3 * (ω ^ 2 * y 0) * y 0 * ω ^ (2 * m)) * ((-ω) ^ (m * (m + 1)) * 3 ^ m)) := by ring
      _ = (-3 * (ω ^ 2 * y 0) * y 0 * ω ^ (2 * m)) * ((-ω) ^ (m * (m + 1)) * 3 ^ m) := by
          rw [h3, one_mul]
  have hfrontz : (ω - 1) * x 0 * (ω * y 0 - x 0) * (ω * z - x 0) * (ω * y 0 - z) =
      (ω - 1) * x 0 * (ω * y 0 - x 0) * (-ω) * (z - ω * y 0) ^ 2 := by
    rw [mul_assoc _ (ω * z - x 0) (ω * y 0 - z), hz_fac]; ring
  rw [hy_prod, hfrontz]
  calc (-ω) ^ ((m + 1) * (m + 2)) * 3 ^ (m + 1) * (x 0 * ∏ i : Fin m, x i.succ) *
        ((∏ k : Fin (2 * m + 1), (A8 (x ∘ Fin.succ) (y ∘ Fin.succ) z k - ω * y 0)) * A6 (A4 (2 * m + 1) 1) (A8 (x ∘ Fin.succ) (y ∘ Fin.succ) z)) * (-ω * y 0 * (∏ k : Fin (2 * m + 1), (A8 (x ∘ Fin.succ) (y ∘ Fin.succ) z k - ω * y 0)) * A6 (A4 (2 * m + 1) 2) (A8 (x ∘ Fin.succ) (y ∘ Fin.succ) z))
      = ((-ω) ^ ((m + 1) * (m + 2)) * 3 ^ (m + 1) * x 0 * (-ω * y 0)) * ((∏ k : Fin (2 * m + 1), (A8 (x ∘ Fin.succ) (y ∘ Fin.succ) z k - ω * y 0)) * (∏ k : Fin (2 * m + 1), (A8 (x ∘ Fin.succ) (y ∘ Fin.succ) z k - ω * y 0))) * ((∏ i : Fin m, x i.succ) * A6 (A4 (2 * m + 1) 1) (A8 (x ∘ Fin.succ) (y ∘ Fin.succ) z) * A6 (A4 (2 * m + 1) 2) (A8 (x ∘ Fin.succ) (y ∘ Fin.succ) z)) := by ring
    _ = ((ω - 1) * x 0 * (ω * y 0 - x 0) * (-ω) * ω ^ (2 * m)) *
        ((-ω) ^ (m * (m + 1)) * 3 ^ m) * ((∏ i : Fin m, (ω * y 0 - x i.succ) ^ 2) * (∏ j : Fin m, (y j.succ - ω * y 0) ^ 2) * (z - ω * y 0) ^ 2) * ((∏ i : Fin m, x i.succ) * A6 (A4 (2 * m + 1) 1) (A8 (x ∘ Fin.succ) (y ∘ Fin.succ) z) * A6 (A4 (2 * m + 1) 2) (A8 (x ∘ Fin.succ) (y ∘ Fin.succ) z)) := by
        rw [hscalar, hprod_sq]
    _ = _ := by dsimp [Function.comp_apply]; ring
lemma oddRHS_freeze_ω {m : ℕ} (x y : Fin (m + 1) -> QOmega) (z : QOmega)
    (hx0 : x 0 = ω * y 0) :
    Ay (m + 1) x y z =
      ((ω - 1) * x 0 * (ω * x 0 - y 0) * (ω * x 0 - z) * (ω * z - y 0) * (∏ j : Fin m, (ω * x 0 - y j.succ) ^ 2) * (∏ i : Fin m, (ω * x i.succ - y 0) ^ 2)) * Ay m (x ∘ Fin.succ) (y ∘ Fin.succ) z := by
  obtain ⟨τ, hτ⟩ := Dj x y z
  have hs1 : A6 (A4 (2 * (m + 1) + 1) 1) (A8 x y z) =
      (∏ k : Fin (2 * m + 1), (A8 (x ∘ Fin.succ) (y ∘ Fin.succ) z k - ω ^ 2 * y 0)) * A6 (A4 (2 * m + 1) 1) (A8 (x ∘ Fin.succ) (y ∘ Fin.succ) z) := by
    rw [<- Af _ _ τ, <- hτ, hx0]
    have hred := Av (N := 2 * m + 1) (r := 1) (a := 1)
      (Or.inl rfl) (Or.inl rfl) (y 0) (A8 (x ∘ Fin.succ) (y ∘ Fin.succ) z)
    simpa [Nat.mul_succ, pow_one] using hred
  have hs2 : A6 (A4 (2 * (m + 1) + 1) 2) (A8 x y z) =
      (-(ω ^ 2) * y 0) * (∏ k : Fin (2 * m + 1), (A8 (x ∘ Fin.succ) (y ∘ Fin.succ) z k - ω ^ 2 * y 0)) * A6 (A4 (2 * m + 1) 2) (A8 (x ∘ Fin.succ) (y ∘ Fin.succ) z) := by
    rw [<- Af _ _ τ, <- hτ, hx0]
    have hred := Av (N := 2 * m + 1) (r := 2) (a := 1)
      (Or.inr rfl) (Or.inl rfl) (y 0) (A8 (x ∘ Fin.succ) (y ∘ Fin.succ) z)
    simpa [Nat.mul_succ, pow_one] using hred
  unfold Ay
  rw [hs1, hs2, Fin.prod_univ_succ]
  have hprod_sq : (∏ k : Fin (2 * m + 1), (A8 (x ∘ Fin.succ) (y ∘ Fin.succ) z k - ω ^ 2 * y 0)) * (∏ k : Fin (2 * m + 1), (A8 (x ∘ Fin.succ) (y ∘ Fin.succ) z k - ω ^ 2 * y 0)) =
      (∏ i : Fin m, (x i.succ - ω ^ 2 * y 0) ^ 2) * (∏ j : Fin m, (ω * x 0 - y j.succ) ^ 2) * (z - ω ^ 2 * y 0) ^ 2 := by
    rw [<- sq, <- Finset.prod_pow, Er (x ∘ Fin.succ) (y ∘ Fin.succ) z (fun t => (t - ω ^ 2 * y 0) ^ 2)]
    refine congrArg₂ (· * ·) (congrArg₂ (· * ·) rfl ?_) rfl
    refine Finset.prod_congr rfl fun j _ => by dsimp; rw [hx0]; ring
  have hx_prod : (∏ i : Fin m, (ω * x i.succ - y 0) ^ 2) =
      ω ^ (2 * m) * ∏ i : Fin m, (x i.succ - ω ^ 2 * y 0) ^ 2 := by
    have hterm : ∀ i : Fin m, (ω * x i.succ - y 0) ^ 2 = ω ^ 2 * (x i.succ - ω ^ 2 * y 0) ^ 2 := by
      intro i; ring_nf; simp only [ω_sq, ω_pow_four, ω_pow_six]; ring
    simp_rw [hterm, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin, <- pow_mul]
  have hz_fac : (ω * x 0 - z) * (ω * z - y 0) = -ω * (z - ω ^ 2 * y 0) ^ 2 := by
    rw [hx0]; ring_nf; simp only [ω_sq, ω_cube, ω_pow_four, ω_pow_five]; ring
  have hscalar : (-ω) ^ ((m + 1) * (m + 2)) * (3 : QOmega) ^ (m + 1) * x 0 * (-(ω ^ 2) * y 0) =
      ((ω - 1) * x 0 * (ω * x 0 - y 0) * (-ω) * ω ^ (2 * m)) * ((-ω) ^ (m * (m + 1)) * (3 : QOmega) ^ m) := by
    have heven : (-ω) ^ (2 * m + 2) = ω ^ (2 * m) * ω ^ 2 := by
      rw [neg_pow, show (-1 : QOmega) ^ (2 * m + 2) = 1 by
        rw [show 2 * m + 2 = 2 * (m + 1) by omega, pow_mul]; norm_num, one_mul, pow_add]
    have hpow : (-ω) ^ ((m + 1) * (m + 2)) = (-ω) ^ (m * (m + 1)) * (-ω) ^ (2 * m + 2) := by
      rw [<- pow_add]; congr 1; ring
    rw [hpow, heven, pow_succ, hx0]
    have hfront : (ω - 1) * (ω * y 0) * (ω * (ω * y 0) - y 0) * (-ω) =
        -3 * ω * (ω * y 0) * y 0 := by
      ring_nf; simp only [ω_sq, ω_cube, ω_pow_four, ω_pow_five]; ring
    rw [hfront]
    have h4 : ω ^ 2 * ω ^ 2 = ω := by
      rw [<- pow_add, show (2 : ℕ) + 2 = 4 by rfl, ω_pow_four]
    calc (-ω) ^ (m * (m + 1)) * (ω ^ (2 * m) * ω ^ 2) * (3 ^ m * 3) * (ω * y 0) * (-ω ^ 2 * y 0)
        = (ω ^ 2 * ω ^ 2) * ((-3 * (ω * y 0) * y 0 * ω ^ (2 * m)) * ((-ω) ^ (m * (m + 1)) * 3 ^ m)) := by ring
      _ = ω * ((-3 * (ω * y 0) * y 0 * ω ^ (2 * m)) * ((-ω) ^ (m * (m + 1)) * 3 ^ m)) := by
          rw [h4]
      _ = _ := by ring
  have hfrontz : (ω - 1) * x 0 * (ω * x 0 - y 0) * (ω * x 0 - z) * (ω * z - y 0) =
      (ω - 1) * x 0 * (ω * x 0 - y 0) * (-ω) * (z - ω ^ 2 * y 0) ^ 2 := by
    rw [mul_assoc _ (ω * x 0 - z) (ω * z - y 0), hz_fac]; ring
  rw [hx_prod, hfrontz]
  calc (-ω) ^ ((m + 1) * (m + 2)) * 3 ^ (m + 1) * (x 0 * ∏ i : Fin m, x i.succ) *
        ((∏ k : Fin (2 * m + 1), (A8 (x ∘ Fin.succ) (y ∘ Fin.succ) z k - ω ^ 2 * y 0)) * A6 (A4 (2 * m + 1) 1) (A8 (x ∘ Fin.succ) (y ∘ Fin.succ) z)) * (-(ω ^ 2) * y 0 * (∏ k : Fin (2 * m + 1), (A8 (x ∘ Fin.succ) (y ∘ Fin.succ) z k - ω ^ 2 * y 0)) * A6 (A4 (2 * m + 1) 2) (A8 (x ∘ Fin.succ) (y ∘ Fin.succ) z))
      = ((-ω) ^ ((m + 1) * (m + 2)) * 3 ^ (m + 1) * x 0 * (-(ω ^ 2) * y 0)) * ((∏ k : Fin (2 * m + 1), (A8 (x ∘ Fin.succ) (y ∘ Fin.succ) z k - ω ^ 2 * y 0)) * (∏ k : Fin (2 * m + 1), (A8 (x ∘ Fin.succ) (y ∘ Fin.succ) z k - ω ^ 2 * y 0))) * ((∏ i : Fin m, x i.succ) * A6 (A4 (2 * m + 1) 1) (A8 (x ∘ Fin.succ) (y ∘ Fin.succ) z) * A6 (A4 (2 * m + 1) 2) (A8 (x ∘ Fin.succ) (y ∘ Fin.succ) z)) := by ring
    _ = ((ω - 1) * x 0 * (ω * x 0 - y 0) * (-ω) * ω ^ (2 * m)) *
        ((-ω) ^ (m * (m + 1)) * 3 ^ m) * ((∏ i : Fin m, (x i.succ - ω ^ 2 * y 0) ^ 2) * (∏ j : Fin m, (ω * x 0 - y j.succ) ^ 2) * (z - ω ^ 2 * y 0) ^ 2) * ((∏ i : Fin m, x i.succ) * A6 (A4 (2 * m + 1) 1) (A8 (x ∘ Fin.succ) (y ∘ Fin.succ) z) * A6 (A4 (2 * m + 1) 2) (A8 (x ∘ Fin.succ) (y ∘ Fin.succ) z)) := by
        rw [hscalar, hprod_sq]
    _ = _ := by dsimp [Function.comp_apply]; ring
lemma Ec (m : ℕ) (x y : Fin m -> QOmega) (z : QOmega) (k : Fin m) :
    ∃ p : Polynomial QOmega, p.natDegree <= 2 * m + 1 ∧
      ∀ t : QOmega, Ay m (Function.update x k t) y z = p.eval t := by
  have hjoin : ∀ t : QOmega,
      A8 (Function.update x k t) y z = Function.update (A8 x y z) ⟨k.1, by omega⟩ t := by
    intro t; funext j; unfold A8
    by_cases hjk : j.1 = k.1
    . have hj : j = ⟨k.1, by omega⟩ := Fin.ext hjk
      rw [hj, Function.update_self, dif_pos k.2]; simp
    . have hne : j ≠ ⟨k.1, by omega⟩ := fun h => hjk (congrArg Fin.val h)
      rw [Function.update_of_ne hne]
      by_cases hj1 : j.1 < m
      . rw [dif_pos hj1, dif_pos hj1]
        have hne' : (⟨j.1, hj1⟩ : Fin m) ≠ k := fun h => hjk (congrArg Fin.val h)
        rw [Function.update_of_ne hne']
      . rw [dif_neg hj1, dif_neg hj1]
  obtain ⟨q1, hq1_deg, hq1_ev⟩ :=
    Bn (A4 (2 * m + 1) 1) (3 * m)
      (Ej m 1 (Or.inl rfl)) (A8 x y z) ⟨k.1, by omega⟩
  obtain ⟨q2, hq2_deg, hq2_ev⟩ :=
    Bn (A4 (2 * m + 1) 2) (3 * m)
      (Ej m 2 (Or.inr rfl)) (A8 x y z) ⟨k.1, by omega⟩
  let c : QOmega := (-ω) ^ (m * (m + 1)) * (3 : QOmega) ^ m * ∏ i ∈ Finset.univ.erase k, x i
  refine ⟨Polynomial.C c * Polynomial.X * q1 * q2, ?_, ?_⟩
  . refine le_trans Polynomial.natDegree_mul_le ?_
    refine le_trans (Nat.add_le_add_right Polynomial.natDegree_mul_le _) ?_
    refine le_trans (Nat.add_le_add_right (Nat.add_le_add_right (C1 c) _) _) ?_
    omega
  . intro t
    unfold Ay
    rw [hjoin t, hq1_ev t, hq2_ev t, <- Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ k), Function.update_self]
    have hrest : (∏ i ∈ Finset.univ.erase k, Function.update x k t i) =
        ∏ i ∈ Finset.univ.erase k, x i :=
      Finset.prod_congr rfl fun i hi => Function.update_of_ne (Finset.ne_of_mem_erase hi) _ _
    rw [hrest]
    simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X, c]; ring
lemma Eb (m : ℕ) (x y : Fin m -> QOmega) (z : QOmega) (k : Fin m) :
    ∃ p : Polynomial QOmega, ∀ t : QOmega, Ay m x (Function.update y k t) z = p.eval t := by
  have hjoin : ∀ t : QOmega,
      A8 x (Function.update y k t) z =
        Function.update (A8 x y z) ⟨k.1 + m, by omega⟩ t := by
    intro t; funext j; unfold A8
    by_cases h1 : j.1 < m
    . have hne : j ≠ ⟨k.1 + m, by omega⟩ := fun h => by
        have := congrArg Fin.val h; dsimp at this; omega
      rw [dif_pos h1, Function.update_of_ne hne, dif_pos h1]
    . by_cases h2 : j.1 < 2 * m
      . by_cases hjk : j.1 = k.1 + m
        . have hj : j = ⟨k.1 + m, by omega⟩ := Fin.ext hjk
          rw [hj, Function.update_self, dif_neg (by dsimp; omega), dif_pos (by dsimp; omega)]
          have hk : (⟨k.1 + m - m, by omega⟩ : Fin m) = k := by ext; dsimp; omega
          rw [hk, Function.update_self]
        . have hne : j ≠ ⟨k.1 + m, by omega⟩ := fun h => hjk (congrArg Fin.val h)
          have hne' : (⟨j.1 - m, by omega⟩ : Fin m) ≠ k := fun h => by
            have := congrArg Fin.val h; dsimp at this; omega
          rw [dif_neg h1, dif_pos h2, Function.update_of_ne hne, dif_neg h1, dif_pos h2, Function.update_of_ne hne']
      . have hne : j ≠ ⟨k.1 + m, by omega⟩ := fun h => by
          have := congrArg Fin.val h; dsimp at this; omega
        rw [dif_neg h1, dif_neg h2, Function.update_of_ne hne, dif_neg h1, dif_neg h2]
  obtain ⟨q1, hq1⟩ := An (B5 (A4 (2 * m + 1) 1))
    (A8 x y z) ⟨k.1 + m, by omega⟩
  obtain ⟨q2, hq2⟩ := An (B5 (A4 (2 * m + 1) 2))
    (A8 x y z) ⟨k.1 + m, by omega⟩
  refine ⟨Polynomial.C ((-ω) ^ (m * (m + 1)) * (3 : QOmega) ^ m * ∏ i : Fin m, x i) * q1 * q2,
    fun t => ?_⟩
  unfold Ay A6
  rw [hjoin t, hq1 t, hq2 t]
  simp only [Polynomial.eval_mul, Polynomial.eval_C]
lemma Ea (m : ℕ) (x y : Fin m -> QOmega) :
    ∃ p : Polynomial QOmega, ∀ t : QOmega, Ay m x y t = p.eval t := by
  have hjoin : ∀ t : QOmega,
      A8 x y t = Function.update (A8 x y 0) (Fin.last (2 * m)) t := by
    intro t; funext j; unfold A8
    by_cases h1 : j.1 < m
    . have hne : j ≠ Fin.last (2 * m) := fun h => by
        have := congrArg Fin.val h; simp at this; omega
      rw [dif_pos h1, Function.update_of_ne hne, dif_pos h1]
    . by_cases h2 : j.1 < 2 * m
      . have hne : j ≠ Fin.last (2 * m) := fun h => by
          have := congrArg Fin.val h; simp at this; omega
        rw [dif_neg h1, dif_pos h2, Function.update_of_ne hne, dif_neg h1, dif_pos h2]
      . have hj : j = Fin.last (2 * m) := Fin.ext (by simp; omega)
        rw [hj, Function.update_self, dif_neg (by simp; omega), dif_neg (by simp)]
  obtain ⟨q1, hq1⟩ := An (B5 (A4 (2 * m + 1) 1))
    (A8 x y 0) (Fin.last (2 * m))
  obtain ⟨q2, hq2⟩ := An (B5 (A4 (2 * m + 1) 2))
    (A8 x y 0) (Fin.last (2 * m))
  refine ⟨Polynomial.C ((-ω) ^ (m * (m + 1)) * (3 : QOmega) ^ m * ∏ i : Fin m, x i) * q1 * q2,
    fun t => ?_⟩
  unfold Ay A6
  rw [hjoin t, hq1 t, hq2 t]
  simp only [Polynomial.eval_mul, Polynomial.eval_C]
lemma F3 (m : ℕ) (x y : Fin (m + 3) -> QOmega) (z u : QOmega)
    (hx0 : x 0 = u) (hx1 : x 1 = ω * u) (hx2 : x 2 = ω ^ 2 * u) :
    Ay (m + 3) x y z = 0 := by
  unfold Ay
  have hs0 : A6 (A4 (2 * (m + 3) + 1) 1) (A8 x y z) = 0 := by
    apply Cv (by omega) (Or.inl rfl) (A8 x y z) u
    . unfold A8; simp [hx0]
    . unfold A8; simp [hx1]
    . unfold A8
      rw [dif_pos (by dsimp; omega)]
      have h2 : (⟨2, by omega⟩ : Fin (m + 3)) = 2 := by
        ext; simp [Nat.mod_eq_of_lt (show 2 < m + 3 by omega)]
      rw [h2, hx2]
  rw [hs0, mul_zero, zero_mul]
lemma F2 (x y : Fin 2 -> QOmega) (z u : QOmega)
    (hx0 : x 0 = u) (hx1 : x 1 = ω * u) (hz : z = ω ^ 2 * u) :
    Ay 2 x y z = 0 := by
  unfold Ay
  let σ : Equiv.Perm (Fin 5) := Equiv.swap 2 4
  have hs0 : A6 (A4 5 1) (A8 x y z) = 0 := by
    rw [<- Af _ _ σ]
    apply Cv (by omega) (Or.inl rfl) ((A8 x y z) ∘ σ) u
    . change A8 x y z (Equiv.swap (2 : Fin 5) 4 0) = u
      rw [Equiv.swap_apply_of_ne_of_ne (by decide) (by decide)]
      unfold A8; simp [hx0]
    . change A8 x y z (Equiv.swap (2 : Fin 5) 4 1) = ω * u
      rw [Equiv.swap_apply_of_ne_of_ne (by decide) (by decide)]
      unfold A8; simp [hx1]
    . change A8 x y z (Equiv.swap (2 : Fin 5) 4 2) = ω ^ 2 * u
      rw [Equiv.swap_apply_left]
      unfold A8; simp [hz]
  rw [hs0, mul_zero, zero_mul]
lemma E9 (v : Fin 3 -> QOmega) :
    A6 (A4 3 1) v = v 0 + v 1 + v 2 := by
  suffices h : (fun w : Fin 3 -> QOmega => A6 (A4 3 1) w - (w 0 + w 1 + w 2)) v = 0 by
    exact sub_eq_zero.mp h
  apply Aw
    (fun w : Fin 3 -> QOmega => A6 (A4 3 1) w - (w 0 + w 1 + w 2))
  . intro w i
    obtain ⟨p, hp⟩ := An (B5 (A4 3 1)) w i
    let lin : Fin 3 -> Polynomial QOmega := fun k =>
      if k = i then Polynomial.X else Polynomial.C (w k)
    refine ⟨p - (lin 0 + lin 1 + lin 2), fun t => ?_⟩
    simp only [A6, Polynomial.eval_sub, Polynomial.eval_add, <- hp t]
    congr 1
    have hlin : ∀ k : Fin 3, (lin k).eval t = Function.update w i t k := fun k => by
      dsimp only [lin]; by_cases h : k = i <;> simp [h]
    rw [hlin 0, hlin 1, hlin 2]
  . intro f hf
    let w : Fin 3 -> QOmega := fun k => ((f k + 1 : ℕ) : QOmega)
    have hwinj : Function.Injective w := fun a b hab =>
      hf (by have hnat : f a + 1 = f b + 1 := Nat.cast_injective hab; omega)
    have hvd_ne : (Matrix.vandermonde w).det ≠ 0 :=
      Matrix.det_vandermonde_ne_zero_iff.mpr hwinj
    rw [sub_eq_zero]
    apply mul_left_cancel₀ hvd_ne
    rw [B3, Matrix.det_fin_three, Matrix.det_fin_three]
    have he0 : A4 3 1 0 = 0 := rfl
    have he1 : A4 3 1 1 = 1 := rfl
    have he2 : A4 3 1 2 = 3 := rfl
    simp only [B4, Matrix.vandermonde, Matrix.of_apply, he0, he1, he2, Fin.val_zero, Fin.val_one, Fin.val_two]
    ring
lemma E8 (v : Fin 3 -> QOmega) :
    A6 (A4 3 2) v = v 0 * v 1 + v 1 * v 2 + v 2 * v 0 := by
  suffices h : (fun w : Fin 3 -> QOmega =>
      A6 (A4 3 2) w - (w 0 * w 1 + w 1 * w 2 + w 2 * w 0)) v = 0 by
    exact sub_eq_zero.mp h
  apply Aw
    (fun w : Fin 3 -> QOmega => A6 (A4 3 2) w - (w 0 * w 1 + w 1 * w 2 + w 2 * w 0))
  . intro w i
    obtain ⟨p, hp⟩ := An (B5 (A4 3 2)) w i
    let lin : Fin 3 -> Polynomial QOmega := fun k =>
      if k = i then Polynomial.X else Polynomial.C (w k)
    refine ⟨p - (lin 0 * lin 1 + lin 1 * lin 2 + lin 2 * lin 0), fun t => ?_⟩
    simp only [A6, Polynomial.eval_sub, Polynomial.eval_add, Polynomial.eval_mul, <- hp t]
    congr 1
    have hlin : ∀ k : Fin 3, (lin k).eval t = Function.update w i t k := fun k => by
      dsimp only [lin]; by_cases h : k = i <;> simp [h]
    rw [hlin 0, hlin 1, hlin 2]
  . intro f hf
    let w : Fin 3 -> QOmega := fun k => ((f k + 1 : ℕ) : QOmega)
    have hwinj : Function.Injective w := fun a b hab =>
      hf (by have hnat : f a + 1 = f b + 1 := Nat.cast_injective hab; omega)
    have hvd_ne : (Matrix.vandermonde w).det ≠ 0 :=
      Matrix.det_vandermonde_ne_zero_iff.mpr hwinj
    rw [sub_eq_zero]
    apply mul_left_cancel₀ hvd_ne
    rw [B3, Matrix.det_fin_three, Matrix.det_fin_three]
    have he0 : A4 3 2 0 = 0 := rfl
    have he1 : A4 3 2 1 = 2 := rfl
    have he2 : A4 3 2 2 = 3 := rfl
    simp only [B4, Matrix.vandermonde, Matrix.of_apply, he0, he1, he2, Fin.val_zero, Fin.val_one, Fin.val_two]
    ring
lemma Ev (x y : Fin 0 -> QOmega) (z : QOmega) :
    At 0 x y z = Ay 0 x y z := by
  have hL : At 0 x y z = 1 := by
    rw [Bz]
    let p0 : C2 0 :=
      ((fun i => Fin.elim0 i, fun _ => false), (fun _ _ => false, fun i => Fin.elim0 i))
    rw [Finset.sum_eq_single p0]
    . unfold Ac
      have hB : Aq p0.1.1 p0.1.2 p0.2.1 p0.2.2 :=
        ⟨fun i => Fin.elim0 i, rfl, fun _ => rfl, rfl, fun j => Fin.elim0 j⟩
      rw [if_pos hB]; simp
    . intro p _ hp
      unfold Ac
      rw [if_neg]
      intro hB; apply hp
      rcases p with ⟨⟨hT, hM⟩, ⟨vT, vM⟩⟩
      apply Prod.ext <;> apply Prod.ext
      . funext i; exact Fin.elim0 i
      . funext j; fin_cases j; exact hB.2.1
      . funext i j; fin_cases i; fin_cases j; exact hB.2.2.1 0
      . funext j; exact Fin.elim0 j
    . intro h; exact absurd (Finset.mem_univ _) h
  have hs : ∀ r, A6 (A4 1 r) (A8 x y z) = 1 := fun r => by
    have hv : (Matrix.vandermonde (A8 x y z)).det = 1 := by
      rw [Matrix.det_fin_one]; simp [Matrix.vandermonde]
    have hdet : (B4 (A4 1 r) (A8 x y z)).det = 1 := by
      rw [Matrix.det_fin_one]; simp [B4, A4]
    have hmul := B3 (A4 1 r) (A8 x y z)
    rw [hv, hdet, one_mul] at hmul
    exact hmul
  unfold Ay
  rw [hL, hs 1, hs 2]; simp
lemma Ez (x y : Fin 1 -> QOmega) (z : QOmega) :
    At 1 x y z = Ay 1 x y z := by
  let Free5 := (Bool × Bool) × Bool × (Bool × Bool)
  let embed1 : Free5 -> C2 1 := fun q =>
    let h1 := q.1.1; let h2 := q.1.2; let hm := q.2.1; let v0 := q.2.2.1; let vm := q.2.2.2
    ((fun _ j => match j.1 with | 0 => false | 1 => h1 | 2 => h2 | _ => true,
      fun j => match j.1 with | 0 => false | _ => hm),
     (fun i j => match i.1, j.1 with | 0, _ => false | _, 0 => v0 | _, 1 => hm | _, _ => !vm,
      fun _ => vm))
  let proj1 : C2 1 -> Free5 := fun p =>
    ((p.1.1 0 1, p.1.1 0 2), p.1.2 1, (p.2.1 1 0, p.2.2 0))
  let w5 (q : Free5) : QOmega :=
    let h1 := q.1.1; let h2 := q.1.2; let hm := q.2.1; let v0 := q.2.2.1; let vm := q.2.2.2
    W (x 0) (y 0) false h1 false v0 * W (x 0) z h1 h2 false hm * W (x 0) (y 0) h2 true false (!vm) * W z (y 0) false hm v0 vm
  have hsum : At 1 x y z = 1 * ∑ q : Free5, w5 q := by
    rw [Bz]
    refine Bd (fun p : C2 1 => Ac x y z p.1.1 p.1.2 p.2.1 p.2.2)
      w5 1 embed1 proj1 (fun q => rfl) ?_ ?_
    . rintro ⟨⟨hT, hM⟩, ⟨vT, vM⟩⟩ hne
      have hB : Aq hT hM vT vM := by by_contra h; exact hne (by simp [Ac, h])
      apply Prod.ext <;> apply Prod.ext
      . funext i j; fin_cases i; fin_cases j <;>
          first | rfl | exact (hB.1 0).1.symm | exact (hB.1 0).2.symm
      . funext j; fin_cases j <;> first | rfl | exact hB.2.1.symm
      . funext i j; fin_cases i <;> fin_cases j <;>
          first | rfl | exact (hB.2.2.1 _).symm | exact hB.2.2.2.1 | exact (hB.2.2.2.2 0).symm
      . funext j; fin_cases j; rfl
    . intro q
      rw [one_mul]
      unfold Ac
      have hB : Aq (embed1 q).1.1 (embed1 q).1.2 (embed1 q).2.1 (embed1 q).2.2 :=
        ⟨fun i => by fin_cases i; exact ⟨rfl, rfl⟩, rfl,
         fun j => by fin_cases j <;> rfl, rfl, fun j => by fin_cases j; rfl⟩
      rw [if_pos hB]
      change (∏ i : Fin 1, ∏ j : Fin 3,
          W (x i) (A7 y z j) ((embed1 q).1.1 i j.castSucc) ((embed1 q).1.1 i j.succ)
            ((embed1 q).2.1 i.castSucc j) ((embed1 q).2.1 i.succ j)) * (∏ j : Fin 1, W z (y j) ((embed1 q).1.2 j.castSucc) ((embed1 q).1.2 j.succ)
            ((embed1 q).2.1 (Fin.last 1) ⟨j.1, by omega⟩) ((embed1 q).2.2 j)) = _
      simp [Fin.prod_univ_one, Fin.prod_univ_three, embed1, A7, w5]
  rw [hsum, one_mul]
  have hL : (∑ q : Free5, w5 q) =
      3 * ω ^ 2 * x 0 * (x 0 + y 0 + z) * (x 0 * y 0 + y 0 * z + z * x 0) := by
    dsimp only [Free5]
    simp_rw [Fintype.sum_prod_type]
    simp only [w5, Fintype.sum_bool, Bool.not_false, Bool.not_true, W, zero_mul, mul_zero, add_zero, zero_add]
    ring_nf
    simp only [ω_sq, ω_cube, ω_pow_four, ω_pow_five, ω_pow_six]
    ring
  rw [hL]
  unfold Ay
  rw [E9, E8, Fin.prod_univ_one]
  have hj0 : A8 x y z 0 = x 0 := by unfold A8; simp
  have hj1 : A8 x y z 1 = y 0 := by unfold A8; simp
  have hj2 : A8 x y z 2 = z := by unfold A8; simp
  rw [hj0, hj1, hj2]
  ring
lemma D1 {n : ℕ}
    (G : (Fin n -> QOmega) -> QOmega) (Q : QOmega -> QOmega) (u0 : QOmega)
    (hfac : ∀ (x : Fin n -> QOmega) (i : Fin n),
      ∃ c : QOmega, ∀ t : QOmega, G (Function.update x i t) = c * Q t) :
    ∀ x : Fin n -> QOmega,
      G x * (Q u0) ^ n = G (fun _ => u0) * ∏ i : Fin n, Q (x i) := by
  have hind : ∀ (k : ℕ) (hk : k <= n) (x : Fin n -> QOmega),
      G x * (Q u0) ^ k =
        G (fun i => if i.1 < k then u0 else x i) * ∏ i ∈ Finset.univ.filter (fun i : Fin n => i.1 < k), Q (x i) := by
    intro k
    induction k with
    | zero =>
      intro _ x
      have hf : Finset.univ.filter (fun i : Fin n => i.1 < 0) = ∅ := by ext i; simp
      have hx0 : (fun i : Fin n => if i.1 < 0 then u0 else x i) = x :=
        funext fun i => if_neg (Nat.not_lt_zero i.1)
      rw [hf, hx0, Finset.prod_empty, pow_zero, mul_one]
    | succ k ih =>
      intro hk x
      let idx : Fin n := ⟨k, hk⟩
      let x' : Fin n -> QOmega := fun i => if i.1 < k then u0 else x i
      obtain ⟨c, hc⟩ := hfac x' idx
      have hx'_self : Function.update x' idx (x idx) = x' := by
        funext i
        by_cases hi : i = idx
        . subst hi; simp [x', idx]
        . simp [hi]
      have hx'_u0 : Function.update x' idx u0 = fun i => if i.1 < k + 1 then u0 else x i := by
        funext i
        by_cases hi : i = idx
        . subst hi; simp [idx]
        . have hne : i.1 ≠ k := fun h => hi (Fin.ext h)
          rw [Function.update_of_ne hi]
          dsimp only [x']
          by_cases hlt : i.1 < k
          . simp [hlt, show i.1 < k + 1 by omega]
          . simp [hlt, show ¬ (i.1 < k + 1) by omega]
      have hstep : G x' * Q u0 = G (fun i => if i.1 < k + 1 then u0 else x i) * Q (x idx) := by
        have h1 := hc (x idx); rw [hx'_self] at h1
        have h2 := hc u0; rw [hx'_u0] at h2
        rw [h1, h2]; ring
      have hfilt : Finset.univ.filter (fun i : Fin n => i.1 < k + 1) =
          insert idx (Finset.univ.filter (fun i : Fin n => i.1 < k)) := by
        ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
        constructor
        . intro hi; by_cases heq : i.1 = k
          . left; exact Fin.ext heq
          . right; omega
        . rintro (rfl | hi)
          . simp [idx]
          . omega
      have hnotmem : idx ∉ Finset.univ.filter (fun i : Fin n => i.1 < k) := by simp [idx]
      rw [hfilt, Finset.prod_insert hnotmem, pow_succ, <- mul_assoc, ih (Nat.le_of_succ_le hk) x]
      calc (G x' * ∏ i ∈ Finset.univ.filter (fun i : Fin n => i.1 < k), Q (x i)) * Q u0
          = (G x' * Q u0) * ∏ i ∈ Finset.univ.filter (fun i : Fin n => i.1 < k), Q (x i) := by ring
        _ = (G (fun i => if i.1 < k + 1 then u0 else x i) * Q (x idx)) *
            ∏ i ∈ Finset.univ.filter (fun i : Fin n => i.1 < k), Q (x i) := by rw [hstep]
        _ = _ := by ring
  intro x
  have h := hind n (le_refl n) x
  have hf : Finset.univ.filter (fun i : Fin n => i.1 < n) = Finset.univ := by ext i; simp [i.2]
  have hx : (fun i : Fin n => if i.1 < n then u0 else x i) = fun _ => u0 := by
    funext i; simp [i.2]
  rwa [hf, hx] at h
theorem Fr (m : ℕ) :
    ∀ (x y : Fin m -> QOmega) (z : QOmega), At m x y z = Ay m x y z := by
  induction m with
  | zero => exact Ev
  | succ m ih =>
    cases m with
    | zero => exact Ez
    | succ m =>
      intro x y z
      let F : (Fin (m + 3) -> QOmega) -> QOmega := fun w =>
        At (m + 2) x (fun j : Fin (m + 2) => w j.castSucc) (w (Fin.last (m + 2))) - Ay (m + 2) x (fun j : Fin (m + 2) => w j.castSucc) (w (Fin.last (m + 2)))
      suffices hF : ∀ w : Fin (m + 3) -> QOmega, F w = 0 by
        have h0 := hF (Fin.snoc y z)
        have hy_eq : (fun j : Fin (m + 2) => Fin.snoc (α := fun _ => QOmega) y z j.castSucc) = y := by
          funext j; simp [Fin.snoc_castSucc]
        have hz_eq : Fin.snoc (α := fun _ => QOmega) y z (Fin.last (m + 2)) = z := by
          simp [Fin.snoc_last]
        dsimp only [F] at h0
        rw [hy_eq, hz_eq] at h0
        exact sub_eq_zero.mp h0
      apply Aw F
      ·
        intro w i
        refine Fin.lastCases ?_ (fun k => ?_) i
        . obtain ⟨p1, hp1⟩ := Et (m + 2) x (fun j => w j.castSucc)
          obtain ⟨p2, hp2⟩ := Ea (m + 2) x (fun j => w j.castSucc)
          refine ⟨p1 - p2, fun t => ?_⟩
          have hy_eq : (fun j : Fin (m + 2) => Function.update w (Fin.last (m + 2)) t j.castSucc) =
              fun j => w j.castSucc := by
            funext j; exact Function.update_of_ne (Fin.castSucc_ne_last j) _ _
          dsimp only [F]
          rw [hy_eq, Function.update_self, hp1 t, hp2 t, Polynomial.eval_sub]
        . obtain ⟨p1, hp1⟩ := Eu (m + 2) x (fun j => w j.castSucc)
            (w (Fin.last (m + 2))) k
          obtain ⟨p2, hp2⟩ := Eb (m + 2) x (fun j => w j.castSucc)
            (w (Fin.last (m + 2))) k
          refine ⟨p1 - p2, fun t => ?_⟩
          have hy_eq : (fun j : Fin (m + 2) => Function.update w k.castSucc t j.castSucc) =
              Function.update (fun j => w j.castSucc) k t := by
            funext j
            by_cases hj : j = k
            . subst hj; simp
            . rw [Function.update_of_ne hj, Function.update_of_ne (fun h => hj (Fin.castSucc_injective _ h))]
          have hz_eq : Function.update w k.castSucc t (Fin.last (m + 2)) = w (Fin.last (m + 2)) :=
            Function.update_of_ne (Fin.castSucc_ne_last k).symm _ _
          dsimp only [F]
          rw [hy_eq, hz_eq, hp1 t, hp2 t, Polynomial.eval_sub]
      ·
        intro f hf
        let fY : Fin (m + 2) -> ℕ := fun j => f j.castSucc
        have hfY : Function.Injective fY := fun a b hab => Fin.castSucc_injective _ (hf hab)
        let y0 : Fin (m + 2) -> QOmega := fun j => ((fY j + 1 : ℕ) : QOmega)
        let z0 : QOmega := ((f (Fin.last (m + 2)) + 1 : ℕ) : QOmega)
        let S1 : Finset QOmega := Finset.univ.image (fun j : Fin (m + 2) => ω * y0 j)
        let S2 : Finset QOmega := Finset.univ.image (fun j : Fin (m + 2) => ω ^ 2 * y0 j)
        let S : Finset QOmega := insert (0 : QOmega) (S1 ∪ S2)
        have hcard : S.card = 2 * (m + 2) + 1 := card_rootSet_ω fY hfY
        let Q : QOmega -> QOmega := fun t => ∏ r ∈ S, (t - r)
        let G : (Fin (m + 2) -> QOmega) -> QOmega := fun x' =>
          At (m + 2) x' y0 z0 - Ay (m + 2) x' y0 z0
        have hG_fac : ∀ (x' : Fin (m + 2) -> QOmega) (i : Fin (m + 2)),
            ∃ c : QOmega, ∀ t : QOmega, G (Function.update x' i t) = c * Q t := by
          intro x' i
          obtain ⟨pL, hpL_deg, hpL_ev⟩ := Cq (m + 2) x' y0 z0 i
          obtain ⟨pR, hpR_deg, hpR_ev⟩ := Ec (m + 2) x' y0 z0 i
          let p : Polynomial QOmega := pL - pR
          have hp_ev : ∀ t : QOmega, G (Function.update x' i t) = p.eval t := fun t => by
            dsimp only [G, p]; rw [Polynomial.eval_sub, hpL_ev t, hpR_ev t]
          have hp_deg : p.natDegree <= S.card := by
            have hle : p.natDegree <= 2 * (m + 2) + 1 :=
              le_trans (Polynomial.natDegree_sub_le pL pR) (max_le hpL_deg hpR_deg)
            omega
          have hp_roots : ∀ r ∈ S, p.eval r = 0 := by
            intro r hr
            rw [<- hp_ev r]
            dsimp only [G]
            let σx : Equiv.Perm (Fin (m + 2)) := Equiv.swap 0 i
            let x1 : Fin (m + 2) -> QOmega := (Function.update x' i r) ∘ σx
            have hswxL : At (m + 2) (Function.update x' i r) y0 z0 = At (m + 2) x1 y0 z0 :=
              (F6 (Function.update x' i r) y0 z0 i).symm
            have hswxR : Ay (m + 2) (Function.update x' i r) y0 z0 = Ay (m + 2) x1 y0 z0 :=
              (Es (Function.update x' i r) y0 z0 σx).symm
            have hx10 : x1 0 = r := by simp [x1, σx]
            rw [hswxL, hswxR]
            rcases Finset.mem_insert.mp hr with rfl | h12
            . rw [Fu x1 y0 z0 hx10]
              unfold Ay
              rw [Fin.prod_univ_succ, hx10]; ring
            . rcases Finset.mem_union.mp h12 with h1 | h2
              . rcases Finset.mem_image.mp h1 with ⟨j, _, rfl⟩
                let σy : Equiv.Perm (Fin (m + 2)) := Equiv.swap 0 j
                let y1 : Fin (m + 2) -> QOmega := y0 ∘ σy
                have hswyL : At (m + 2) x1 y0 z0 = At (m + 2) x1 y1 z0 :=
                  (Dv x1 z0 fY j).symm
                have hswyR : Ay (m + 2) x1 y0 z0 = Ay (m + 2) x1 y1 z0 :=
                  (Dh x1 y0 z0 σy).symm
                have hy10 : y1 0 = y0 j := by simp [y1, σy]
                have hx0 : x1 0 = ω * y1 0 := by rw [hx10, hy10]
                rw [hswyL, hswyR, ZOdd_freeze_ω x1 y1 z0 hx0, oddRHS_freeze_ω x1 y1 z0 hx0, ih]
                ring
              . rcases Finset.mem_image.mp h2 with ⟨j, _, rfl⟩
                let σy : Equiv.Perm (Fin (m + 2)) := Equiv.swap 0 j
                let y1 : Fin (m + 2) -> QOmega := y0 ∘ σy
                have hswyL : At (m + 2) x1 y0 z0 = At (m + 2) x1 y1 z0 :=
                  (Dv x1 z0 fY j).symm
                have hswyR : Ay (m + 2) x1 y0 z0 = Ay (m + 2) x1 y1 z0 :=
                  (Dh x1 y0 z0 σy).symm
                have hy10 : y1 0 = y0 j := by simp [y1, σy]
                have hx0 : x1 0 = ω ^ 2 * y1 0 := by rw [hx10, hy10]
                rw [hswyL, hswyR, ZOdd_freeze_ω_sq x1 y1 z0 hx0, oddRHS_freeze_ω_sq x1 y1 z0 hx0, ih]
                ring
          obtain ⟨c, hc⟩ := D3 p S hp_deg hp_roots
          refine ⟨c, fun t => ?_⟩
          rw [hp_ev t, hc, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_prod]
          congr 1; refine Finset.prod_congr rfl fun r _ => by simp
        have hglobal := D1 G Q 1 hG_fac
        have hQ_ne : ∀ t : QOmega, t ∉ S -> Q t ≠ 0 := fun t ht =>
          Finset.prod_ne_zero_iff.mpr fun r hr => sub_ne_zero.mpr (fun h => ht (h ▸ hr))
        have hpos_not_mem : ∀ n : ℕ, 0 < n -> ((n : ℕ) : QOmega) ∉ S := by
          intro n hn hmem
          rcases Finset.mem_insert.mp hmem with h0 | h12
          . have hre := congrArg QOmega.re h0; simp at hre; omega
          . rcases Finset.mem_union.mp h12 with h1 | h2
            . rcases Finset.mem_image.mp h1 with ⟨j, _, hj⟩
              have him := congrArg QOmega.im hj
              simp [y0, ω] at him
              have : ((fY j + 1 : ℕ) : ℚ) > 0 := by positivity
              linarith
            . rcases Finset.mem_image.mp h2 with ⟨j, _, hj⟩
              have him := congrArg QOmega.im hj
              simp [y0, ω, pow_two] at him
              have : ((fY j + 1 : ℕ) : ℚ) > 0 := by positivity
              linarith
        have hQ1_ne : Q 1 ≠ 0 := hQ_ne 1 (by simpa using hpos_not_mem 1 (by omega))
        have hG1 : G (fun _ => 1) = 0 := by
          cases m with
          | zero =>
            let xStar : Fin 2 -> QOmega := fun i => if i.1 = 0 then ω * z0 else ω ^ 2 * z0
            have hx0 : xStar 0 = ω * z0 := by simp [xStar]
            have hx1 : xStar 1 = ω * (ω * z0) := by simp [xStar]; ring
            have hz_eq : z0 = ω ^ 2 * (ω * z0) := by
              rw [<- mul_assoc, <- pow_succ, ω_cube, one_mul]
            have hGstar : G xStar = 0 := by
              dsimp only [G]
              rw [Fj xStar y0 z0 (ω * z0) hx0 hx1 hz_eq, F2 xStar y0 z0 (ω * z0) hx0 hx1 hz_eq, sub_self]
            have hQ0 : Q (xStar 0) ≠ 0 := by
              apply hQ_ne
              rw [hx0]
              intro hmem
              rcases Finset.mem_insert.mp hmem with h0 | h12
              . have him := congrArg QOmega.im h0; simp [z0, ω] at him
                have : (f 2 : ℚ) >= 0 := by positivity
                linarith
              . rcases Finset.mem_union.mp h12 with h1 | h2
                . rcases Finset.mem_image.mp h1 with ⟨j, _, hj⟩
                  have him := congrArg QOmega.im hj; simp [y0, z0, ω] at him
                  have heq := hf (show f j.castSucc = f (Fin.last 2) from him)
                  exact Fin.castSucc_ne_last j heq
                . rcases Finset.mem_image.mp h2 with ⟨j, _, hj⟩
                  have hre := congrArg QOmega.re hj; simp [y0, z0, ω, pow_two] at hre
                  have : ((fY j + 1 : ℕ) : ℚ) > 0 := by positivity
                  linarith
            have hQ1' : Q (xStar 1) ≠ 0 := by
              apply hQ_ne
              have hx1' : xStar 1 = ω ^ 2 * z0 := by simp [xStar]
              rw [hx1']
              intro hmem
              rcases Finset.mem_insert.mp hmem with h0 | h12
              . have hre := congrArg QOmega.re h0; simp [z0, ω, pow_two] at hre
                have : (f 2 : ℚ) >= 0 := by positivity
                linarith
              . rcases Finset.mem_union.mp h12 with h1 | h2
                . rcases Finset.mem_image.mp h1 with ⟨j, _, hj⟩
                  have hre := congrArg QOmega.re hj; simp [y0, z0, ω, pow_two] at hre
                  have : ((f (Fin.last 2) + 1 : ℕ) : ℚ) > 0 := by positivity
                  linarith
                . rcases Finset.mem_image.mp h2 with ⟨j, _, hj⟩
                  have hre := congrArg QOmega.re hj; simp [y0, z0, ω, pow_two] at hre
                  have heq := hf (show f j.castSucc = f (Fin.last 2) from hre)
                  exact Fin.castSucc_ne_last j heq
            have hprod_ne : (∏ i : Fin 2, Q (xStar i)) ≠ 0 := by
              rw [Fin.prod_univ_two]; exact mul_ne_zero hQ0 hQ1'
            have hgl := hglobal xStar
            rw [hGstar, zero_mul] at hgl
            exact (mul_eq_zero.mp hgl.symm).resolve_right hprod_ne
          | succ m' =>
            let N : ℕ := Finset.univ.sup f + 2
            let u : QOmega := ((N : ℕ) : QOmega)
            let xStar : Fin (m' + 3) -> QOmega := fun i =>
              if i.1 = 0 then u
              else if i.1 = 1 then ω * u
              else if i.1 = 2 then ω ^ 2 * u
              else 1
            have hx0 : xStar 0 = u := by simp [xStar]
            have hx1 : xStar 1 = ω * u := by simp [xStar]
            have hx2 : xStar 2 = ω ^ 2 * u := by
              have h2mod : (2 : Fin (m' + 3)).1 = 2 := Nat.mod_eq_of_lt (show 2 < m' + 3 by omega)
              dsimp only [xStar]
              rw [h2mod]
              simp
            have hGstar : G xStar = 0 := by
              dsimp only [G]
              rw [Fk m' xStar y0 z0 u hx0 hx1 hx2, F3 m' xStar y0 z0 u hx0 hx1 hx2, sub_self]
            have hprod_ne : (∏ i : Fin (m' + 3), Q (xStar i)) ≠ 0 := by
              refine Finset.prod_ne_zero_iff.mpr fun i _ => hQ_ne (xStar i) ?_
              dsimp only [xStar]
              by_cases h0 : i.1 = 0
              . rw [if_pos h0]; exact hpos_not_mem N (by omega)
              . by_cases h1 : i.1 = 1
                . rw [if_neg h0, if_pos h1]
                  intro hmem
                  rcases Finset.mem_insert.mp hmem with hz | h12
                  . have him := congrArg QOmega.im hz; simp [u, ω] at him
                  . rcases Finset.mem_union.mp h12 with ha | hb
                    . rcases Finset.mem_image.mp ha with ⟨j, _, hj⟩
                      have him := congrArg QOmega.im hj; simp [y0, u, ω] at him
                      have hnat : fY j + 1 = N := by exact_mod_cast him
                      have hle : f j.castSucc <= Finset.univ.sup f := Finset.le_sup (Finset.mem_univ _)
                      dsimp only [fY, N] at hnat; omega
                    . rcases Finset.mem_image.mp hb with ⟨j, _, hj⟩
                      have hre := congrArg QOmega.re hj; simp [y0, u, ω, pow_two] at hre
                      have : ((fY j + 1 : ℕ) : ℚ) > 0 := by positivity
                      linarith
                . by_cases h2 : i.1 = 2
                  . rw [if_neg h0, if_neg h1, if_pos h2]
                    intro hmem
                    rcases Finset.mem_insert.mp hmem with hz | h12
                    . have hre := congrArg QOmega.re hz; simp [u, ω, pow_two] at hre
                    . rcases Finset.mem_union.mp h12 with ha | hb
                      . rcases Finset.mem_image.mp ha with ⟨j, _, hj⟩
                        have hre := congrArg QOmega.re hj; simp [y0, u, ω, pow_two] at hre
                      . rcases Finset.mem_image.mp hb with ⟨j, _, hj⟩
                        have hre := congrArg QOmega.re hj; simp [y0, u, ω, pow_two] at hre
                        have hnat : fY j + 1 = N := by
                          have hq : ((fY j : ℚ) + 1) = (N : ℚ) := by linarith
                          exact_mod_cast hq
                        have hle : f j.castSucc <= Finset.univ.sup f := Finset.le_sup (Finset.mem_univ _)
                        dsimp only [fY, N] at hnat; omega
                  . rw [if_neg h0, if_neg h1, if_neg h2]
                    simpa using hpos_not_mem 1 (by omega)
            have hgl := hglobal xStar
            rw [hGstar, zero_mul] at hgl
            exact (mul_eq_zero.mp hgl.symm).resolve_right hprod_ne
        have hGx := hglobal x
        rw [hG1, zero_mul] at hGx
        exact (mul_eq_zero.mp hGx).resolve_right (pow_ne_zero _ hQ1_ne)
theorem Ct (m : ℕ) :
    (3 : QOmega) ^ (m ^ 2) * (a (2 * m + 1) : QOmega) =
      A6 (A4 (2 * m + 1) 1) (fun _ => 1) * A6 (A4 (2 * m + 1) 2) (fun _ => 1) := by
  have h1 := Fr m (fun _ => 1) (fun _ => 1) 1
  rw [G4] at h1
  unfold Ay at h1
  have hjoin : A8 (fun _ : Fin m => (1 : QOmega)) (fun _ : Fin m => (1 : QOmega)) 1 =
      fun _ => 1 := by
    funext k; unfold A8; split_ifs <;> rfl
  rw [hjoin, Finset.prod_const_one, mul_one] at h1
  have hpow : (ω - 1) ^ (2 * m * (m + 1)) =
      (-ω) ^ (m * (m + 1)) * (3 : QOmega) ^ (m * (m + 1)) := by
    rw [show 2 * m * (m + 1) = 2 * (m * (m + 1)) by ring, pow_mul, ω_sub_one_sq, show -(3 : QOmega) * ω = (-ω) * (3 : QOmega) by ring, mul_pow]
  rw [hpow] at h1
  have hneω : (-ω) ^ (m * (m + 1)) ≠ 0 := pow_ne_zero _ (neg_ne_zero.mpr ω_ne_zero)
  have h2 : (3 : QOmega) ^ (m * (m + 1)) * (a (2 * m + 1) : QOmega) =
      (3 : QOmega) ^ m * A6 (A4 (2 * m + 1) 1) (fun _ => 1) * A6 (A4 (2 * m + 1) 2) (fun _ => 1) := by
    apply mul_left_cancel₀ hneω
    calc (-ω) ^ (m * (m + 1)) * ((3 : QOmega) ^ (m * (m + 1)) * (a (2 * m + 1) : QOmega))
        = (-ω) ^ (m * (m + 1)) * (3 : QOmega) ^ (m * (m + 1)) * (a (2 * m + 1) : QOmega) := by ring
      _ = (-ω) ^ (m * (m + 1)) * (3 : QOmega) ^ m *
            A6 (A4 (2 * m + 1) 1) (fun _ => 1) * A6 (A4 (2 * m + 1) 2) (fun _ => 1) := h1
      _ = (-ω) ^ (m * (m + 1)) * ((3 : QOmega) ^ m *
            A6 (A4 (2 * m + 1) 1) (fun _ => 1) * A6 (A4 (2 * m + 1) 2) (fun _ => 1)) := by ring
  have hne3 : (3 : QOmega) ^ m ≠ 0 := pow_ne_zero _ (by norm_num)
  have hexp : m * (m + 1) = m + m ^ 2 := by ring
  apply mul_left_cancel₀ hne3
  rw [<- mul_assoc, <- pow_add, <- hexp, h2]; ring
lemma Dp (N : ℕ) :
    (∏ i : Fin N, ((N - i.1 : ℕ) : QOmega)) = (N.factorial : QOmega) := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Fin.prod_univ_succ, Nat.factorial_succ, Nat.cast_mul]
    simp only [Fin.val_zero, Nat.sub_zero, Fin.val_succ, Nat.succ_sub_succ_eq_sub]
    rw [ih]
lemma Cn (N r : ℕ) (hr : r = 1 \/ r = 2) :
    (N.factorial : QOmega) * A6 (A4 (N + 1) r) (fun _ => 1) =
      (∏ i : Fin N, ((A4 (N + 1) r (Fin.last N) - A4 N r i : ℕ) : QOmega)) * A6 (A4 N r) (fun _ => 1) := by
  have hIoi_split : ∀ i : Fin N,
      Finset.Ioi i.castSucc =
        insert (Fin.last N) ((Finset.Ioi i).map Fin.castSuccEmb) := by
    intro i; ext j
    simp only [Finset.mem_Ioi, Finset.mem_insert, Finset.mem_map, Fin.castSuccEmb_apply]
    constructor
    . refine Fin.lastCases (fun _ => Or.inl rfl) (fun j' hlt => Or.inr ⟨j', ?_, rfl⟩) j
      exact Fin.castSucc_lt_castSucc_iff.mp hlt
    . rintro (rfl | ⟨j', hj', rfl⟩)
      . exact Fin.castSucc_lt_last i
      . exact Fin.castSucc_lt_castSucc_iff.mpr hj'
  have hnotmem : ∀ i : Fin N,
      Fin.last N ∉ (Finset.Ioi i).map Fin.castSuccEmb := by
    intro i hmem
    rcases Finset.mem_map.mp hmem with ⟨j', _, hj'⟩
    exact Fin.castSucc_ne_last j' hj'
  have hV_step : (∏ i : Fin (N + 1), ∏ j ∈ Finset.Ioi i, ((j.1 - i.1 : ℕ) : QOmega)) =
      (N.factorial : QOmega) * ∏ i : Fin N, ∏ j ∈ Finset.Ioi i, ((j.1 - i.1 : ℕ) : QOmega) := by
    rw [Fin.prod_univ_castSucc]
    have hlast : Finset.Ioi (Fin.last N) = ∅ := by
      ext j; simp only [Finset.mem_Ioi, Finset.notMem_empty, iff_false, not_lt]; exact Fin.le_last j
    rw [hlast, Finset.prod_empty, mul_one]
    have hinner : ∀ i : Fin N,
        (∏ j ∈ Finset.Ioi i.castSucc, ((j.1 - i.castSucc.1 : ℕ) : QOmega)) =
          ((N - i.1 : ℕ) : QOmega) * ∏ j ∈ Finset.Ioi i, ((j.1 - i.1 : ℕ) : QOmega) := by
      intro i
      rw [hIoi_split i, Finset.prod_insert (hnotmem i), Finset.prod_map]
      rfl
    simp_rw [hinner, Finset.prod_mul_distrib, Dp]
  have hW_step : (∏ i : Fin (N + 1), ∏ j ∈ Finset.Ioi i,
        ((A4 (N + 1) r j - A4 (N + 1) r i : ℕ) : QOmega)) =
      (∏ i : Fin N, ((A4 (N + 1) r (Fin.last N) - A4 N r i : ℕ) : QOmega)) * ∏ i : Fin N, ∏ j ∈ Finset.Ioi i, ((A4 N r j - A4 N r i : ℕ) : QOmega) := by
    rw [Fin.prod_univ_castSucc]
    have hlast : Finset.Ioi (Fin.last N) = ∅ := by
      ext j; simp only [Finset.mem_Ioi, Finset.notMem_empty, iff_false, not_lt]; exact Fin.le_last j
    rw [hlast, Finset.prod_empty, mul_one]
    have hinner : ∀ i : Fin N,
        (∏ j ∈ Finset.Ioi i.castSucc,
          ((A4 (N + 1) r j - A4 (N + 1) r i.castSucc : ℕ) : QOmega)) =
          ((A4 (N + 1) r (Fin.last N) - A4 N r i : ℕ) : QOmega) * ∏ j ∈ Finset.Ioi i, ((A4 N r j - A4 N r i : ℕ) : QOmega) := by
      intro i
      rw [hIoi_split i, Finset.prod_insert (hnotmem i), Finset.prod_map]
      rfl
    simp_rw [hinner, Finset.prod_mul_distrib]
  have hV_ne : (∏ i : Fin N, ∏ j ∈ Finset.Ioi i, ((j.1 - i.1 : ℕ) : QOmega)) ≠ 0 := by
    refine Finset.prod_ne_zero_iff.mpr fun i _ => Finset.prod_ne_zero_iff.mpr fun j hj => ?_
    have hij : i < j := Finset.mem_Ioi.mp hj
    have hlt : i.1 < j.1 := hij
    exact Nat.cast_ne_zero.mpr (by omega)
  have hN1 := Ds (A4 (N + 1) r) (Dn hr)
  have hN0 := Ds (A4 N r) (Dn hr)
  rw [hV_step, hW_step, <- hN0] at hN1
  apply mul_left_cancel₀ hV_ne
  calc (∏ i : Fin N, ∏ j ∈ Finset.Ioi i, ((j.1 - i.1 : ℕ) : QOmega)) *
        ((N.factorial : QOmega) * A6 (A4 (N + 1) r) (fun _ => 1))
      = (N.factorial : QOmega) * (∏ i : Fin N, ∏ j ∈ Finset.Ioi i, ((j.1 - i.1 : ℕ) : QOmega)) * A6 (A4 (N + 1) r) (fun _ => 1) := by ring
    _ = (∏ i : Fin N, ((A4 (N + 1) r (Fin.last N) - A4 N r i : ℕ) : QOmega)) *
        ((∏ i : Fin N, ∏ j ∈ Finset.Ioi i, ((j.1 - i.1 : ℕ) : QOmega)) * A6 (A4 N r) (fun _ => 1)) := hN1
    _ = _ := by ring
lemma Co {m : ℕ} (f : Fin (2 * m) -> ℕ) :
    (∏ i : Fin (2 * m), f i) =
      ∏ k : Fin m, (f ⟨2 * k.1, by omega⟩ * f ⟨2 * k.1 + 1, by omega⟩) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Fin.prod_univ_castSucc]
    have hsplit : (∏ i : Fin (2 * (m + 1)), f i) =
        (∏ i : Fin (2 * m), f ⟨i.1, by omega⟩) * (f ⟨2 * m, by omega⟩ * f ⟨2 * m + 1, by omega⟩) := by
      have h1 := Fin.prod_univ_castSucc (fun i : Fin (2 * m + 2) => f i)
      have h2 := Fin.prod_univ_castSucc (fun i : Fin (2 * m + 1) => f i.castSucc)
      change (∏ i : Fin (2 * m + 2), f i) = _
      rw [h1, h2, mul_assoc]
      rfl
    rw [hsplit, ih (fun i => f ⟨i.1, by omega⟩)]
    rfl
lemma E5 (m : ℕ) :
    (∏ i : Fin (2 * m), (A4 (2 * m + 1) 1 (Fin.last (2 * m)) - A4 (2 * m) 1 i)) * (∏ i : Fin (2 * m), (A4 (2 * m + 1) 2 (Fin.last (2 * m)) - A4 (2 * m) 2 i)) =
    (3 * m).factorial * 3 ^ m * m.factorial := by
  rw [Co, Co, <- Finset.prod_mul_distrib]
  have hterm : ∀ k : Fin m,
      ((A4 (2 * m + 1) 1 (Fin.last (2 * m)) - A4 (2 * m) 1 ⟨2 * k.1, by omega⟩) * (A4 (2 * m + 1) 1 (Fin.last (2 * m)) - A4 (2 * m) 1 ⟨2 * k.1 + 1, by omega⟩)) * ((A4 (2 * m + 1) 2 (Fin.last (2 * m)) - A4 (2 * m) 2 ⟨2 * k.1, by omega⟩) * (A4 (2 * m + 1) 2 (Fin.last (2 * m)) - A4 (2 * m) 2 ⟨2 * k.1 + 1, by omega⟩)) =
      (3 * (m - k.1) * (3 * (m - k.1) - 1) * (3 * (m - k.1) - 2)) * (3 * (m - k.1)) := by
    intro k
    have hlast1 : A4 (2 * m + 1) 1 (Fin.last (2 * m)) = 3 * m := by
      unfold A4; simp
    have hlast2 : A4 (2 * m + 1) 2 (Fin.last (2 * m)) = 3 * m := by
      unfold A4; simp
    have he1 : A4 (2 * m) 1 ⟨2 * k.1, by omega⟩ = 3 * k.1 := by unfold A4; simp
    have ho1 : A4 (2 * m) 1 ⟨2 * k.1 + 1, by omega⟩ = 3 * k.1 + 1 := by
      unfold A4; simp [Nat.add_mod, Nat.mul_div_right _ (by omega : 0 < 2)]; omega
    have he2 : A4 (2 * m) 2 ⟨2 * k.1, by omega⟩ = 3 * k.1 := by unfold A4; simp
    have ho2 : A4 (2 * m) 2 ⟨2 * k.1 + 1, by omega⟩ = 3 * k.1 + 2 := by
      unfold A4; simp [Nat.add_mod, Nat.mul_div_right _ (by omega : 0 < 2)]; omega
    rw [hlast1, hlast2, he1, ho1, he2, ho2]
    have h0 : 3 * m - 3 * k.1 = 3 * (m - k.1) := by omega
    have h1 : 3 * m - (3 * k.1 + 1) = 3 * (m - k.1) - 1 := by omega
    have h2 : 3 * m - (3 * k.1 + 2) = 3 * (m - k.1) - 2 := by omega
    rw [h0, h1, h2]; ring
  simp_rw [hterm]
  rw [Finset.prod_mul_distrib]
  have h1 : ∀ n : ℕ,
      (∏ k : Fin n, (3 * (n - k.1) * (3 * (n - k.1) - 1) * (3 * (n - k.1) - 2))) =
        (3 * n).factorial := by
    intro n; induction n with
    | zero => simp
    | succ n ih =>
      rw [Fin.prod_univ_succ]
      simp only [Fin.val_zero, Nat.sub_zero, Fin.val_succ, Nat.succ_sub_succ_eq_sub, ih]
      have hf : (3 * (n + 1)).factorial =
          (3 * (n + 1)) * (3 * (n + 1) - 1) * (3 * (n + 1) - 2) * (3 * n).factorial := by
        rw [show 3 * (n + 1) = (3 * n + 2) + 1 by omega, Nat.factorial_succ, show 3 * n + 2 = (3 * n + 1) + 1 by omega, Nat.factorial_succ, show 3 * n + 1 = (3 * n) + 1 by omega, Nat.factorial_succ]
        have ha : (3 * n + 2 + 1) - 1 = 3 * n + 2 := by omega
        have hb : (3 * n + 2 + 1) - 2 = 3 * n + 1 := by omega
        rw [ha, hb]; ring
      rw [hf]
  have h2 : ∀ n : ℕ, (∏ k : Fin n, (3 * (n - k.1))) = 3 ^ n * n.factorial := by
    intro n; induction n with
    | zero => simp
    | succ n ih =>
      rw [Fin.prod_univ_succ]
      simp only [Fin.val_zero, Nat.sub_zero, Fin.val_succ, Nat.succ_sub_succ_eq_sub, ih, pow_succ, Nat.factorial_succ]
      ring
  rw [h1 m, h2 m]; ring
lemma Ed (m : ℕ) :
    (∏ i : Fin (2 * m + 1), (A4 (2 * m + 2) 1 (Fin.last (2 * m + 1)) - A4 (2 * m + 1) 1 i)) * (∏ i : Fin (2 * m + 1), (A4 (2 * m + 2) 2 (Fin.last (2 * m + 1)) - A4 (2 * m + 1) 2 i)) =
    (3 * m + 2).factorial * 3 ^ m * m.factorial := by
  rw [Fin.prod_univ_castSucc, Fin.prod_univ_castSucc]
  have hL1 : A4 (2 * m + 2) 1 (Fin.last (2 * m + 1)) = 3 * m + 1 := by
    unfold A4; simp [Nat.add_mod]; omega
  have hL2 : A4 (2 * m + 2) 2 (Fin.last (2 * m + 1)) = 3 * m + 2 := by
    unfold A4; simp [Nat.add_mod]; omega
  have hM1 : A4 (2 * m + 1) 1 (Fin.last (2 * m)) = 3 * m := by unfold A4; simp
  have hM2 : A4 (2 * m + 1) 2 (Fin.last (2 * m)) = 3 * m := by unfold A4; simp
  rw [hL1, hL2, hM1, hM2]
  have hlast_prod : (3 * m + 1 - 3 * m) * (3 * m + 2 - 3 * m) = 2 := by
    have ha : 3 * m + 1 - 3 * m = 1 := by omega
    have hb : 3 * m + 2 - 3 * m = 2 := by omega
    rw [ha, hb]
  have hrearr :
      ((∏ i : Fin (2 * m), (3 * m + 1 - A4 (2 * m + 1) 1 i.castSucc)) * (3 * m + 1 - 3 * m)) * ((∏ i : Fin (2 * m), (3 * m + 2 - A4 (2 * m + 1) 2 i.castSucc)) * (3 * m + 2 - 3 * m)) =
      2 * ((∏ i : Fin (2 * m), (3 * m + 1 - A4 (2 * m) 1 i)) * (∏ i : Fin (2 * m), (3 * m + 2 - A4 (2 * m) 2 i))) := by
    have h1 : ∀ i : Fin (2 * m), A4 (2 * m + 1) 1 i.castSucc = A4 (2 * m) 1 i := fun _ => rfl
    have h2 : ∀ i : Fin (2 * m), A4 (2 * m + 1) 2 i.castSucc = A4 (2 * m) 2 i := fun _ => rfl
    simp_rw [h1, h2]
    calc ((∏ i : Fin (2 * m), (3 * m + 1 - A4 (2 * m) 1 i)) * (3 * m + 1 - 3 * m)) *
          ((∏ i : Fin (2 * m), (3 * m + 2 - A4 (2 * m) 2 i)) * (3 * m + 2 - 3 * m))
        = ((3 * m + 1 - 3 * m) * (3 * m + 2 - 3 * m)) * ((∏ i : Fin (2 * m), (3 * m + 1 - A4 (2 * m) 1 i)) * (∏ i : Fin (2 * m), (3 * m + 2 - A4 (2 * m) 2 i))) := by ring
      _ = _ := by rw [hlast_prod]
  rw [hrearr, Co, Co, <- Finset.prod_mul_distrib]
  have hterm : ∀ k : Fin m,
      ((3 * m + 1 - A4 (2 * m) 1 ⟨2 * k.1, by omega⟩) * (3 * m + 1 - A4 (2 * m) 1 ⟨2 * k.1 + 1, by omega⟩)) * ((3 * m + 2 - A4 (2 * m) 2 ⟨2 * k.1, by omega⟩) * (3 * m + 2 - A4 (2 * m) 2 ⟨2 * k.1 + 1, by omega⟩)) =
      ((3 * (m - k.1) + 2) * (3 * (m - k.1) + 1) * (3 * (m - k.1))) * (3 * (m - k.1)) := by
    intro k
    have he1 : A4 (2 * m) 1 ⟨2 * k.1, by omega⟩ = 3 * k.1 := by unfold A4; simp
    have ho1 : A4 (2 * m) 1 ⟨2 * k.1 + 1, by omega⟩ = 3 * k.1 + 1 := by
      unfold A4; simp [Nat.add_mod, Nat.mul_div_right _ (by omega : 0 < 2)]; omega
    have he2 : A4 (2 * m) 2 ⟨2 * k.1, by omega⟩ = 3 * k.1 := by unfold A4; simp
    have ho2 : A4 (2 * m) 2 ⟨2 * k.1 + 1, by omega⟩ = 3 * k.1 + 2 := by
      unfold A4; simp [Nat.add_mod, Nat.mul_div_right _ (by omega : 0 < 2)]; omega
    rw [he1, ho1, he2, ho2]
    have h0 : 3 * m + 1 - 3 * k.1 = 3 * (m - k.1) + 1 := by omega
    have h1 : 3 * m + 1 - (3 * k.1 + 1) = 3 * (m - k.1) := by omega
    have h2 : 3 * m + 2 - 3 * k.1 = 3 * (m - k.1) + 2 := by omega
    have h3 : 3 * m + 2 - (3 * k.1 + 2) = 3 * (m - k.1) := by omega
    rw [h0, h1, h2, h3]; ring
  simp_rw [hterm]
  rw [Finset.prod_mul_distrib]
  have h1 : ∀ n : ℕ,
      2 * (∏ k : Fin n, ((3 * (n - k.1) + 2) * (3 * (n - k.1) + 1) * (3 * (n - k.1)))) =
        (3 * n + 2).factorial := by
    intro n; induction n with
    | zero => simp
    | succ n ih =>
      rw [Fin.prod_univ_succ]
      simp only [Fin.val_zero, Nat.sub_zero, Fin.val_succ, Nat.succ_sub_succ_eq_sub]
      calc 2 * (((3 * (n + 1) + 2) * (3 * (n + 1) + 1) * (3 * (n + 1))) *
              ∏ k : Fin n, ((3 * (n - k.1) + 2) * (3 * (n - k.1) + 1) * (3 * (n - k.1))))
          = ((3 * (n + 1) + 2) * (3 * (n + 1) + 1) * (3 * (n + 1))) * (2 * ∏ k : Fin n, ((3 * (n - k.1) + 2) * (3 * (n - k.1) + 1) * (3 * (n - k.1)))) := by
              ring
        _ = ((3 * (n + 1) + 2) * (3 * (n + 1) + 1) * (3 * (n + 1))) * (3 * n + 2).factorial := by
              rw [ih]
        _ = (3 * (n + 1) + 2).factorial := by
              have hfac : (3 * (n + 1) + 2).factorial =
                  (3 * n + 5) * (3 * n + 4) * (3 * n + 3) * (3 * n + 2).factorial := by
                rw [show 3 * (n + 1) + 2 = (3 * n + 4) + 1 by omega, Nat.factorial_succ, show 3 * n + 4 = (3 * n + 3) + 1 by omega, Nat.factorial_succ, show 3 * n + 3 = (3 * n + 2) + 1 by omega, Nat.factorial_succ]
                ring
              rw [hfac]; ring
  have h2 : ∀ n : ℕ, (∏ k : Fin n, (3 * (n - k.1))) = 3 ^ n * n.factorial := by
    intro n; induction n with
    | zero => simp
    | succ n ih =>
      rw [Fin.prod_univ_succ]
      simp only [Fin.val_zero, Nat.sub_zero, Fin.val_succ, Nat.succ_sub_succ_eq_sub, ih, pow_succ, Nat.factorial_succ]
      ring
  calc 2 * ((∏ k : Fin m, ((3 * (m - k.1) + 2) * (3 * (m - k.1) + 1) * (3 * (m - k.1)))) *
          ∏ k : Fin m, (3 * (m - k.1)))
      = (2 * ∏ k : Fin m, ((3 * (m - k.1) + 2) * (3 * (m - k.1) + 1) * (3 * (m - k.1)))) * ∏ k : Fin m, (3 * (m - k.1)) := by ring
    _ = (3 * m + 2).factorial * (3 ^ m * m.factorial) := by rw [h1 m, h2 m]
    _ = _ := by ring
lemma Ek (m : ℕ) :
    ((2 * m).factorial : ℚ) ^ 2 * (a (2 * m + 1) : ℚ) =
      ((3 * m).factorial : ℚ) * (m.factorial : ℚ) * (a (2 * m) : ℚ) := by
  apply QOmega.ratCast_injective
  push_cast
  have h1 := Cn (2 * m) 1 (Or.inl rfl)
  have h2 := Cn (2 * m) 2 (Or.inr rfl)
  have hmul : (((2 * m).factorial : QOmega) * A6 (A4 (2 * m + 1) 1) (fun _ => 1)) * (((2 * m).factorial : QOmega) * A6 (A4 (2 * m + 1) 2) (fun _ => 1)) =
      ((∏ i : Fin (2 * m), ((A4 (2 * m + 1) 1 (Fin.last (2 * m)) - A4 (2 * m) 1 i : ℕ) : QOmega)) * A6 (A4 (2 * m) 1) (fun _ => 1)) * ((∏ i : Fin (2 * m), ((A4 (2 * m + 1) 2 (Fin.last (2 * m)) - A4 (2 * m) 2 i : ℕ) : QOmega)) * A6 (A4 (2 * m) 2) (fun _ => 1)) := by rw [h1, h2]
  have hnum : (∏ i : Fin (2 * m), ((A4 (2 * m + 1) 1 (Fin.last (2 * m)) - A4 (2 * m) 1 i : ℕ) : QOmega)) * (∏ i : Fin (2 * m), ((A4 (2 * m + 1) 2 (Fin.last (2 * m)) - A4 (2 * m) 2 i : ℕ) : QOmega)) =
      ((3 * m).factorial : QOmega) * (3 : QOmega) ^ m * (m.factorial : QOmega) := by
    have hnat := congrArg (fun k : ℕ => (k : QOmega)) (E5 m)
    simpa [Nat.cast_prod, Nat.cast_mul, Nat.cast_pow] using hnat
  have hpow : m ^ 2 = m + m * (m - 1) := by
    cases m with
    | zero => simp
    | succ m' => simp; ring
  have h3ne : (3 : QOmega) ^ (m ^ 2) ≠ 0 := pow_ne_zero _ (by norm_num)
  apply mul_left_cancel₀ h3ne
  calc (3 : QOmega) ^ (m ^ 2) * (((2 * m).factorial : QOmega) ^ 2 * (a (2 * m + 1) : QOmega))
      = ((2 * m).factorial : QOmega) ^ 2 * ((3 : QOmega) ^ (m ^ 2) * (a (2 * m + 1) : QOmega)) := by ring
    _ = ((2 * m).factorial : QOmega) ^ 2 *
        (A6 (A4 (2 * m + 1) 1) (fun _ => 1) * A6 (A4 (2 * m + 1) 2) (fun _ => 1)) := by rw [Ct]
    _ = (((2 * m).factorial : QOmega) * A6 (A4 (2 * m + 1) 1) (fun _ => 1)) *
        (((2 * m).factorial : QOmega) * A6 (A4 (2 * m + 1) 2) (fun _ => 1)) := by ring
    _ = ((∏ i : Fin (2 * m), ((A4 (2 * m + 1) 1 (Fin.last (2 * m)) - A4 (2 * m) 1 i : ℕ) : QOmega)) *
          A6 (A4 (2 * m) 1) (fun _ => 1)) * ((∏ i : Fin (2 * m), ((A4 (2 * m + 1) 2 (Fin.last (2 * m)) - A4 (2 * m) 2 i : ℕ) : QOmega)) * A6 (A4 (2 * m) 2) (fun _ => 1)) := hmul
    _ = ((∏ i : Fin (2 * m), ((A4 (2 * m + 1) 1 (Fin.last (2 * m)) - A4 (2 * m) 1 i : ℕ) : QOmega)) *
         (∏ i : Fin (2 * m), ((A4 (2 * m + 1) 2 (Fin.last (2 * m)) - A4 (2 * m) 2 i : ℕ) : QOmega))) * (A6 (A4 (2 * m) 1) (fun _ => 1) * A6 (A4 (2 * m) 2) (fun _ => 1)) := by ring
    _ = (((3 * m).factorial : QOmega) * (3 : QOmega) ^ m * (m.factorial : QOmega)) *
        ((3 : QOmega) ^ (m * (m - 1)) * (a (2 * m) : QOmega)) := by
          rw [hnum, <- Cr]
    _ = ((3 : QOmega) ^ m * (3 : QOmega) ^ (m * (m - 1))) *
        (((3 * m).factorial : QOmega) * (m.factorial : QOmega) * (a (2 * m) : QOmega)) := by ring
    _ = (3 : QOmega) ^ (m ^ 2) *
        (((3 * m).factorial : QOmega) * (m.factorial : QOmega) * (a (2 * m) : QOmega)) := by
          rw [<- pow_add, <- hpow]
lemma Ee (m : ℕ) :
    ((2 * m + 1).factorial : ℚ) ^ 2 * (a (2 * m + 2) : ℚ) =
      ((3 * m + 2).factorial : ℚ) * (m.factorial : ℚ) * (a (2 * m + 1) : ℚ) := by
  apply QOmega.ratCast_injective
  push_cast
  have h1 := Cn (2 * m + 1) 1 (Or.inl rfl)
  have h2 := Cn (2 * m + 1) 2 (Or.inr rfl)
  have hmul : (((2 * m + 1).factorial : QOmega) * A6 (A4 (2 * m + 2) 1) (fun _ => 1)) * (((2 * m + 1).factorial : QOmega) * A6 (A4 (2 * m + 2) 2) (fun _ => 1)) =
      ((∏ i : Fin (2 * m + 1), ((A4 (2 * m + 2) 1 (Fin.last (2 * m + 1)) - A4 (2 * m + 1) 1 i : ℕ) : QOmega)) * A6 (A4 (2 * m + 1) 1) (fun _ => 1)) * ((∏ i : Fin (2 * m + 1), ((A4 (2 * m + 2) 2 (Fin.last (2 * m + 1)) - A4 (2 * m + 1) 2 i : ℕ) : QOmega)) * A6 (A4 (2 * m + 1) 2) (fun _ => 1)) := by rw [h1, h2]
  have hnum : (∏ i : Fin (2 * m + 1), ((A4 (2 * m + 2) 1 (Fin.last (2 * m + 1)) - A4 (2 * m + 1) 1 i : ℕ) : QOmega)) * (∏ i : Fin (2 * m + 1), ((A4 (2 * m + 2) 2 (Fin.last (2 * m + 1)) - A4 (2 * m + 1) 2 i : ℕ) : QOmega)) =
      ((3 * m + 2).factorial : QOmega) * (3 : QOmega) ^ m * (m.factorial : QOmega) := by
    have hnat := congrArg (fun k : ℕ => (k : QOmega)) (Ed m)
    simpa [Nat.cast_prod, Nat.cast_mul, Nat.cast_pow] using hnat
  have hpow : (m + 1) * ((m + 1) - 1) = m + m ^ 2 := by simp; ring
  have h3ne : (3 : QOmega) ^ (m + m ^ 2) ≠ 0 := pow_ne_zero _ (by norm_num)
  have hev := Cr (m + 1)
  rw [show 2 * (m + 1) = 2 * m + 2 by omega, hpow] at hev
  apply mul_left_cancel₀ h3ne
  calc (3 : QOmega) ^ (m + m ^ 2) * (((2 * m + 1).factorial : QOmega) ^ 2 * (a (2 * m + 2) : QOmega))
      = ((2 * m + 1).factorial : QOmega) ^ 2 * ((3 : QOmega) ^ (m + m ^ 2) * (a (2 * m + 2) : QOmega)) := by ring
    _ = ((2 * m + 1).factorial : QOmega) ^ 2 *
        (A6 (A4 (2 * m + 2) 1) (fun _ => 1) * A6 (A4 (2 * m + 2) 2) (fun _ => 1)) := by rw [hev]
    _ = (((2 * m + 1).factorial : QOmega) * A6 (A4 (2 * m + 2) 1) (fun _ => 1)) *
        (((2 * m + 1).factorial : QOmega) * A6 (A4 (2 * m + 2) 2) (fun _ => 1)) := by ring
    _ = ((∏ i : Fin (2 * m + 1), ((A4 (2 * m + 2) 1 (Fin.last (2 * m + 1)) - A4 (2 * m + 1) 1 i : ℕ) : QOmega)) *
          A6 (A4 (2 * m + 1) 1) (fun _ => 1)) * ((∏ i : Fin (2 * m + 1), ((A4 (2 * m + 2) 2 (Fin.last (2 * m + 1)) - A4 (2 * m + 1) 2 i : ℕ) : QOmega)) * A6 (A4 (2 * m + 1) 2) (fun _ => 1)) := hmul
    _ = ((∏ i : Fin (2 * m + 1), ((A4 (2 * m + 2) 1 (Fin.last (2 * m + 1)) - A4 (2 * m + 1) 1 i : ℕ) : QOmega)) *
         (∏ i : Fin (2 * m + 1), ((A4 (2 * m + 2) 2 (Fin.last (2 * m + 1)) - A4 (2 * m + 1) 2 i : ℕ) : QOmega))) * (A6 (A4 (2 * m + 1) 1) (fun _ => 1) * A6 (A4 (2 * m + 1) 2) (fun _ => 1)) := by ring
    _ = (((3 * m + 2).factorial : QOmega) * (3 : QOmega) ^ m * (m.factorial : QOmega)) *
        ((3 : QOmega) ^ (m ^ 2) * (a (2 * m + 1) : QOmega)) := by
          rw [hnum, <- Ct]
    _ = ((3 : QOmega) ^ m * (3 : QOmega) ^ (m ^ 2)) *
        (((3 * m + 2).factorial : QOmega) * (m.factorial : QOmega) * (a (2 * m + 1) : QOmega)) := by ring
    _ = (3 : QOmega) ^ (m + m ^ 2) *
        (((3 * m + 2).factorial : QOmega) * (m.factorial : QOmega) * (a (2 * m + 1) : QOmega)) := by
          rw [<- pow_add]
lemma Du (k : ℕ) :
    (Nat.choose (k * 3) k : ℚ) / (Nat.choose (k * 2) k : ℚ) =
      ((3 * k).factorial : ℚ) * (k.factorial : ℚ) / ((2 * k).factorial : ℚ) ^ 2 := by
  have hc3 : (Nat.choose (k * 3) k : ℚ) * ((k.factorial : ℚ) * ((2 * k).factorial : ℚ)) =
      ((3 * k).factorial : ℚ) := by
    have hnat : Nat.choose (k * 3) k * (k.factorial * (2 * k).factorial) = (3 * k).factorial := by
      have h := Nat.choose_mul_factorial_mul_factorial (show k <= k * 3 by omega)
      rw [show k * 3 - k = 2 * k by omega] at h
      rw [<- mul_assoc, h, show k * 3 = 3 * k by omega]
    exact_mod_cast hnat
  have hc2 : (Nat.choose (k * 2) k : ℚ) * ((k.factorial : ℚ) * (k.factorial : ℚ)) =
      ((2 * k).factorial : ℚ) := by
    have hnat : Nat.choose (k * 2) k * (k.factorial * k.factorial) = (2 * k).factorial := by
      have h := Nat.choose_mul_factorial_mul_factorial (show k <= k * 2 by omega)
      rw [show k * 2 - k = k by omega] at h
      rw [<- mul_assoc, h, show k * 2 = 2 * k by omega]
    exact_mod_cast hnat
  have h2k_ne : ((2 * k).factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hk_ne : (k.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hch2_ne : (Nat.choose (k * 2) k : ℚ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.choose_pos (by omega)).ne'
  rw [div_eq_div_iff hch2_ne (pow_ne_zero 2 h2k_ne)]
  have hmul_ne : (k.factorial : ℚ) ^ 2 ≠ 0 := pow_ne_zero 2 hk_ne
  apply mul_right_cancel₀ hmul_ne
  calc (Nat.choose (k * 3) k : ℚ) * ((2 * k).factorial : ℚ) ^ 2 * (k.factorial : ℚ) ^ 2
      = ((Nat.choose (k * 3) k : ℚ) * ((k.factorial : ℚ) * ((2 * k).factorial : ℚ))) * ((2 * k).factorial : ℚ) * (k.factorial : ℚ) := by ring
    _ = ((3 * k).factorial : ℚ) * ((2 * k).factorial : ℚ) * (k.factorial : ℚ) := by rw [hc3]
    _ = ((3 * k).factorial : ℚ) *
        ((Nat.choose (k * 2) k : ℚ) * ((k.factorial : ℚ) * (k.factorial : ℚ))) * (k.factorial : ℚ) := by rw [hc2]
    _ = ((3 * k).factorial : ℚ) * (k.factorial : ℚ) * (Nat.choose (k * 2) k : ℚ) *
        (k.factorial : ℚ) ^ 2 := by ring
theorem htasm_robbins_recurrence :
    ∀ n : ℕ, 1 < n -> (a n : ℚ) =
        (a (n - 1) : ℚ) * (1 + if Even n then (1 : ℚ) / 3 else 0) * (Nat.choose (n / 2 * 3) (n / 2) : ℚ) /
          (Nat.choose (n / 2 * 2) (n / 2) : ℚ) := by
  intro n hn
  rcases Nat.even_or_odd n with hev | hodd
  . rcases hev with ⟨k, rfl⟩
    obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
    have heven : Even (m + 1 + (m + 1)) := ⟨m + 1, rfl⟩
    have hdiv : (m + 1 + (m + 1)) / 2 = m + 1 := by omega
    have hsub : m + 1 + (m + 1) - 1 = 2 * m + 1 := by omega
    have h2m2 : m + 1 + (m + 1) = 2 * m + 2 := by omega
    rw [if_pos heven, hdiv, hsub, h2m2, mul_div_assoc, Du (m + 1)]
    have hrec := Ee m
    have h3f : ((3 * (m + 1)).factorial : ℚ) = (3 * (m + 1) : ℚ) * ((3 * m + 2).factorial : ℚ) := by
      have h : (3 * (m + 1)).factorial = (3 * (m + 1)) * (3 * m + 2).factorial := by
        rw [show 3 * (m + 1) = (3 * m + 2) + 1 by omega, Nat.factorial_succ]
      exact_mod_cast h
    have h1f : ((m + 1).factorial : ℚ) = ((m + 1 : ℕ) : ℚ) * (m.factorial : ℚ) := by
      exact_mod_cast Nat.factorial_succ m
    have h2f : ((2 * (m + 1)).factorial : ℚ) =
        (2 * (m + 1) : ℚ) * ((2 * m + 1).factorial : ℚ) := by
      have h : (2 * (m + 1)).factorial = (2 * (m + 1)) * (2 * m + 1).factorial := by
        rw [show 2 * (m + 1) = (2 * m + 1) + 1 by omega, Nat.factorial_succ]
      exact_mod_cast h
    have hden_ne : ((2 * (m + 1)).factorial : ℚ) ^ 2 ≠ 0 :=
      pow_ne_zero 2 (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _))
    have h2m1_ne : ((2 * m + 1).factorial : ℚ) ^ 2 ≠ 0 :=
      pow_ne_zero 2 (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _))
    have hm1_ne : ((m : ℚ) + 1) ≠ 0 := by positivity
    rw [h3f, h1f, h2f]
    push_cast
    have ha_eq : (a (2 * m + 2) : ℚ) =
        ((3 * m + 2).factorial : ℚ) * (m.factorial : ℚ) * (a (2 * m + 1) : ℚ) /
          ((2 * m + 1).factorial : ℚ) ^ 2 := by
      rw [eq_div_iff h2m1_ne, mul_comm]; exact hrec
    rw [ha_eq]
    field_simp [h2m1_ne, hm1_ne]
    ring
  . rcases hodd with ⟨m, rfl⟩
    have hnot : ¬ Even (2 * m + 1) := by
      intro h; rcases h with ⟨k, hk⟩; omega
    have hdiv : (2 * m + 1) / 2 = m := by omega
    have hsub : 2 * m + 1 - 1 = 2 * m := by omega
    rw [if_neg hnot, hdiv, hsub, add_zero, mul_one, mul_div_assoc, Du m]
    have hrec := Ek m
    have h2m_ne : ((2 * m).factorial : ℚ) ^ 2 ≠ 0 :=
      pow_ne_zero 2 (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _))
    rw [<- mul_div_assoc, eq_div_iff h2m_ne, mul_comm]
    calc ((2 * m).factorial : ℚ) ^ 2 * (a (2 * m + 1) : ℚ)
        = ((3 * m).factorial : ℚ) * (m.factorial : ℚ) * (a (2 * m) : ℚ) := hrec
      _ = (a (2 * m) : ℚ) * (((3 * m).factorial : ℚ) * (m.factorial : ℚ)) := by ring
end OMA.P_oeis_a005158
theorem OMA.solution : type_of% @OMA.S_oeis_a005158.main :=
  OMA.P_oeis_a005158.htasm_robbins_recurrence
