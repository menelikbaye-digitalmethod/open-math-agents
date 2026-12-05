import OMAReductions.R_mse_3925067_R1

-- Reduction mse-3925067.R1.H2.R1 of step mse-3925067.R1.H2
-- Credit: @ordinarybob

namespace OMA.R_mse_3925067_R1_H2_R1

private theorem primeInTorsion {G : Type} [Group G] {x : G} (hne : x ≠ 1)
    (hfin : IsOfFinOrder x) : ∃ (p : ℕ) (t : G), p.Prime ∧ orderOf t = p := by
  obtain ⟨p, hp, hd⟩ := Nat.exists_prime_and_dvd (mt orderOf_eq_one_iff.mp hne)
  exact ⟨p, x ^ (orderOf x / p), hp, orderOf_pow_orderOf_div hfin.orderOf_pos.ne' hd⟩

private theorem additiveDualOne (F : Type) [Field F] (V : Type) [AddCommGroup V] [Module F V]
    {v : V} (hv : v ≠ 0) : ∃ f : V →+ F, f v = 1 := by
  obtain ⟨dual, hdual⟩ := Module.Projective.exists_dual_eq_one F hv
  exact ⟨dual.toAddMonoidHom, hdual⟩

private theorem characterOfNonsurj (G : Type) [Group G] (p : ℕ) [Fact p.Prime]
    (hn : ¬ Function.Surjective (fun x : Abelianization G => x ^ p)) :
    ∃ (χ : G →* Multiplicative (ZMod p)) (x : G), χ x = Multiplicative.ofAdd 1 := by
  classical
  let A := Additive (Abelianization G)
  let multiples := (nsmulAddMonoidHom (α := A) p).range
  let projection := QuotientAddGroup.mk' multiples
  let inst : Module (ZMod p) (A ⧸ multiples) := QuotientAddGroup.zmodModule (n := p) (fun x => ⟨x, rfl⟩)
  obtain ⟨value, hvalue⟩ := not_forall.mp hn
  have hnonzero : projection (Additive.ofMul value) ≠ 0 := by
    intro hz
    obtain ⟨y, hy⟩ := (QuotientAddGroup.eq_zero_iff _).mp hz
    exact hvalue ⟨Additive.toMul y, congrArg Additive.toMul hy⟩
  obtain ⟨dual, hdual⟩ := @additiveDualOne (ZMod p) _ (A ⧸ multiples) _ inst _ hnonzero
  let character : G →* Multiplicative (ZMod p) :=
    { toFun := fun x => Multiplicative.ofAdd (dual (projection (Additive.ofMul (Abelianization.of x))))
      map_one' := by simp
      map_mul' := by intro x y; simp }
  have hsurj : Function.Surjective (Abelianization.of : G →* Abelianization G) :=
    QuotientGroup.mk_surjective (s := commutator G)
  obtain ⟨x, rfl⟩ := hsurj value
  exact ⟨character, x, congrArg Multiplicative.ofAdd hdual⟩

private theorem cyclicExponent {p : ℕ} [Fact p.Prime] (c : Multiplicative (ZMod p)) :
    (Multiplicative.ofAdd (1 : ZMod p)) ^ (Multiplicative.toAdd c).val = c := by
  apply Multiplicative.toAdd.injective
  simp [toAdd_pow, nsmul_eq_mul]

private theorem centralCyclicMap {G : Type} [Group G] {p : ℕ} [hprime : Fact p.Prime]
    {t : G} (ho : orderOf t = p) (hc : ∀ x : G, t * x = x * t) :
    ∃ sectionMap : Multiplicative (ZMod p) →* G,
      sectionMap (Multiplicative.ofAdd 1) = t ∧ ∀ c x, sectionMap c * x = x * sectionMap c := by
  let sectionMap : Multiplicative (ZMod p) →* G :=
    { toFun := fun c => t ^ (Multiplicative.toAdd c).val
      map_one' := by simp
      map_mul' := by
        intro a b
        rw [toAdd_mul, ZMod.val_add, ← pow_add]
        simpa only [ho] using pow_mod_orderOf t ((Multiplicative.toAdd a).val + (Multiplicative.toAdd b).val) }
  refine ⟨sectionMap, ?_, fun c x => (Commute.pow_left (hc x) _).eq⟩
  change t ^ (1 : ZMod p).val = t
  rw [ZMod.val_one'' hprime.out.ne_one, pow_one]

private theorem centralShear {G : Type} [Group G]
    (realAut : MulAut G ≃* Multiplicative ℝ) (tau : G →* G)
    (central : ∀ x y, tau x * y = y * tau x) (squareZero : ∀ x, tau (tau x) = 1)
    (n : ℕ) (npos : 0 < n) (exponent : ∀ x, (tau x) ^ n = 1) : ∀ x, tau x = 1 := by
  let shear : MulAut G :=
    { toFun := fun x => x * tau x
      invFun := fun x => x * (tau x)⁻¹
      left_inv := by intro x; simp [squareZero]
      right_inv := by intro x; simp [squareZero]
      map_mul' := by
        intro x y
        simp only [map_mul, mul_assoc]
        rw [← mul_assoc y, ← central x y, mul_assoc] }
  have iter (k : ℕ) (x : G) : (shear ^ k) x = x * (tau x) ^ k := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ', MulAut.mul_apply, ih]
      change (x * (tau x) ^ k) * tau (x * (tau x) ^ k) = x * (tau x) ^ (k + 1)
      simp [squareZero, pow_succ, mul_assoc]
  have hs : shear ^ n = 1 := MulEquiv.ext fun x => by rw [iter, exponent, mul_one, MulAut.one_apply]
  have he := OMA.R_mse_3925067_R1.aut_torsionfree realAut shear n npos hs
  intro x
  have hx := congrArg (fun f : MulAut G => f x) he
  change x * tau x = x at hx
  exact mul_left_cancel (hx.trans (mul_one x).symm)

private theorem characterNonzeroOnTorsion {G : Type} [Group G] {p : ℕ} [hp : Fact p.Prime]
    (realAut : MulAut G ≃* Multiplicative ℝ) {t : G} (ho : orderOf t = p)
    (hc : ∀ x : G, t * x = x * t) (χ : G →* Multiplicative (ZMod p)) {x : G}
    (hx : χ x = Multiplicative.ofAdd 1) : χ t ≠ 1 := by
  intro hzero
  obtain ⟨sectionMap, hgen, hcent⟩ := centralCyclicMap ho hc
  let tau := sectionMap.comp χ
  have hin (c : Multiplicative (ZMod p)) : χ (sectionMap c) = 1 := by
    rw [← cyclicExponent c, map_pow, map_pow, hgen, hzero, one_pow]
  have hex (c : Multiplicative (ZMod p)) : sectionMap c ^ p = 1 := by
    have ht : t ^ p = 1 := ho ▸ pow_orderOf_eq_one t
    rw [← cyclicExponent c, map_pow, hgen, pow_right_comm, ht, one_pow]
  have hall := centralShear realAut tau (fun a b => hcent (χ a) b)
    (fun a => by change sectionMap (χ (sectionMap (χ a))) = 1; rw [hin, map_one])
    p hp.out.pos (fun a => hex (χ a))
  have ht := hall x
  change sectionMap (χ x) = 1 at ht
  rw [hx, hgen] at ht
  exact hp.out.ne_one (ho.symm.trans (orderOf_eq_one_iff.mpr ht))

private theorem splitAtPrime {G : Type} [Group G] {p : ℕ} [Fact p.Prime]
    (realAut : MulAut G ≃* Multiplicative ℝ) {t : G} (ho : orderOf t = p)
    (hc : ∀ x : G, t * x = x * t) (hn : ¬ Function.Surjective (fun x : Abelianization G => x ^ p)) :
    ∃ π : G →* Multiplicative (ZMod p), π t = Multiplicative.ofAdd 1 ∧
      Nonempty ((π.ker × Multiplicative (ZMod p)) ≃* G) := by
  obtain ⟨χ, x, hx⟩ := characterOfNonsurj G p hn
  have hnχ : Multiplicative.toAdd (χ t) ≠ 0 := characterNonzeroOnTorsion realAut ho hc χ hx
  let π : G →* Multiplicative (ZMod p) :=
    { toFun := fun a => Multiplicative.ofAdd ((Multiplicative.toAdd (χ t))⁻¹ * Multiplicative.toAdd (χ a))
      map_one' := by simp
      map_mul' := by intro a b; simp [mul_add] }
  have hπ : π t = Multiplicative.ofAdd 1 := inv_mul_cancel₀ hnχ
  obtain ⟨sectionMap, hgen, hcent⟩ := centralCyclicMap ho hc
  have hsec (c : Multiplicative (ZMod p)) : π (sectionMap c) = c := by
    calc π (sectionMap c) = π (sectionMap ((Multiplicative.ofAdd (1 : ZMod p)) ^ (Multiplicative.toAdd c).val)) := by rw [cyclicExponent]
      _ = c := by rw [map_pow, map_pow, hgen, hπ, cyclicExponent]
  refine ⟨π, hπ, ⟨{
    toFun := fun pair => (pair.1 : G) * sectionMap pair.2
    invFun := fun a => (⟨a * (sectionMap (π a))⁻¹, by simp [hsec]⟩, π a)
    left_inv := ?_
    right_inv := ?_
    map_mul' := ?_ }⟩⟩
  · rintro ⟨k, c⟩
    have hk : π (k : G) = 1 := k.property
    apply Prod.ext
    · apply Subtype.ext
      change ((k : G) * sectionMap c) * (sectionMap (π ((k : G) * sectionMap c)))⁻¹ = k
      simp [hk, hsec]
    · change π ((k : G) * sectionMap c) = c
      simp [hk, hsec]
  · intro a
    change a * (sectionMap (π a))⁻¹ * sectionMap (π a) = a
    simp
  · rintro ⟨k, c⟩ ⟨l, d⟩
    change ((k : G) * l) * sectionMap (c * d) = ((k : G) * sectionMap c) * ((l : G) * sectionMap d)
    rw [map_mul, mul_assoc (k : G) (l : G), ← mul_assoc (l : G) (sectionMap c),
      ← hcent c (l : G), mul_assoc (sectionMap c), mul_assoc (k : G)]

private theorem productPrimeTwo {K : Type} [Group K] {p : ℕ} [hp : Fact p.Prime]
    (realAut : MulAut (K × Multiplicative (ZMod p)) ≃* Multiplicative ℝ) : p = 2 := by
  let C := Multiplicative (ZMod p)
  let flip : MulAut C :=
    { toFun := fun x => x⁻¹, invFun := fun x => x⁻¹, left_inv := inv_inv, right_inv := inv_inv
      map_mul' := by intro x y; simp [mul_comm] }
  let involution := (MulEquiv.refl K).prodCongr flip
  have square : involution ^ 2 = (1 : MulAut (K × C)) := by
    apply MulEquiv.ext
    rintro ⟨k,c⟩
    change (involution ^ 2) (k,c) = (k,c)
    rw [pow_two, MulAut.mul_apply]
    change (k, (c⁻¹)⁻¹) = (k,c)
    rw [inv_inv]
  have he := OMA.R_mse_3925067_R1.aut_torsionfree realAut involution 2 (by decide) square
  have hneg : -(1 : ZMod p) = 1 := congrArg (fun f : MulAut (K × C) =>
    Multiplicative.toAdd (f (1, Multiplicative.ofAdd 1)).2) he
  have hz : (2 : ZMod p) = 0 := calc
    (2 : ZMod p) = 1 + 1 := by norm_num
    _ = -1 + 1 := congrArg (fun a : ZMod p => a + 1) hneg.symm
    _ = 0 := neg_add_cancel _
  exact ((Nat.dvd_prime Nat.prime_two).mp ((ZMod.natCast_eq_zero_iff 2 p).mp hz)).resolve_left hp.out.ne_one

private theorem complementDivisible {K : Type} [Group K]
    (realAut : MulAut (K × Multiplicative (ZMod 2)) ≃* Multiplicative ℝ) :
    Function.Surjective (fun k : Abelianization K => k ^ 2) := by
  classical
  by_contra hnot
  obtain ⟨χ, k, hk⟩ := characterOfNonsurj K 2 hnot
  let C := Multiplicative (ZMod 2)
  let gen : C := Multiplicative.ofAdd 1
  let t : K × C := (1, gen)
  have hex : ∀ c : C, c ^ 2 = 1 := by decide
  have hgen : gen ≠ 1 := by decide
  have ho : orderOf t = 2 := orderOf_eq_prime_iff.mpr ⟨by
    change ((1 : K),gen) ^ 2 = 1
    exact Prod.ext (one_pow 2) (hex gen), fun he => hgen (congrArg Prod.snd he)⟩
  have hc (pair : K × C) : t * pair = pair * t := by
    exact Prod.ext ((one_mul pair.1).trans (mul_one pair.1).symm) (mul_comm gen pair.2)
  let projection := χ.comp (MonoidHom.fst K C)
  have hn := characterNonzeroOnTorsion realAut ho hc projection (x := (k,1)) hk
  exact hn (map_one χ)

private theorem complementAut {K : Type} [Group K]
    (htf : ∀ k : K, IsOfFinOrder k → k = 1)
    (hd : Function.Surjective (fun k : Abelianization K => k ^ 2)) :
    Nonempty (MulAut K ≃* MulAut (K × Multiplicative (ZMod 2))) := by
  classical
  let C := Multiplicative (ZMod 2)
  let gen : C := Multiplicative.ofAdd 1
  have hex : ∀ c : C, c ^ 2 = 1 := by decide
  have halts : ∀ c : C, c = 1 ∨ c = gen := by decide
  have hgen : gen ≠ 1 := by decide
  have trivialChar (χ : K →* C) (k : K) : χ k = 1 := by
    obtain ⟨a, ha⟩ := hd (Abelianization.of k)
    have h := congrArg (Abelianization.lift χ) ha
    rw [map_pow, Abelianization.lift_apply_of, hex] at h
    exact h.symm
  have leftFactor (f : MulAut (K × C)) (k : K) : f (k,1) = ((f (k,1)).1,1) := by
    refine Prod.ext ?_ ?_
    · rfl
    · exact trivialChar (((MonoidHom.snd K C).comp f.toMonoidHom).comp (MonoidHom.inl K C)) k
  have rightFactor (f : MulAut (K × C)) (c : C) : f (1,c) = (1,c) := by
    rcases halts c with rfl | rfl
    · exact map_one f
    · have hs : (f (1,gen)) ^ 2 = 1 := by
        rw [← map_pow]; exact (congrArg f (Prod.ext (one_pow 2) (hex gen))).trans (map_one f)
      have hk : (f (1,gen)).1 = 1 := htf _ (isOfFinOrder_iff_pow_eq_one.mpr
        ⟨2, by decide, congrArg Prod.fst hs⟩)
      apply Prod.ext hk
      apply (halts (f (1,gen)).2).resolve_left
      intro hz
      have h : f (1,gen) = f 1 := (Prod.ext hk hz).trans (map_one f).symm
      exact hgen (congrArg Prod.snd (f.injective h))
  let embed : MulAut K →* MulAut (K × C) :=
    { toFun := fun f => f.prodCongr (MulEquiv.refl C), map_one' := rfl, map_mul' := fun _ _ => rfl }
  refine ⟨MulEquiv.ofBijective embed ⟨?_, ?_⟩⟩
  · intro f g h
    exact MulEquiv.ext fun k => congrArg (fun a : MulAut (K × C) => (a (k,1)).1) h
  · intro f
    let restrict : MulAut K :=
      { toFun := fun k => (f (k,1)).1
        invFun := fun k => (f.symm (k,1)).1
        left_inv := fun k => by
          change (f.symm ((f (k,1)).1,1)).1 = k
          rw [← leftFactor f k, f.symm_apply_apply]
        right_inv := fun k => by
          change (f ((f.symm (k,1)).1,1)).1 = k
          rw [← leftFactor f.symm k, f.apply_symm_apply]
        map_mul' := fun k l => by simpa using congrArg Prod.fst (f.map_mul (k,1) (l,1)) }
    refine ⟨restrict, MulEquiv.ext ?_⟩
    rintro ⟨k,c⟩
    change ((f (k,1)).1,c) = f (k,c)
    calc ((f (k,1)).1,c) = f (k,1) * f (1,c) := by rw [leftFactor f k, rightFactor]; simp
      _ = f (k,c) := by rw [← map_mul]; simp

def H1 : Prop := ∀ (G : Type) [Group G] (p : ℕ), p.Prime →
  (∃ t : G, orderOf t = p) → Function.Surjective (fun x : Abelianization G => x ^ p) →
  ¬ OMA.S_mse_3925067.AutIsReal G

def H2 : Prop := ∀ (K : Type) [Group K], (∀ x : K, IsOfFinOrder x → x = 1) →
  Function.Surjective (fun x : Abelianization K => x ^ 2) → ¬ OMA.S_mse_3925067.AutIsReal K

theorem main : H1 → H2 → OMA.R_mse_3925067_R1.H2 := by
  classical
  intro divisibleCase complementCase G _ _ _ closed torsion realIsomorphism
  obtain ⟨realAut⟩ := realIsomorphism
  have central {p : ℕ} {t : G} (hp : p.Prime) (ho : orderOf t = p) : ∀ a, t * a = a * t :=
    closed t p hp.pos (fun a => by rw [← ho, pow_orderOf_eq_one, one_mul, mul_one])
  have onlyTwo {p : ℕ} {t : G} (hp : p.Prime) (ho : orderOf t = p) : p = 2 := by
    let _ : Fact p.Prime := ⟨hp⟩
    by_cases hd : Function.Surjective (fun x : Abelianization G => x ^ p)
    · exact False.elim (divisibleCase G p hp ⟨t,ho⟩ hd ⟨realAut⟩)
    · obtain ⟨π, _, ⟨split⟩⟩ := splitAtPrime realAut ho (central hp ho) hd
      exact productPrimeTwo ((MulAut.congr split).trans realAut)
  obtain ⟨x,hx,n,hn,hpow⟩ := torsion
  obtain ⟨p,t,hp,ho⟩ := primeInTorsion hx (isOfFinOrder_iff_pow_eq_one.mpr ⟨n,hn,hpow⟩)
  have ht2 := ho.trans (onlyTwo hp ho)
  by_cases hd : Function.Surjective (fun a : Abelianization G => a ^ 2)
  · exact divisibleCase G 2 Nat.prime_two ⟨t,ht2⟩ hd ⟨realAut⟩
  · obtain ⟨π,hπ,⟨split⟩⟩ := splitAtPrime realAut ht2 (central Nat.prime_two ht2) hd
    have htf (y : π.ker) (hy : IsOfFinOrder y) : y = 1 := by
      by_contra hne
      obtain ⟨q,z,hq,hoz⟩ := primeInTorsion hne hy
      have horder : orderOf (z : G) = q := (Subgroup.orderOf_coe z).trans hoz
      have horder2 := horder.trans (onlyTwo hq horder)
      exact characterNonzeroOnTorsion realAut horder2 (central Nat.prime_two horder2) π hπ z.property
    let productReal := (MulAut.congr split).trans realAut
    have hdK := complementDivisible productReal
    obtain ⟨factorAut⟩ := complementAut htf hdK
    exact complementCase π.ker htf hdK ⟨factorAut.trans productReal⟩

end OMA.R_mse_3925067_R1_H2_R1
