import OMAStatements.S_mo_279793
/- References:
stupid_question_bot, When is the rank 2 free metabelian group of exponent n center free?, 2017. https://mathoverflow.net/questions/279793
Otto Schreier, Die Untergruppen der freien Gruppen, 1927. https://doi.org/10.1007/BF02952517
-/

-- Problem: mo-279793 (statement written in this run, statements/mo-279793.lean)
-- Credit: @julianibarz

open scoped commutatorElement

namespace OMA.MO279793

open OMA.S_mo_279793 (M)

structure Heis (R : Type*) where
  x : R
  y : R
  z : R

lemma Heis.ext' {R : Type*} {a b : Heis R} (hx : a.x = b.x)
    (hy : a.y = b.y) (hz : a.z = b.z) : a = b := by
  cases a
  cases b
  congr

def Heis.mul {R : Type*} [CommRing R] (a b : Heis R) : Heis R :=
  ⟨a.x + b.x, a.y + b.y, a.z + b.z + a.x * b.y⟩

def Heis.one {R : Type*} [CommRing R] : Heis R := ⟨0, 0, 0⟩

def Heis.inv {R : Type*} [CommRing R] (a : Heis R) : Heis R :=
  ⟨-a.x, -a.y, -a.z + a.x * a.y⟩

instance {R : Type*} [CommRing R] : Group (Heis R) where
  mul := Heis.mul
  one := Heis.one
  inv := Heis.inv
  mul_assoc a b c := by
    change Heis.mul (Heis.mul a b) c = Heis.mul a (Heis.mul b c)
    apply Heis.ext' <;> simp only [Heis.mul] <;> ring
  one_mul a := by
    change Heis.mul Heis.one a = a
    apply Heis.ext' <;> simp only [Heis.mul, Heis.one] <;> ring
  mul_one a := by
    change Heis.mul a Heis.one = a
    apply Heis.ext' <;> simp only [Heis.mul, Heis.one] <;> ring
  inv_mul_cancel a := by
    change Heis.mul (Heis.inv a) a = Heis.one
    apply Heis.ext' <;> simp only [Heis.mul, Heis.one, Heis.inv] <;> ring

lemma Heis.mul_x {R : Type*} [CommRing R] (a b : Heis R) :
    (a * b).x = a.x + b.x := rfl

lemma Heis.mul_y {R : Type*} [CommRing R] (a b : Heis R) :
    (a * b).y = a.y + b.y := rfl

lemma Heis.mul_z {R : Type*} [CommRing R] (a b : Heis R) :
    (a * b).z = a.z + b.z + a.x * b.y := rfl

lemma Heis.one_eq {R : Type*} [CommRing R] : (1 : Heis R) = ⟨0, 0, 0⟩ := rfl

def Heis.coords {R : Type*} [CommRing R] : Heis R →* Multiplicative (R × R) where
  toFun a := Multiplicative.ofAdd (a.x, a.y)
  map_one' := rfl
  map_mul' _ _ := rfl

lemma Heis.ker_central {R : Type*} [CommRing R] :
    (Heis.coords (R := R)).ker ≤ Subgroup.center (Heis R) := by
  intro a ha
  have h : (a.x, a.y) = (0, 0) := congrArg Multiplicative.toAdd (MonoidHom.mem_ker.mp ha)
  have hx : a.x = 0 := congrArg Prod.fst h
  have hy : a.y = 0 := congrArg Prod.snd h
  rw [Subgroup.mem_center_iff]
  intro b
  apply Heis.ext' <;> simp only [Heis.mul_x, Heis.mul_y, Heis.mul_z, hx, hy] <;> ring

lemma Heis.comm_central {R : Type*} [CommRing R] :
    commutator (Heis R) ≤ Subgroup.center (Heis R) := by
  refine le_trans (show commutator (Heis R) ≤ (Heis.coords (R := R)).ker from ?_) Heis.ker_central
  apply Subgroup.commutator_le.mpr
  intro a _ b _
  apply MonoidHom.mem_ker.mpr
  rw [map_commutatorElement]
  exact commutatorElement_eq_one_iff_mul_comm.mpr (mul_comm _ _)

lemma Heis.pow_formula {R : Type*} [CommRing R] (a : Heis R) (n : ℕ) :
    a ^ n = ⟨(n : R) * a.x, (n : R) * a.y, (n : R) * a.z + (n.choose 2 : R) * a.x * a.y⟩ := by
  induction n with
  | zero => rw [pow_zero, Heis.one_eq]; exact Heis.ext' (by simp) (by simp) (by simp)
  | succ n ih =>
    rw [pow_succ, ih]
    apply Heis.ext' <;> simp only [Heis.mul_x, Heis.mul_y, Heis.mul_z]
    · push_cast; ring
    · push_cast; ring
    · rw [show (n + 1).choose 2 = n + n.choose 2 by rw [Nat.choose_succ_succ, Nat.choose_one_right]]
      push_cast
      ring

lemma divisor (n : ℕ) (hn : 2 < n) :
    ∃ d : ℕ, d ≠ 1 ∧ d ∣ n ∧ d ∣ n.choose 2 := by
  rw [Nat.choose_two_right]
  by_cases he : 2 ∣ n
  · obtain ⟨k, hk⟩ := he
    refine ⟨k, by omega, ⟨2, by omega⟩, ?_⟩
    have eq : n * (n - 1) = (k * (n - 1)) * 2 := by rw [hk]; ring
    rw [eq, Nat.mul_div_cancel _ (by decide : 0 < 2)]
    exact Nat.dvd_mul_right _ _
  · have he' : 2 ∣ n - 1 := by omega
    exact ⟨n, by omega, dvd_rfl, by rw [Nat.mul_div_assoc _ he']; exact Nat.dvd_mul_right _ _⟩

def rels (n : ℕ) : Subgroup (FreeGroup (Fin 2)) :=
  derivedSeries (FreeGroup (Fin 2)) 2 ⊔
    Subgroup.normalClosure {w ^ n | w : FreeGroup (Fin 2)}

instance (n : ℕ) : (rels n).Normal := by unfold rels; infer_instance

def proj (n : ℕ) : FreeGroup (Fin 2) →* M n := QuotientGroup.mk' (rels n)

lemma proj_surj (n : ℕ) : Function.Surjective (proj n) := QuotientGroup.mk'_surjective (rels n)

lemma exp_all (n : ℕ) (a : M n) : a ^ n = 1 := by
  obtain ⟨w, rfl⟩ := proj_surj n a
  rw [← map_pow]
  exact QuotientGroup.eq_one_iff _ |>.mpr
    ((show Subgroup.normalClosure {u ^ n | u : FreeGroup (Fin 2)} ≤ rels n from le_sup_right)
      (Subgroup.subset_normalClosure ⟨w, rfl⟩))

lemma derived_two (G : Type*) [Group G] :
    derivedSeries G 2 = ⁅commutator G, commutator G⁆ := rfl

def descend {G : Type*} [Group G] (n : ℕ) (a : Fin 2 → G)
    (hc : commutator G ≤ Subgroup.center G) (he : ∀ g : G, g ^ n = 1) : M n →* G :=
  QuotientGroup.lift (rels n) (FreeGroup.lift a) (by
    apply sup_le
    · rw [derived_two]
      apply Subgroup.commutator_le.mpr
      intro w hw u hu
      rw [MonoidHom.mem_ker, map_commutatorElement]
      apply commutatorElement_eq_one_iff_mul_comm.mpr
      have hw' : FreeGroup.lift a w ∈ commutator G := by
        have hm : (commutator (FreeGroup (Fin 2))).map (FreeGroup.lift a) ≤ commutator G := by
          change Subgroup.map _ ⁅(⊤ : Subgroup (FreeGroup (Fin 2))), ⊤⁆ ≤
            ⁅(⊤ : Subgroup G), ⊤⁆
          rw [Subgroup.map_commutator]
          exact Subgroup.commutator_mono le_top le_top
        exact hm ⟨w, hw, rfl⟩
      exact (Subgroup.mem_center_iff.mp (hc hw') _).symm
    · apply Subgroup.normalClosure_le_normal
      rintro _ ⟨w, rfl⟩
      change FreeGroup.lift a (w ^ n) = 1
      rw [map_pow, he])

lemma descend_gen {G : Type*} [Group G] (n : ℕ) (a : Fin 2 → G)
    (hc : commutator G ≤ Subgroup.center G) (he : ∀ g : G, g ^ n = 1) (i : Fin 2) :
    descend n a hc he (proj n (FreeGroup.of i)) = a i := by
  change FreeGroup.lift a (FreeGroup.of i) = a i
  simp

lemma iterate_zero {A : Type*} [Zero A] (f : A → A) (hf : f 0 = 0) (i : ℕ) :
    f^[i] 0 = 0 := by
  induction i with
  | zero => rfl
  | succ i ih => rw [Function.iterate_succ_apply', ih, hf]

lemma iterate_sub {A : Type*} [AddCommGroup A] (f : A →+ A)
    (r : ℕ) (a b : A) : f^[r] (a - b) = f^[r] a - f^[r] b := by
  induction r with
  | zero => rfl
  | succ r ih => simp only [Function.iterate_succ_apply', ih, map_sub]

-- A repeating orbit lets us remove its periodic part without changing the image under h.
lemma periodic_sub {A B : Type*} [AddCommGroup A] [AddCommGroup B] [Finite A]
    (f : A →+ A) (h : A →+ B) (hf : ∀ x, h (f x) = 0) (x : A) :
    ∃ k : ℕ, 0 < k ∧ ∃ i : ℕ, f^[i] (x - f^[k] x) = 0 ∧ h (x - f^[k] x) = h x := by
  have step (i j : ℕ) (hij : i < j) (he : f^[i] x = f^[j] x) :
      ∃ k : ℕ, 0 < k ∧ ∃ i : ℕ, f^[i] (x - f^[k] x) = 0 ∧ h (x - f^[k] x) = h x := by
    let k := j - i
    have hj : i + k = j := by omega
    have hk : 0 < k := by omega
    have hfk : h (f^[k] x) = 0 := by
      obtain ⟨r, hr⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hk)
      rw [hr, Function.iterate_succ_apply']
      exact hf _
    refine ⟨k, hk, i, ?_, by rw [map_sub, hfk, sub_zero]⟩
    rw [iterate_sub, ← Function.iterate_add_apply, hj, he, sub_self]
  obtain ⟨i,j,hne,he⟩ := Finite.exists_ne_map_eq_of_infinite (fun i : ℕ => f^[i] x)
  rcases lt_or_gt_of_ne hne with hlt | hlt
  · exact step i j hlt he
  · exact step j i hlt he.symm

lemma common_fixed {A B : Type*} [AddCommGroup A] [AddCommGroup B] [Finite A]
    (f g : A →+ A) (h : A →+ B) (hc : Function.Commute f g)
    (hf : ∀ x, h (f x) = 0) (hg : ∀ x, h (g x) = 0) {x : A} (hx : h x ≠ 0) :
    ∃ z : A, z ≠ 0 ∧ f z = 0 ∧ g z = 0 := by
  by_contra! hn
  have vanish_g (j : ℕ) (z : A) (hz : f z = 0) (hj : g^[j] z = 0) : z = 0 := by
    induction j generalizing z with
    | zero => exact hj
    | succ j ih =>
      have hgz : g z = 0 := ih _ (by rw [hc z, hz, map_zero])
        (by rwa [← Function.iterate_succ_apply])
      by_contra hne
      exact hn z hne hz hgz
  have vanish (i j : ℕ) (z : A) (hi : f^[i] z = 0) (hj : g^[j] z = 0) : z = 0 := by
    induction i generalizing z with
    | zero => exact hi
    | succ i ih =>
      have hz : f z = 0 := ih _ (by rwa [← Function.iterate_succ_apply])
        (by rw [← (hc.iterate_right j z), hj, map_zero])
      exact vanish_g j z hz hj
  obtain ⟨k, _, i, hi, hi'⟩ := periodic_sub f h hf x
  let y := x - f^[k] x
  obtain ⟨l, _, j, hj, hj'⟩ := periodic_sub g h hg y
  have hz : y - g^[l] y = 0 := vanish i j _ (by
    rw [iterate_sub, (hc.iterate_right l |>.iterate_left i) y, show f^[i] y = 0 from hi,
      iterate_zero g (map_zero g), sub_zero]) hj
  apply hx
  calc
    h x = h y := hi'.symm
    _ = h (y - g^[l] y) := hj'.symm
    _ = 0 := by rw [hz, map_zero]

lemma derived_map {G H : Type*} [Group G] [Group H] (f : G →* H)
    (hf : Function.Surjective f) : (commutator G).map f = commutator H := by
  change Subgroup.map f ⁅(⊤ : Subgroup G), ⊤⁆ = ⁅(⊤ : Subgroup H), ⊤⁆
  rw [Subgroup.map_commutator, Subgroup.map_top_of_surjective f hf]

lemma derived_abelian (n : ℕ) {a b : M n}
    (ha : a ∈ commutator (M n)) (hb : b ∈ commutator (M n)) : a * b = b * a := by
  have hmap := derived_map (proj n) (proj_surj n)
  rw [← hmap] at ha hb
  obtain ⟨a, ha, rfl⟩ := ha
  obtain ⟨b, hb, rfl⟩ := hb
  apply commutatorElement_eq_one_iff_mul_comm.mp
  rw [← map_commutatorElement]
  apply (QuotientGroup.eq_one_iff (N := rels n) _).mpr
  have hab : ⁅a,b⁆ ∈ ⁅commutator (FreeGroup (Fin 2)), commutator (FreeGroup (Fin 2))⁆ :=
    Subgroup.commutator_mem_commutator ha hb
  exact (show derivedSeries (FreeGroup (Fin 2)) 2 ≤ rels n from le_sup_left)
    (by rw [derived_two]; exact hab)

abbrev derivedCommGroup (n : ℕ) : CommGroup (commutator (M n)) where
  toGroup := (commutator (M n)).toGroup
  mul_comm a b := Subtype.ext (derived_abelian n a.property b.property)

lemma finite_derived (n : ℕ) (hn : 0 < n) : Finite (commutator (M n)) := by
  let := derivedCommGroup n
  have : Group.FG (FreeGroup (Fin 2)) := Group.fg_iff.mpr
    ⟨Set.range FreeGroup.of, FreeGroup.closure_range_of _, Set.finite_range _⟩
  have : Group.FG (M n) := Group.fg_of_surjective (proj_surj n)
  have ha : Function.Surjective (Abelianization.of (G := M n)) :=
    QuotientGroup.mk'_surjective (commutator (M n))
  have : Group.FG (Abelianization (M n)) := Group.fg_of_surjective ha
  have : Finite (Abelianization (M n)) := CommGroup.finite_of_fg_isMulTorsion _ (by
    intro u
    obtain ⟨a, rfl⟩ := ha u
    exact isOfFinOrder_iff_pow_eq_one.mpr ⟨n, hn, by rw [← map_pow, exp_all, map_one]⟩)
  have : Finite (M n ⧸ commutator (M n)) := ‹Finite (Abelianization (M n))›
  have : (commutator (M n)).FiniteIndex := Subgroup.finiteIndex_of_finite_quotient
  have : Group.FG (commutator (M n)) := Subgroup.fg_of_index_ne_zero _
  exact CommGroup.finite_of_fg_isMulTorsion _ (fun a => isOfFinOrder_iff_pow_eq_one.mpr
    ⟨n, hn, Subtype.ext (exp_all n a.val)⟩)

def conjugating {G : Type*} [Group G] (a : G) : commutator G →* commutator G :=
  MonoidHom.codRestrict ((MulAut.conj a).toMonoidHom.comp (commutator G).subtype)
    (commutator G) (fun z => (inferInstance : (commutator G).Normal).conj_mem _ z.property a)

lemma conj_comm {G : Type*} [Group G]
    (hc : ∀ a b : commutator G, a.val * b.val = b.val * a.val) (a b : G) :
    Function.Commute (conjugating a) (conjugating b) := by
  intro z
  apply Subtype.ext
  change a * (b * z.val * b⁻¹) * a⁻¹ = b * (a * z.val * a⁻¹) * b⁻¹
  have hd : ⁅a,b⁆ ∈ commutator G :=
    Subgroup.commutator_mem_commutator (Subgroup.mem_top a) (Subgroup.mem_top b)
  have he := hc ⟨⁅a,b⁆, hd⟩ (conjugating (b * a) z)
  change ⁅a,b⁆ * (b * a * z.val * (b * a)⁻¹) =
    (b * a * z.val * (b * a)⁻¹) * ⁅a,b⁆ at he
  calc
    _ = ⁅a,b⁆ * (b * a * z.val * (b * a)⁻¹) * ⁅a,b⁆⁻¹ := by
      simp only [commutatorElement_def]
      group
    _ = _ := by rw [he]; group

lemma center_gen (n : ℕ) (z : M n)
    (h : ∀ i : Fin 2, proj n (FreeGroup.of i) * z = z * proj n (FreeGroup.of i)) :
    z ∈ Subgroup.center (M n) := by
  rw [Subgroup.mem_center_iff]
  intro a
  obtain ⟨w, rfl⟩ := proj_surj n a
  change Commute (proj n w) z
  induction w using FreeGroup.induction_on with
  | C1 => rw [map_one]; exact Commute.one_left _
  | of i => exact h i
  | inv_of i hi => rw [map_inv]; exact hi.inv_left
  | mul a b ha hb => rw [map_mul]; exact ha.mul_left hb

lemma central_from_hom (n : ℕ) (hn : 0 < n) {H : Type*} [Group H]
    (φ : M n →* H) (hc : commutator H ≤ Subgroup.center H)
    (hne : ∃ c ∈ commutator (M n), φ c ≠ 1) :
    Subgroup.center (M n) ≠ ⊥ := by
  classical
  let D := commutator (M n)
  let Z := Subgroup.center H
  let : CommGroup D := derivedCommGroup n
  let : CommGroup Z := {
    toGroup := Z.toGroup
    mul_comm := fun a b => Subtype.ext (Subgroup.mem_center_iff.mp b.property a.val) }
  have : Finite D := finite_derived n hn
  let τ (i : Fin 2) : Additive D →+ Additive D :=
    MonoidHom.toAdditive (conjugating (proj n (FreeGroup.of i)))
  let δ (i : Fin 2) : Additive D →+ Additive D := τ i - AddMonoidHom.id (Additive D)
  let φD : D →* Z := MonoidHom.codRestrict (φ.comp D.subtype) Z (by
    intro z
    apply hc
    have hm : Subgroup.map φ D ≤ commutator H := by
      change Subgroup.map φ ⁅(⊤ : Subgroup (M n)), ⊤⁆ ≤ ⁅(⊤ : Subgroup H), ⊤⁆
      rw [Subgroup.map_commutator]
      exact Subgroup.commutator_mono le_top le_top
    exact hm ⟨z.val, z.property, rfl⟩)
  let h : Additive D →+ Additive Z := MonoidHom.toAdditive φD
  have hcτ : Function.Commute (τ 0) (τ 1) := by
    exact conj_comm (fun a b => derived_abelian n a.property b.property) _ _
  have hτ (i : Fin 2) (z : Additive D) : h (δ i z) = 0 := by
    have h' : h (τ i z) = h z := by
      apply Subtype.ext
      change φ (proj n (FreeGroup.of i) * z.toMul.val * (proj n (FreeGroup.of i))⁻¹) = φ z.toMul.val
      have hz := Subgroup.mem_center_iff.mp ((φD z.toMul).property) (φ (proj n (FreeGroup.of i)))
      change φ (proj n (FreeGroup.of i)) * φ z.toMul.val =
        φ z.toMul.val * φ (proj n (FreeGroup.of i)) at hz
      rw [map_mul, map_mul, map_inv, hz]
      group
    change h (τ i z - z) = 0
    rw [map_sub, h', sub_self]
  have hcomm : Function.Commute (δ 0) (δ 1) := by
    intro z
    change τ 0 (τ 1 z - z) - (τ 1 z - z) = τ 1 (τ 0 z - z) - (τ 0 z - z)
    rw [map_sub, map_sub, hcτ z]
    abel
  obtain ⟨c, hcd, hcne⟩ := hne
  have hx : h (⟨c, hcd⟩ : Additive D) ≠ 0 := fun he =>
    hcne (congrArg (fun u : Additive Z => u.toMul.val) he)
  obtain ⟨z, hzne, hz0, hz1⟩ :=
    common_fixed (A := Additive D) (B := Additive Z) (δ 0) (δ 1) h hcomm (hτ 0) (hτ 1) (x := ⟨c, hcd⟩) hx
  have hzfix : ∀ i : Fin 2, τ i z = z := by
    rw [Fin.forall_fin_two]
    exact ⟨sub_eq_zero.mp hz0, sub_eq_zero.mp hz1⟩
  have hzmem : z.toMul.val ∈ Subgroup.center (M n) := center_gen n z.toMul.val (fun i => by
    have hz' := congrArg (fun u : Additive D => u.toMul.val) (hzfix i)
    change proj n (FreeGroup.of i) * z.toMul.val * (proj n (FreeGroup.of i))⁻¹ = z.toMul.val at hz'
    calc
      _ = (proj n (FreeGroup.of i) * z.toMul.val * (proj n (FreeGroup.of i))⁻¹) *
        proj n (FreeGroup.of i) := by group
      _ = _ := by rw [hz'])
  intro he
  rw [he] at hzmem
  exact hzne (Subtype.ext (Subgroup.mem_bot.mp hzmem))

-- In the Heisenberg image the two generator images have a nontrivial commutator.
lemma heis_detect (n : ℕ) (hn : 2 < n) :
    Subgroup.center (M n) ≠ ⊥ := by
  obtain ⟨d, hd, hdn, hdb⟩ := divisor n hn
  have he (g : Heis (ZMod d)) : g ^ n = 1 := by
    rw [Heis.pow_formula, Heis.one_eq, (ZMod.natCast_eq_zero_iff n d).2 hdn,
      (ZMod.natCast_eq_zero_iff (n.choose 2) d).2 hdb]
    simp
  let a : Heis (ZMod d) := ⟨1, 0, 0⟩
  let b : Heis (ZMod d) := ⟨0, 1, 0⟩
  let gen (i : Fin 2) := if i = 0 then a else b
  let φ := descend n gen Heis.comm_central he
  apply central_from_hom n (by omega) φ Heis.comm_central
  let x := proj n (FreeGroup.of 0)
  let y := proj n (FreeGroup.of 1)
  refine ⟨⁅x,y⁆, Subgroup.commutator_mem_commutator (Subgroup.mem_top x) (Subgroup.mem_top y), ?_⟩
  have hx : φ x = a := by
    change descend n gen Heis.comm_central he (proj n (FreeGroup.of 0)) = a
    rw [descend_gen]
    simp [gen]
  have hy : φ y = b := by
    change descend n gen Heis.comm_central he (proj n (FreeGroup.of 1)) = b
    rw [descend_gen]
    simp [gen]
  rw [map_commutatorElement, hx, hy]
  intro h
  have hab := commutatorElement_eq_one_iff_mul_comm.mp h
  have h0 := congrArg Heis.z hab
  apply hd
  apply ZMod.one_eq_zero_iff.mp
  simpa [Heis.mul_z, a, b] using h0

lemma center_two : Subgroup.center (M 2) ≠ ⊥ := by
  have selfinv (a : M 2) : a⁻¹ = a := by
    have h : a * a = 1 := by simpa [pow_two] using exp_all 2 a
    calc
      a⁻¹ = a⁻¹ * (a * a) := by rw [h, mul_one]
      _ = a := by group
  have hab (a b : M 2) : a * b = b * a := by
    rw [← selfinv (a * b), mul_inv_rev, selfinv a, selfinv b]
  let φ := descend 2 (fun _ => Multiplicative.ofAdd (1 : ZMod 2))
    (by intro u _; rw [Subgroup.mem_center_iff]; exact fun v => mul_comm v u)
    (by
      intro u
      change 2 • Multiplicative.toAdd u = (0 : ZMod 2)
      rw [nsmul_eq_mul, ZMod.natCast_self 2, zero_mul])
  let x := proj 2 (FreeGroup.of 0)
  have hx : φ x = Multiplicative.ofAdd (1 : ZMod 2) :=
    descend_gen 2 _ _ _ 0
  have hc : x ∈ Subgroup.center (M 2) := Subgroup.mem_center_iff.mpr (fun a => hab a x)
  intro he
  rw [he] at hc
  have h1 : φ x = 1 := by rw [Subgroup.mem_bot.mp hc, map_one]
  have hzero := congrArg Multiplicative.toAdd (hx.symm.trans h1)
  exact (by decide : (2 : ℕ) ≠ 1) (ZMod.one_eq_zero_iff.mp hzero)

end OMA.MO279793

theorem OMA.solution : type_of% @OMA.S_mo_279793.main := by
  intro n hn
  constructor
  · intro h
    by_contra hn'
    by_cases ht : n = 2
    · subst n
      exact OMA.MO279793.center_two h
    · exact OMA.MO279793.heis_detect n (by omega) h
  · rintro rfl
    apply eq_bot_iff.mpr
    intro a _
    simpa only [Subgroup.mem_bot, pow_one] using OMA.MO279793.exp_all 1 a
