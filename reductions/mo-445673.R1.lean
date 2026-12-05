import OMAStatements.S_mo_445673
import Mathlib

/-!
# Finite-field factorization criteria for the symmetric Pascal matrix

The source asks whether its characteristic polynomial, with a factor X removed
when singular, is irreducible and has full symmetric Galois group. H1 and H2
ask for witnesses over finite fields, without computing a splitting field.
The proof formalizes Dedekind's theorem for every monic integer polynomial
with a squarefree factorization modulo a prime. It uses arithmetic Frobenius on the
ring of integers of the splitting field. Reduction identifies its roots with the
residue roots, and the Frobenius orbits have the degrees of the modular factors.
Lean's cycleType omits fixed points. See J. S. Milne, Fields and Galois Theory,
Theorem 4.28, https://www.jmilne.org/math/CourseNotes/FT.pdf#page=55.

For example, n = 51 has degree 52. The degrees at primes 11, 13, 23 are
[5,7,40], [1,4,22,25], [1,13,38], excluding every proper rational factor
degree up to 26. Prime 37 gives [1,3,7,10,31] and 43 gives [1,2,49].
The numerical illustration is independent of the proof below.

Source: https://mathoverflow.net/questions/445673 (Mare).
-/
-- Credit: @masmt555

open Polynomial Function
namespace PascalDedekind

theorem period_iff_degree {F K : Type*} [Field F] [Finite F] [Field K] [Algebra F K]
    {f : F[X]} (hf : Irreducible f) {x : K} (hx : aeval x f = 0) (m : ℕ) :
    x^(Nat.card F ^ m) = x ↔ f.natDegree ∣ m := by
  rw [hf.natDegree_dvd_iff_dvd_X_pow_card_pow_sub_X, ←hf.dvd_iff_aeval_eq_zero hx]
  simp [sub_eq_zero]

theorem frobenius_degree {F K : Type*} [Field F] [Finite F] [Field K] [Algebra F K]
    {f : F[X]} (hf : Irreducible f) {x : K} (hx : aeval x f = 0) :
    minimalPeriod (fun y : K => y^(Nat.card F)) x = f.natDegree := by
  have periods (m : ℕ) : IsPeriodicPt (fun y : K => y^(Nat.card F)) m x ↔ f.natDegree ∣ m := by
    have it (n : ℕ) (y : K) : (fun y : K => y^(Nat.card F))^[n] y = y^(Nat.card F ^n) := by
      induction n generalizing y with
      | zero => simp
      | succ n ih => rw [iterate_succ_apply,ih,←pow_mul,pow_succ']
    simpa only [IsPeriodicPt,IsFixedPt,it] using period_iff_degree hf hx m
  exact Nat.dvd_antisymm (isPeriodicPt_iff_minimalPeriod_dvd.mp ((periods _).2 dvd_rfl))
    ((periods _).1 (isPeriodicPt_minimalPeriod ..))

end PascalDedekind

namespace PascalDedekind
open Equiv.Perm
open scoped Classical
theorem cycleType_of_labels {A B : Type*} [Fintype A] [Fintype B] [DecidableEq A]
    (s : Equiv.Perm A) (label : A → B) (d : B → ℕ)
    (hit : Function.Surjective label)
    (cyc : ∀ x y, s.SameCycle x y ↔ label x = label y)
    (card : ∀ b, Nat.card {x : A // label x = b} = d b)
    (moves : ∀ x, s x ≠ x ↔ 1 < d (label x)) :
    s.cycleType = (Finset.univ.val.map d).filter (fun n => 1 < n) := by
  classical
  let rep := fun b => (hit b).choose
  have hr (b) : label (rep b) = b := (hit b).choose_spec
  let c := fun b => s.cycleOf (rep b)
  let T := (Finset.univ : Finset B).filter (fun b => 1 < d b)
  have ht {b} : b ∈ T ↔ 1 < d b := by simp [T]
  have moved {b} (h : b ∈ T) : s (rep b) ≠ rep b := (moves _).2 (by rw [hr]; exact ht.mp h)
  have hsup (b) (hb : b ∈ T) : (c b).support = Finset.univ.filter (fun x => label x = b) := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, c,
      mem_support_cycleOf_iff' (moved hb), cyc, hr, eq_comm]
  have hinj : Set.InjOn c T := by
    intro b hb b' hb' e
    have h := (sameCycle_iff_cycleOf_eq_of_mem_support (mem_support.2 (moved hb))
      (mem_support.2 (moved hb'))).2 e
    simpa only [hr] using (cyc _ _).1 h
  have image : T.image c = s.cycleFactorsFinset := by
    ext z
    constructor
    · rintro hz
      obtain ⟨b,hb,rfl⟩ := Finset.mem_image.1 hz
      exact cycleOf_mem_cycleFactorsFinset_iff.2 (mem_support.2 (moved hb))
    · intro hz
      obtain ⟨x,hx⟩ := (mem_cycleFactorsFinset_iff.1 hz).1.nonempty_support
      have hz' := cycle_is_cycleOf hx hz
      have hx' : s x ≠ x := by
        intro e
        have : z = 1 := hz'.trans ((cycleOf_eq_one_iff s).2 e)
        simp [this] at hx
      refine Finset.mem_image.2 ⟨label x, ht.2 ((moves x).1 hx'), ?_⟩
      exact ((cyc _ _).2 (hr (label x))).cycleOf_eq.trans hz'.symm
  rw [cycleType_def, ←image, Finset.image_val_of_injOn hinj, Multiset.map_map, Multiset.filter_map]
  apply Multiset.map_congr rfl
  intro b hb
  rw [Function.comp_apply, Function.comp_apply, hsup b hb, ←card b, Nat.card_eq_fintype_card, Fintype.card_subtype]

end PascalDedekind

open Polynomial Function
open scoped Classical
namespace PascalDedekind

theorem finite_pattern {p : ℕ} [Fact p.Prime]
    {K A : Type*} [Field K] [Finite K] [Algebra (ZMod p) K] [Fintype A] [DecidableEq A]
    (s : Equiv.Perm A) (red : A → K) (inj : Injective red) (frob : ∀ x, red (s x) = red x ^ p)
    (L : Finset (ZMod p)[X])
    (good : ∀ q ∈ L, q.Monic ∧ Irreducible q ∧ (q.map (algebraMap (ZMod p) K)).Splits)
    (loc : ∀ x, ∃ q ∈ L, aeval (red x) q = 0)
    (onto : ∀ q ∈ L, ∀ y : K, aeval y q = 0 → ∃ x, red x = y) :
    s.cycleType = (L.val.map natDegree).filter (fun n => 1 < n) := by
  classical
  let F := ZMod p
  let label (x : A) : L := ⟨minpoly F (red x), by
    obtain ⟨q,hq,h⟩ := loc x
    rwa [←minpoly.eq_of_irreducible_of_monic (good _ hq).2.1 h (good _ hq).1]⟩
  have lab (x : A) (q : L) : label x = q ↔ aeval (red x) q.val = 0 := by
    constructor
    · intro e
      rw [← congrArg Subtype.val e]
      exact minpoly.aeval F (red x)
    · intro h
      exact Subtype.ext (minpoly.eq_of_irreducible_of_monic (good q q.2).2.1 h (good q q.2).1).symm
  have root_card (q : L) : Fintype.card (q.val.rootSet K) = q.val.natDegree :=
    card_rootSet_eq_natDegree (PerfectField.separable_of_irreducible (good q q.2).2.1) (good q q.2).2.2
  have iter (x : A) (m : ℕ) : red ((s^m) x) = red x ^ (p ^ m) := by
    induction m with
    | zero => simp
    | succ m h => rw [pow_succ',Equiv.Perm.mul_apply,frob,h,←pow_mul,pow_succ]
  have permLab (x : A) : label (s x) = label x := by
    apply Subtype.ext
    change minpoly F (red (s x)) = minpoly F (red x)
    have H := minpoly.algHom_eq (FiniteField.frobeniusAlgHom (ZMod p) K) (RingHom.injective _) (red x)
    simpa [F,frob, FiniteField.frobeniusAlgHom_apply] using H
  have orbit (x y : A) : s.SameCycle x y ↔ label x = label y := by
    constructor
    · intro e
      obtain ⟨i,rfl⟩ := e.exists_nat_pow_eq
      clear e
      induction i with
      | zero => simp
      | succ i ih => simpa [pow_succ', permLab] using ih
    · intro e
      have con : IsConjRoot F (red y) (red x) := (congrArg Subtype.val e).symm
      obtain ⟨t,ht⟩ := con.exists_algEquiv
      obtain ⟨i,hi⟩ := FiniteField.exists_forall_apply_eq_pow (ZMod p) p K t
      refine ⟨(i : ℤ), ?_⟩
      rw [zpow_natCast]
      apply inj
      rw [iter,←ht, hi, Nat.card_zmod]
  have ontoLab : Surjective label := by
    intro q
    have pos := (good q q.2).2.1.natDegree_pos
    rw [←root_card] at pos
    obtain ⟨y⟩ := Fintype.card_pos_iff.mp pos
    obtain ⟨x,hx⟩ := onto q q.2 y (mem_rootSet.1 y.2).2
    refine ⟨x,(lab x q).2 ?_⟩
    rw [hx]
    exact (mem_rootSet.1 y.2).2
  have cardLab (q : L) : Nat.card {x : A // label x = q} = q.val.natDegree := by
    rw [←root_card, Nat.card_eq_fintype_card]
    apply Fintype.card_congr <| Equiv.ofBijective (fun x => (⟨red x.val,mem_rootSet.2
      ⟨(good q q.2).1.ne_zero,(lab x.val q).1 x.2⟩⟩ : q.val.rootSet K)) ?_
    refine ⟨fun x y h => Subtype.ext (inj (congrArg Subtype.val h)),?_⟩
    intro y
    obtain ⟨x,hx⟩ := onto q q.2 y (mem_rootSet.1 y.2).2
    exact ⟨⟨x,(lab _ _).2 (hx ▸ (mem_rootSet.1 y.2).2)⟩,
      Subtype.ext hx⟩
  have move (x : A) : s x ≠ x ↔ 1 < (label x).val.natDegree := by
    have d := ((good _ (label x).2).2.1).natDegree_pos
    have E := period_iff_degree (good _ (label x).2).2.1 ((lab x (label x)).1 rfl) 1
    rw [Nat.card_zmod, pow_one, Nat.dvd_one] at E
    change s x ≠ x ↔ _
    have eq : s x = x ↔ (label x).val.natDegree = 1 := by rw [←inj.eq_iff (a:=s x) (b:=x), frob]; exact E
    exact (not_congr eq).trans (by omega)
  have R := cycleType_of_labels s label (fun q => q.val.natDegree) ontoLab orbit cardLab move
  rw [R]
  change ((L.val.attach.map (natDegree ∘ Subtype.val))).filter _ = _
  rw [←Multiset.map_map, Multiset.attach_map_val]

end PascalDedekind

open NumberField
open scoped NumberField
namespace PascalDedekind

theorem exists_integral_frobenius (K : Type*) [Field K] [NumberField K] [IsGalois ℚ K]
    (p : ℕ) (hp : p.Prime) :
    ∃ (P : Ideal (𝓞 K)) (_ : P.IsMaximal) (_ : P.LiesOver (Ideal.span {(p : ℤ)})) (s : K ≃ₐ[ℚ] K),
      ∀ x : 𝓞 K, Ideal.Quotient.mk P (s • x) = (Ideal.Quotient.mk P x)^p := by
  let : Fact p.Prime := ⟨hp⟩
  let J : Ideal ℤ := Ideal.span {(p:ℤ)}
  have : J.IsMaximal := Int.ideal_span_isMaximal_of_prime p
  obtain ⟨P,hP,hOver⟩ := Ideal.exists_maximal_ideal_liesOver_of_isIntegral (S:=𝓞 K) J
  let := hP
  let := hOver
  have : Finite (𝓞 K ⧸ P) := Ideal.finiteQuotientOfFreeOfNeBot P (P.bot_lt_of_maximal (RingOfIntegers.not_isField K)).ne'
  obtain ⟨s,H⟩ := IsArithFrobAt.exists_of_isInvariant ℤ (K ≃ₐ[ℚ] K) P
  refine ⟨P,hP,hOver,s,fun x => ?_⟩
  have e : Nat.card (ℤ ⧸ P.under ℤ) = p := by
    rw [←hOver.over]
    exact (Nat.card_congr (Int.quotientSpanNatEquivZMod p).toEquiv).trans (Nat.card_zmod p)
  simpa [e] using H.mk_apply x

end PascalDedekind

open Polynomial
open scoped NumberField Classical
namespace PascalDedekind

theorem factor_product_separable {F : Type*} [Field F] [PerfectField F] (L : List F[X])
    (nod : L.Nodup) (good : ∀ q ∈ L, q.Monic ∧ Irreducible q) : L.prod.Separable := by
  classical
  have prod : ∏ q ∈ L.toFinset, q = L.prod := by simpa using L.prod_toFinset id nod
  rw [←prod]
  apply separable_prod'
  · intro x hx y hy h
    have hx := good x (List.mem_toFinset.1 hx)
    have hy := good y (List.mem_toFinset.1 hy)
    apply IsRelPrime.isCoprime
    apply hx.2.isRelPrime_iff_not_dvd.2
    intro dv
    exact h (eq_of_monic_of_associated hx.1 hy.1 ((hx.2.dvd_irreducible_iff_associated hy.2).1 dv))
  · intro q h
    exact PerfectField.separable_of_irreducible (good q (List.mem_toFinset.1 h)).2

theorem reduction_of_roots {O k : Type*} [CommRing O] [IsDomain O] [Field k]
    (h : O →+* k) (q : O[X]) (hq : q.Monic) (sp : q.Splits) (sep : (q.map h).Separable) :
    (∀ x ∈ q.roots, ∀ y ∈ q.roots, h x = h y → x=y) ∧
      (∀ y, (q.map h).IsRoot y ↔ ∃ x ∈ q.roots, h x=y) := by
  have M := sp.roots_map_of_ne_zero (hq.map h).ne_zero
  have N := nodup_roots sep
  rw [M] at N
  exact ⟨Multiset.inj_on_of_nodup_map N, by
    intro y
    rw [←mem_roots (hq.map h).ne_zero, M, Multiset.mem_map]⟩

theorem integral_split {K : Type*} [Field K] [NumberField K] (Q : ℤ[X]) (hQ : Q.Monic)
    (splits : (Q.map (algebraMap ℤ K)).Splits) :
    (Q.map (algebraMap ℤ (𝓞 K))).Splits := by
  let i := algebraMap (𝓞 K) K
  have H : (Q.map (algebraMap ℤ (𝓞 K))).map i = Q.map (algebraMap ℤ K) := by
    rw [map_map]
    exact congrArg (fun t => Q.map t) (Subsingleton.elim _ _)
  apply Polynomial.Splits.of_splits_map_of_injective (i:=i) NumberField.RingOfIntegers.coe_injective
    (H.symm ▸ splits)
  intro x hx
  rw [H] at hx
  have hv := (mem_roots (hQ.map _).ne_zero).1 hx
  refine ⟨⟨x,Q,hQ,?_⟩,rfl⟩
  exact (eval_map_algebraMap Q x).symm.trans hv

end PascalDedekind

open Polynomial NumberField
open scoped NumberField Classical
namespace PascalDedekind
set_option maxHeartbeats 1000000 in
theorem dedekind (Q : ℤ[X]) (mon : Q.Monic) (p : ℕ) (hp : p.Prime)
    (L : List ((ZMod p)[X])) (nod : L.Nodup) (good : ∀ q ∈ L, q.Monic ∧ Irreducible q)
    (prod : Q.map (Int.castRingHom (ZMod p)) = L.prod) :
    let g := Q.map (Int.castRingHom ℚ)
    letI : Fact ((g.map (algebraMap ℚ (AlgebraicClosure ℚ))).Splits) := ⟨IsAlgClosed.splits _⟩
    ∃ s : g.Gal, (Gal.galActionHom g (AlgebraicClosure ℚ) s).cycleType =
      ((L.map natDegree : Multiset ℕ).filter (fun n => 1<n)) := by
  classical
  let : Fact p.Prime := ⟨hp⟩
  let g := Q.map (Int.castRingHom ℚ)
  let K := g.SplittingField
  let C := AlgebraicClosure ℚ
  let : Normal ℚ K := Polynomial.SplittingField.instNormal g
  let : IsGalois ℚ K := IsGalois.mk (F:=ℚ) (E:=K)
  let : NumberField K := { }
  let : Fact ((g.map (algebraMap ℚ C)).Splits) := ⟨IsAlgClosed.splits _⟩
  let O := 𝓞 K
  let qO := Q.map (Int.castRingHom O)
  let qK := Q.map (Int.castRingHom K)
  have maps {B D : Type} [CommRing B] [CommRing D] (h : B →+* D) :
      (Q.map (Int.castRingHom B)).map h = Q.map (Int.castRingHom D) := by
    rw [map_map]
    exact congrArg (fun x => Q.map x) (Subsingleton.elim _ _)
  have gK : g.map (algebraMap ℚ K) = qK := maps _
  have oK : qO.map (algebraMap O K) = qK := maps _
  have qkSp : qK.Splits := gK ▸ (SplittingField.splits g)
  have qoSp : qO.Splits := integral_split Q mon qkSp
  obtain ⟨P,hP,hOver,s,hσ⟩ := exists_integral_frobenius K p hp
  let := hP
  let := hOver
  let k := O ⧸ P
  let : Field k := Ideal.Quotient.field P
  have : Finite k := Ideal.finiteQuotientOfFreeOfNeBot P (P.bot_lt_of_maximal (RingOfIntegers.not_isField K)).ne'
  let J : Ideal ℤ := Ideal.span {(p:ℤ)}
  let hpk : ZMod p →+* k := (algebraMap (ℤ ⧸ J) k).comp (Int.quotientSpanNatEquivZMod p).symm.toRingHom
  let : Algebra (ZMod p) k := hpk.toAlgebra
  let r := Ideal.Quotient.mk P
  let qR := qO.map r
  have modmap : L.prod.map (algebraMap (ZMod p) k) = qR :=
    (congrArg (fun q => q.map (algebraMap (ZMod p) k)) prod.symm).trans
      ((maps _).trans (maps r).symm)
  have sep : qR.Separable := modmap ▸ (factor_product_separable L nod good).map
  have rsp : qR.Splits := qoSp.map r
  obtain ⟨injroots,ontoroots⟩ := reduction_of_roots r qO (mon.map _) qoSp sep
  let A := g.rootSet C
  let e := Gal.rootsEquivRoots g C
  let u (x : A) : K := (e.symm x).val
  have hku (x : A) : qK.IsRoot (u x) := by
    have h := (mem_rootSet.1 (e.symm x).2).2
    rw [←gK]
    exact (eval_map_algebraMap g _).trans h
  let lift (x : A) : O := ⟨u x, Q, mon, (eval_map_algebraMap Q _).symm.trans (hku x)⟩
  have root (x : A) : lift x ∈ qO.roots := by
    apply (mem_roots (mon.map _).ne_zero).2
    apply NumberField.RingOfIntegers.coe_injective (K:=K)
    have hh := (hku x).eq_zero
    rw [←oK] at hh
    change (qO.map (algebraMap O K)).eval ((algebraMap O K) (lift x)) = 0 at hh
    simpa only [eval_map_apply,map_zero] using hh
  let red (x : A) : k := r (lift x)
  have inj : Function.Injective red := by
    intro x y h
    have H := injroots _ (root x) _ (root y) h
    exact e.symm.injective (Subtype.ext (congrArg (algebraMap O K) H))
  have onto (y : k) (hy : qR.IsRoot y) : ∃ x : A, red x = y := by
    obtain ⟨w,hw,rfl⟩ := (ontoroots _).1 hy
    have hk : g.aeval ((algebraMap O K) w) = 0 := by
      rw [←eval_map_algebraMap,gK,←oK]
      simpa [eval_map_apply] using congrArg (algebraMap O K) ((mem_roots (mon.map _).ne_zero).1 hw).eq_zero
    let v : g.rootSet K := ⟨_, mem_rootSet.2 ⟨(mon.map _).ne_zero,hk⟩⟩
    refine ⟨e v, congrArg r ?_⟩
    apply NumberField.RingOfIntegers.coe_injective (K:=K)
    exact congrArg Subtype.val (e.symm_apply_apply v)
  let π := Gal.galActionHom g C s
  have hact (x : A) : lift (π x) = s • lift x := by
    apply NumberField.RingOfIntegers.coe_injective (K:=K)
    change (e.symm (e _)).val = _
    rw [e.symm_apply_apply]
    rfl
  have hF x : red (π x) = red x ^ p := by
    change r (lift (π x)) = _
    rw [hact]
    exact hσ _
  have divides (q) (hq : q ∈ L) : q.map (algebraMap (ZMod p) k) ∣ qR := by
    rw [←modmap]
    exact Polynomial.map_dvd _ (List.dvd_prod hq)
  have fac (q) (hq : q ∈ L.toFinset) :
      q.Monic ∧ Irreducible q ∧ (q.map (algebraMap (ZMod p) k)).Splits := by
    have h := List.mem_toFinset.1 hq
    exact ⟨(good q h).1, (good q h).2, rsp.of_dvd ((mon.map _).map _).ne_zero (divides q h)⟩
  have E := finite_pattern (p:=p) π red inj hF L.toFinset fac (by
    intro x
    have H := (ontoroots _).2 ⟨lift x,root x,rfl⟩
    change (qR.eval (red x))=0 at H
    rw [←modmap,eval_map_algebraMap,map_list_prod] at H
    obtain ⟨q,hq,hq'⟩ := List.mem_map.1 (List.prod_eq_zero_iff.1 H)
    exact ⟨q,List.mem_toFinset.2 hq,hq'⟩) (by
    intro q hq y hy
    apply onto y
    obtain ⟨v,hv⟩ := divides q (List.mem_toFinset.1 hq)
    change qR.eval y = 0
    rw [hv,eval_mul,eval_map_algebraMap,hy,zero_mul])
  refine ⟨s,?_⟩
  change π.cycleType = _
  rw [E]
  simp [List.toFinset_val, List.dedup_eq_self.mpr nod]
end PascalDedekind

namespace OMA.R_mo_445673_R1
open Equiv MulAction Polynomial
open scoped Polynomial Classical Pointwise
noncomputable section


theorem small_action {G T : Type*} [Group G] [MulAction G T] [Finite T]
    {p : ℕ} (hp : p.Prime) (hn : Nat.card T < p) (g : G) (pow1 : g^p=1) :
    ∀ t : T, g • t = t := by
  let u := MulAction.toPermHom G T g
  have up : u^p=1 := by change (MulAction.toPermHom G T g)^p=1; rw [←map_pow,pow1,map_one]
  have od := orderOf_dvd_of_pow_eq_one up
  have fac : orderOf u ∣ (Nat.card T).factorial := by simpa only [←Nat.card_perm] using orderOf_dvd_natCard u
  have ue : u=1 := by
    rcases (Nat.dvd_prime hp).mp od with e|e
    · exact orderOf_eq_one_iff.mp e
    · rw [e] at fac
      exact (hn.not_ge ((Nat.Prime.dvd_factorial hp).mp fac)).elim
  intro t
  exact congrArg (fun v : Perm T => v t) ue

theorem primitive_of_large_prime {T : Type*} [Finite T] (G : Subgroup (Perm T))
    [IsPretransitive G T] {p : ℕ} (hp : p.Prime) (large : Nat.card T < 2*p)
    (s : G) (sp : orderOf s=p) : IsPreprimitive G T := by
  classical
  have power : s^p=1 := by rw [←sp,pow_orderOf_eq_one]
  refine ⟨fun {B} hB => ?_⟩
  rcases B.subsingleton_or_nontrivial with small|many
  · exact Or.inl small
  right
  by_contra notall
  obtain ⟨b,hb⟩ := many.nonempty
  have cardEq := hB.ncard_block_mul_ncard_orbit_eq many.nonempty
  have B2 := (Set.one_lt_ncard).mpr many
  have Bsmall : B.ncard < p := by
    by_contra! high
    exact notall (hB.eq_univ_of_card_lt (by omega))
  have Osm : Nat.card (orbit G B) < p := by
    change (orbit G B).ncard < p
    nlinarith [Nat.mul_le_mul_right (orbit G B).ncard (show 2 ≤ B.ncard by omega)]
  have fixed := small_action (T:=orbit G B) hp Osm s power
  have e : s=1 := by
    apply Subtype.ext
    apply Equiv.Perm.ext
    intro t
    obtain ⟨k,hk⟩ := exists_smul_eq G b t
    let C : Set T := k • B
    have mem : C ∈ orbit G B := ⟨k,rfl⟩
    have stable : s • C = C := congrArg Subtype.val (fixed ⟨C,mem⟩)
    let h : stabilizer G C := ⟨s,stable⟩
    have hp' : h^p=1 := Subtype.ext power
    have cs : Nat.card C < p := by change (k • B).ncard < p; simpa using Bsmall
    have tC : t ∈ C := hk ▸ Set.smul_mem_smul_set hb
    exact congrArg Subtype.val (small_action hp cs h hp' ⟨t,tC⟩)
  rw [e,orderOf_one] at sp
  exact hp.ne_one sp.symm

theorem symmetric {f : ℚ[X]} (irr : Irreducible f)
    (large : ∃ p : ℕ, p.Prime ∧ f.natDegree < 2*p ∧ p ∣ Nat.card f.Gal)
    (swap : letI : Fact ((f.map (algebraMap ℚ (AlgebraicClosure ℚ))).Splits) := ⟨IsAlgClosed.splits _⟩
      ∃ s : f.Gal, (Gal.galActionHom f (AlgebraicClosure ℚ) s).IsSwap) : Nat.card f.Gal = f.natDegree.factorial := by
  classical
  let : Fact ((f.map (algebraMap ℚ (AlgebraicClosure ℚ))).Splits) := ⟨IsAlgClosed.splits _⟩
  let V := f.rootSet (AlgebraicClosure ℚ)
  let act := Gal.galActionHom f (AlgebraicClosure ℚ)
  let G := act.range
  have eqcard : Nat.card V = f.natDegree := by
    rw [Nat.card_eq_fintype_card]
    exact card_rootSet_eq_natDegree irr.separable (IsAlgClosed.splits _)
  have e : f.Gal ≃* G := MonoidHom.ofInjective (Gal.galActionHom_injective f _)
  let : IsPretransitive f.Gal V := Gal.galAction_isPretransitive f _ irr
  let : IsPretransitive G V := ⟨fun x y => by
    obtain ⟨q,h⟩ := exists_smul_eq f.Gal x y
    exact ⟨⟨act q,⟨q,rfl⟩⟩,h⟩⟩
  obtain ⟨p,prime,high,dv⟩ := large
  let : Fact p.Prime := ⟨prime⟩
  obtain ⟨σ,order⟩ := exists_prime_orderOf_dvd_card' p dv
  have pG := primitive_of_large_prime G prime (eqcard ▸ high) (e σ) (by simpa using order)
  obtain ⟨τ,t⟩ := swap
  have top : G=⊤ := Perm.subgroup_eq_top_of_isPreprimitive_of_isSwap_mem pG (act τ) t ⟨τ,rfl⟩
  calc Nat.card f.Gal = Nat.card G := Nat.card_congr e.toEquiv
       _ = Nat.card (Perm V) := by rw [top]; exact Nat.card_congr Subgroup.topEquiv.toEquiv
       _ = f.natDegree.factorial := by rw [Nat.card_perm,eqcard]

theorem gauss_sieve {f : ℤ[X]} (mon : f.Monic) (hn : f ≠ 1)
    (exclude : ∀ k, 0<k → 2*k ≤ f.natDegree → ∃ p : ℕ, p.Prime ∧ (∀ a : (ZMod p)[X], a.Monic → a.natDegree = k → ¬ a ∣ f.map (Int.castRingHom (ZMod p)))) :
    Irreducible (f.map (Int.castRingHom ℚ)) := by
  apply (IsPrimitive.Int.irreducible_iff_irreducible_map_cast mon.isPrimitive).mp
  rw [mon.irreducible_iff_lt_natDegree_lt hn]
  intro a ha range div
  obtain ⟨lo,hi⟩ := Finset.mem_Ioc.mp range
  obtain ⟨p,prime,forbid⟩ := exclude a.natDegree lo (by omega)
  let : Fact p.Prime := ⟨prime⟩
  let r := Int.castRingHom (ZMod p)
  exact forbid (a.map r) (ha.map _) (ha.natDegree_map _) (Polynomial.map_dvd r div)

theorem isolate_swap {α : Type*} [Fintype α] [DecidableEq α] (s : Perm α)
    (t : Multiset ℕ) (type : s.cycleType = 2 ::ₘ t) (odd : ∀ n∈t, Odd n) :
    (s^t.prod).IsSwap := by
  have m : 2 ∈ s.cycleType := by simp [type]
  rw [Perm.cycleType_def, Multiset.mem_map] at m
  obtain ⟨c,mc,hc⟩ := m
  change c.support.card=2 at hc
  have swap := Perm.card_support_eq_two.mp hc
  let g := s*c⁻¹
  have ds : g.Disjoint c := Perm.disjoint_mul_inv_of_mem_cycleFactorsFinset mc
  have prod : g*c=s := by simp [g]
  have tail : g.cycleType=t := by
    have E := ds.cycleType_mul
    rw [prod,type,Perm.isSwap_iff_cycleType.mp swap] at E
    simpa only [Multiset.singleton_add, Multiset.add_comm _ ({2}:Multiset ℕ), Multiset.cons_inj_right] using E.symm
  have kills : g^t.prod=1 := by
    apply orderOf_dvd_iff_pow_eq_one.mp
    rw [←Perm.lcm_cycleType,tail,Multiset.lcm_dvd]
    intro k h
    exact Multiset.dvd_prod h
  have O : Odd t.prod := by
    clear type tail kills
    induction t using Multiset.induction_on with
    | empty => simp
    | cons a t ih =>
      rw [Multiset.prod_cons]
      exact (odd a (by simp)).mul (ih (fun j hj => odd j (by simp [hj])))
  have pass : c^t.prod=c := by
    obtain ⟨v,hv⟩ := O
    rw [hv,pow_succ,pow_mul,show c^2=1 by rw [←swap.orderOf,pow_orderOf_eq_one],one_pow,one_mul]
  rw [←prod,ds.commute.mul_pow,kills,one_mul,pass]
  exact swap

theorem reduce_one (P Q : ℤ[X]) (hQ : Q = if P.coeff 0 = 0 then P /ₘ X else P)
    (pat : ℤ[X] → Multiset ℕ → Prop) (mon : P.Monic) (deg : 3≤P.natDegree)
    (localH : ∀ k, 0<k → 2*k≤Q.natDegree → ∃ p, p.Prime ∧ (∀ a : (ZMod p)[X], a.Monic → a.natDegree = k → ¬ a ∣ Q.map (Int.castRingHom (ZMod p))))
    (shapes : (Q.natDegree.Prime ∨ ∃ (r : ℕ) (ts : Multiset ℕ), r.Prime ∧ Q.natDegree < 2*r ∧
      r ∈ ts ∧ pat Q ts) ∧ (∃ t, (∀ j ∈ t, Odd j) ∧ pat Q (2 ::ₘ t)))
    (lift : ∀ ds, pat Q ds →
    let g := Q.map (Int.castRingHom ℚ)
    letI : Fact ((g.map (algebraMap ℚ (AlgebraicClosure ℚ))).Splits) := ⟨IsAlgClosed.splits _⟩
    ∃ s : g.Gal, (Gal.galActionHom g (AlgebraicClosure ℚ) s).cycleType = ds) :
    let f := P.map (Int.castRingHom ℚ)
    (Irreducible f ∨ (X ∣ f ∧ Irreducible (f /ₘ X))) ∧
      (Irreducible f → Nat.card f.Gal=f.natDegree.factorial) ∧
      (X ∣ f → Irreducible (f /ₘ X) → Nat.card (f /ₘ X).Gal=(f /ₘ X).natDegree.factorial) := by
  let q := Q.map (Int.castRingHom ℚ)
  let f := P.map (Int.castRingHom ℚ)
  have m : Q.Monic := by
    rw [hQ]
    split_ifs with h
    · obtain ⟨u,e⟩ := X_dvd_iff.mpr h
      rw [e,mul_divByMonic_cancel_left _ monic_X]
      exact monic_X.of_mul_monic_left (e ▸ mon)
    · exact mon
  have d : 2≤Q.natDegree := by
    rw [hQ]
    split_ifs
    · rw [natDegree_divByMonic _ monic_X,natDegree_X]; omega
    · omega
  have neq : Q ≠ 1 := by intro e; simp [e] at d
  have irr : Irreducible q := gauss_sieve m neq localH
  have same : q.natDegree=Q.natDegree := m.natDegree_map _
  have sym : Nat.card q.Gal=q.natDegree.factorial := by
    let : Fact ((q.map (algebraMap ℚ (AlgebraicClosure ℚ))).Splits) := ⟨IsAlgClosed.splits _⟩
    apply symmetric irr
    · rcases shapes.1 with pr|⟨r,ts,pr,big,mem,pat⟩
      · rw [←same] at pr
        exact ⟨_,pr,by have := pr.two_le; omega,Gal.prime_degree_dvd_card irr pr⟩
      · obtain ⟨s,es⟩ := lift _ pat
        have hd := Perm.dvd_of_mem_cycleType (es ▸ mem)
        have od := orderOf_map_dvd (Gal.galActionHom q (AlgebraicClosure ℚ)) s
        exact ⟨r,pr,same ▸ big,hd.trans (od.trans (orderOf_dvd_natCard s))⟩
    · obtain ⟨t,odd,pat⟩ := shapes.2
      obtain ⟨s,h⟩ := lift _ pat
      exact ⟨s^t.prod,by rw [map_pow]; exact isolate_swap _ _ h odd⟩
  have xiff : (X:ℚ[X]) ∣ f ↔ P.coeff 0=0 := by simp [f,X_dvd_iff,coeff_map]
  by_cases z : P.coeff 0=0
  · have eqQ : q=f /ₘ X := by simp [q,f,hQ,z,map_divByMonic _ monic_X]
    rw [eqQ] at irr sym
    refine ⟨Or.inr ⟨xiff.mpr z,irr⟩,?_,fun _ _ => sym⟩
    intro irrF
    obtain ⟨g,eq⟩ := xiff.mpr z
    rcases irrF.isUnit_or_isUnit eq with u|u
    · exact (not_isUnit_X u).elim
    · have dn := natDegree_eq_zero_of_isUnit u
      have de := mon.natDegree_map (Int.castRingHom ℚ)
      change f.natDegree=P.natDegree at de
      rw [eq,natDegree_X_mul u.ne_zero,dn] at de
      omega
  · have eqQ : q=f := by simp [q,f,hQ,z]
    rw [eqQ] at irr sym
    exact ⟨Or.inl irr,fun _ => sym,fun h => (z (xiff.mp h)).elim⟩

/-- Gauss factor-degree exclusions at primes which may depend on the candidate degree. -/
def H1 : Prop := ∀ n : ℕ, 2 ≤ n →
  let P := Matrix.charpoly (fun i j : Fin (n+1) => (i.val.choose j.val : ℤ) + (j.val.choose i.val : ℤ))
  let Q := if P.coeff 0 = 0 then P /ₘ X else P
  ∀ k, 0 < k → 2*k ≤ Q.natDegree → ∃ p : ℕ, p.Prime ∧ (∀ a : (ZMod p)[X], a.Monic → a.natDegree = k → ¬ a ∣ Q.map (Int.castRingHom (ZMod p)))

/-- Squarefree factorization patterns giving primitivity and a transposition. -/
def H2 : Prop := ∀ n : ℕ, 2 ≤ n →
  let P := Matrix.charpoly (fun i j : Fin (n+1) => (i.val.choose j.val : ℤ) + (j.val.choose i.val : ℤ))
  let Q := if P.coeff 0 = 0 then P /ₘ X else P
  let pat := fun (A : ℤ[X]) (ds : Multiset ℕ) =>
    ∃ p : ℕ, p.Prime ∧ ∃ L : List ((ZMod p)[X]), L.Nodup ∧
      (∀ a ∈ L, a.Monic ∧ Irreducible a) ∧ A.map (Int.castRingHom (ZMod p)) = L.prod ∧
      ds = ((L.map Polynomial.natDegree : Multiset ℕ).filter (fun d => 1 < d))
  (Q.natDegree.Prime ∨ ∃ (r : ℕ) (ts : Multiset ℕ), r.Prime ∧ Q.natDegree < 2*r ∧
      r ∈ ts ∧ pat Q ts) ∧ (∃ t, (∀ j ∈ t, Odd j) ∧ pat Q (2 ::ₘ t))

/-- Frobenius realizes a squarefree modular factorization pattern on the characteristic-zero roots. -/
theorem frobenius_patterns : ∀ Q : ℤ[X], Q.Monic →
  let pat := fun (A : ℤ[X]) (ds : Multiset ℕ) =>
    ∃ p : ℕ, p.Prime ∧ ∃ L : List ((ZMod p)[X]), L.Nodup ∧
      (∀ a ∈ L, a.Monic ∧ Irreducible a) ∧ A.map (Int.castRingHom (ZMod p)) = L.prod ∧
      ds = ((L.map Polynomial.natDegree : Multiset ℕ).filter (fun d => 1 < d))
  ∀ ds, pat Q ds →
    let g := Q.map (Int.castRingHom ℚ)
    letI : Fact ((g.map (algebraMap ℚ (AlgebraicClosure ℚ))).Splits) := ⟨IsAlgClosed.splits _⟩
    ∃ s : g.Gal, (Gal.galActionHom g (AlgebraicClosure ℚ) s).cycleType = ds := by
  intro Q mon
  dsimp only
  intro ds pat
  obtain ⟨p,hp,L,nod,good,prod,rfl⟩ := pat
  exact PascalDedekind.dedekind Q mon p hp L nod good prod

theorem main : H1 → H2 → type_of% @OMA.S_mo_445673.main := by
  intro localH shapeH n hn
  let A : Matrix (Fin (n+1)) (Fin (n+1)) ℤ := (fun i j : Fin (n+1) => (i.val.choose j.val : ℤ) + (j.val.choose i.val : ℤ))
  let P := A.charpoly
  let Q := if P.coeff 0 = 0 then P /ₘ X else P
  let pat := fun (A : ℤ[X]) (ds : Multiset ℕ) =>
    ∃ p : ℕ, p.Prime ∧ ∃ L : List ((ZMod p)[X]), L.Nodup ∧
      (∀ a ∈ L, a.Monic ∧ Irreducible a) ∧ A.map (Int.castRingHom (ZMod p)) = L.prod ∧
      ds = ((L.map Polynomial.natDegree : Multiset ℕ).filter (fun d => 1 < d))
  have mon : P.Monic := Matrix.charpoly_monic _
  have deg : 3 ≤ P.natDegree := by simpa [P] using (show 3 ≤ n+1 by omega)
  have mQ : Q.Monic := by
    dsimp only [Q]
    split_ifs with h
    · obtain ⟨u,e⟩ := X_dvd_iff.mpr h
      rw [e,mul_divByMonic_cancel_left _ monic_X]
      exact monic_X.of_mul_monic_left (e ▸ mon)
    · exact mon
  have E : P.map (Int.castRingHom ℚ) = OMA.S_mo_445673.f n := by
    change A.charpoly.map _ = (OMA.S_mo_445673.U n).charpoly
    rw [← Matrix.charpoly_map]
    congr 1
    ext i j
    change ((Int.castRingHom ℚ) ((i.val.choose j.val : ℤ) + (j.val.choose i.val : ℤ))) = _
    simp [OMA.S_mo_445673.U]
  rw [← E]
  exact reduce_one P Q rfl pat mon deg (localH n hn) (shapeH n hn) (frobenius_patterns Q mQ)

end
end OMA.R_mo_445673_R1
