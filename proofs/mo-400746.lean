import OMAStatements.S_mo_400746

/-!
Section 6 of Carvajal-Rojas, Datta, Olander and Stäbler, *When is Frobenius epic?*
(https://arxiv.org/html/2606.15429v1#S6), gives the three-factor argument for
comparing ring homomorphisms. Here the exponents come from nonnegative rational
functions together with a rational coordinate. Splitting an interval supplies
the required three factors directly in this monoid.
-/

open Set CategoryTheory
namespace EpicFrobenius
/-- The exponent has height at least one throughout some nonempty rational interval. -/
private def High (f : ℚ → ℚ) := ∃ a b : ℚ, a < b ∧ ∀ i ∈ Ioo a b, 1 ≤ f i

private theorem high_mono {f g : ℚ → ℚ} (hf : High f) (h : ∀ i, f i ≤ g i) : High g := by
  obtain ⟨a,b,hab,hf⟩ := hf
  exact ⟨a,b,hab,fun i hi => (hf i hi).trans (h i)⟩

private def exponents : AddSubmonoid ((ℚ → ℚ) × ℚ) where
  carrier := {v | (∀ i, 0 ≤ v.1 i) ∧ (0 ≤ v.2 ∨ High v.1)}
  zero_mem' := ⟨fun _ => le_rfl, Or.inl le_rfl⟩
  add_mem' := by
    rintro ⟨f,s⟩ ⟨g,t⟩ ⟨hf,hs⟩ ⟨hg,ht⟩
    refine ⟨fun i => add_nonneg (hf i) (hg i), ?_⟩
    rcases hs with hs | hs
    · rcases ht with ht | ht
      · exact Or.inl (add_nonneg hs ht)
      · exact Or.inr (high_mono ht (fun i => le_add_of_nonneg_left (hf i)))
    · exact Or.inr (high_mono hs (fun i => le_add_of_nonneg_right (hg i)))

private abbrev M := ↥exponents
private abbrev R := AddMonoidAlgebra (ZMod 2) M
private noncomputable instance : CharP R 2 :=
  charP_of_injective_algebraMap (algebraMap (ZMod 2) R).injective 2

private theorem half_of_nonneg (x : M) (hx : 0 ≤ x.val.2) : ∃ y : M, y+y=x := by
  let y : M := ⟨(fun i => x.val.1 i / 2, x.val.2/2),
    ⟨fun i => div_nonneg (x.property.1 i) (by norm_num),Or.inl (div_nonneg hx (by norm_num))⟩⟩
  refine ⟨y,Subtype.ext (Prod.ext (funext (fun i => ?_)) ?_)⟩
  · exact add_halves _
  · exact add_halves _

/-- Split the interval into left and right pieces. A compensating middle term
makes itself and both adjacent sums divisible by two. -/
private theorem split (x : M) (hx : ¬ 0 ≤ x.val.2) :
    ∃ l m r : M, l+m+r=x ∧ 0 ≤ m.val.2 ∧ 0 ≤ (l+m).val.2 ∧ 0 ≤ (m+r).val.2 := by
  obtain ⟨a,b,hab,hf⟩ := x.property.2.resolve_left hx
  let c := (a+b)/2
  have ac : a < c := by dsimp [c]; linarith
  have cb : c < b := by dsimp [c]; linarith
  let l : M := ⟨(fun i => if i < c then x.val.1 i else 0,x.val.2),
    ⟨fun i => by by_cases hi : i < c <;> simp [hi,x.property.1],Or.inr ⟨a,c,ac,fun i hi => by
      simpa [hi.2] using hf i ⟨hi.1,hi.2.trans cb⟩⟩⟩⟩
  let r : M := ⟨(fun i => if i < c then 0 else x.val.1 i,x.val.2),
    ⟨fun i => by by_cases hi : i < c <;> simp [hi,x.property.1],Or.inr ⟨c,b,cb,fun i hi => by
      simpa [not_lt.mpr hi.1.le] using hf i ⟨ac.trans hi.1,hi.2⟩⟩⟩⟩
  let m : M := ⟨(0,-x.val.2),⟨fun _ => le_rfl,Or.inl (by exact neg_nonneg.mpr (le_of_not_ge hx))⟩⟩
  refine ⟨l,m,r,Subtype.ext (Prod.ext (funext (fun i => ?_)) ?_),?_,?_,?_⟩
  · change (if i < c then x.val.1 i else 0) + (0 : ℚ) + (if i < c then 0 else x.val.1 i) = x.val.1 i
    split <;> simp_all
  · change x.val.2 + -x.val.2 + x.val.2 = _
    ring
  · exact neg_nonneg.mpr (le_of_not_ge hx)
  · change 0 ≤ x.val.2 + -x.val.2
    simp
  · change 0 ≤ -x.val.2 + x.val.2
    simp

private noncomputable def mon (x : M) : R := AddMonoidAlgebra.single x 1
private theorem mon_add (x y : M) : mon (x+y) = mon x * mon y := by simp [mon]
private theorem epic : CategoryTheory.Epi (CommRingCat.ofHom (frobenius R 2)) := by
  constructor
  intro Z f g h
  apply CommRingCat.hom_ext
  apply AddMonoidAlgebra.ringHom_ext'
  · exact Subsingleton.elim _ _
  · ext x
    change f.hom (mon x) = g.hom (mon x)
    have good (a : M) (ha : 0 ≤ a.val.2) : f.hom (mon a) = g.hom (mon a) := by
      obtain ⟨y,rfl⟩ := half_of_nonneg a ha
      have hh := congrArg (fun k : CommRingCat.of R ⟶ Z => k.hom (mon y)) h
      change f.hom ((mon y)^2) = g.hom ((mon y)^2) at hh
      simpa only [mon_add,pow_two] using hh
    by_cases ht : 0 ≤ x.val.2
    · exact good _ ht
    obtain ⟨l,m,r,eq,hm,hlm,hmr⟩ := split x ht
    rw [← eq]
    have pairL := good _ hlm
    have pairR := good _ hmr
    simp only [mon_add,map_mul] at pairL pairR ⊢
    calc
      _ = f.hom (mon l) * (f.hom (mon m) * f.hom (mon r)) := mul_assoc ..
      _ = f.hom (mon l) * (g.hom (mon m) * g.hom (mon r)) := by rw [pairR]
      _ = (f.hom (mon l) * f.hom (mon m)) * g.hom (mon r) := by rw [good m hm,mul_assoc]
      _ = _ := by rw [pairL]

private def witness : M := ⟨(fun _ => 1,-1),
  ⟨fun _ => zero_le_one,Or.inr ⟨0,1,zero_lt_one,fun _ _ => le_rfl⟩⟩⟩

private theorem no_half (y : M) : y+y ≠ witness := by
  intro h
  have hv := congrArg (fun z : M => z.val.2) h
  change y.val.2 + y.val.2 = -1 at hv
  obtain ⟨a,b,hab,hf⟩ := y.property.2.resolve_left (by linarith)
  let i := (a+b)/2
  have hi : i ∈ Ioo a b := by dsimp [i]; constructor <;> linarith
  have hw := congrArg (fun z : M => z.val.1 i) h
  change y.val.1 i + y.val.1 i = 1 at hw
  linarith [hf i hi]

private theorem coeff_sq (z : R) : (z^2).coeff witness = 0 := by
  classical
  induction z using AddMonoidAlgebra.induction_on with
  | of m =>
    have hh : 2 • m ≠ witness := by simpa [two_nsmul] using no_half m
    simp [AddMonoidAlgebra.of_apply,AddMonoidAlgebra.single_pow,hh]
  | add a b ha hb => simp [add_pow_char,ha,hb]
  | smul r v hv => rcases (show r = 0 ∨ r = 1 by fin_cases r <;> first | exact Or.inl rfl | exact Or.inr rfl) with rfl | rfl <;> simp [hv]

end EpicFrobenius
open EpicFrobenius in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_400746.main) := by
  intro h
  obtain ⟨z,hz⟩ := h 2 R epic (mon witness)
  have hh := coeff_sq z
  change z^2 = mon witness at hz
  simp [hz,mon] at hh
