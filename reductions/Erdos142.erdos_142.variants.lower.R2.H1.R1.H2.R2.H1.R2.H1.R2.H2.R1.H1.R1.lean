import OMAReductions.R_Erdos142_erdos_142_variants_lower_R2_H1_R1_H2_R2_H1_R2_H1_R2_H2_R1
import Mathlib

/-! Independent translates of an AP-free cyclic set thin the quotient fibers of an odd modulus.
Removing one ternary digit class first kills every progression of a chosen difference layer.
The unit-sphere embedding is due to the authors of #50284. The least-populated residue argument
also occurs in #50646. Both remaining cases concern large subsets at every admissible scale. -/

-- Credit: @pmaster
-- Reduction Erdos142.erdos_142.variants.lower.R2.H1.R1.H2.R2.H1.R2.H1.R2.H2.R1.H1.R1 of step Erdos142.erdos_142.variants.lower.R2.H1.R1.H2.R2.H1.R2.H1.R2.H2.R1.H1

namespace Fiber142

open Finset
noncomputable section

variable {ι β : Type*} [Fintype ι] [DecidableEq ι] [Fintype β] [DecidableEq β]

theorem cylinder_card (J : Finset ι) (G : ι → Finset β) (c : ℕ)
    (hn : ∀ i ∈ J, (G i).card = c) :
    ((univ.filter (fun f : ι → β => ∀ i∈J, f i∈G i))).card = c ^ J.card * (Fintype.card β)^(Fintype.card ι-J.card) := by
  classical
  have eq : (univ.filter (fun f : ι → β => ∀ i∈J, f i∈G i)) = Fintype.piFinset (fun i => if i ∈ J then G i else univ) := by
    ext f
    simp only [mem_filter,mem_univ,true_and,Fintype.mem_piFinset]
    constructor
    · intro h i
      split <;> simp_all
    · intro h i hi
      simpa [hi] using h i
  rw [eq,Fintype.card_piFinset]
  have hi (i : ι) : (if i∈J then G i else univ).card =
      if i∈J then c else Fintype.card β := by split <;> simp_all
  simp_rw [hi]
  rw [Finset.prod_ite]
  have cf : (univ.filter fun i : ι => i ∉ J) = univ \ J := by ext; simp
  simp [cf, card_sdiff_of_subset (subset_univ J)]

theorem cylinder_mass [Nonempty β] (J : Finset ι) (G : ι → Finset β) (c : ℕ)
    (hn : ∀ i ∈ J, (G i).card = c) :
    (((univ.filter (fun f : ι → β => ∀ i∈J, f i∈G i))).card : ℚ) =
      (Fintype.card (ι → β) : ℚ) * ((c:ℚ)/Fintype.card β)^J.card := by
  rw [cylinder_card J G c hn,Fintype.card_fun]
  have h := Finset.card_le_univ J
  have pe : Fintype.card ι = (Fintype.card ι-J.card)+J.card := by omega
  push_cast
  rw [div_pow]
  have bpos : (Fintype.card β : ℚ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  rw [←mul_div_assoc,eq_div_iff (pow_ne_zero _ bpos)]
  have poweq : (Fintype.card β : ℚ)^Fintype.card ι =
      (Fintype.card β : ℚ)^(Fintype.card ι - J.card) * (Fintype.card β : ℚ)^J.card := by
    rw [←pow_add, ←pe]
  rw [poweq]
  ring

end
end Fiber142

namespace Fiber142
open Finset

theorem choose_sample {Ω : Type*} [Fintype Ω] [Nonempty Ω] (b e : Ω → ℕ)
    (A N K : ℕ) (hA : 0 < A) (β : ℚ) (hβ : 0 < β) (T : ℕ)
    (hb : (∑ f, (b f : ℚ)) = Fintype.card Ω * (β*A))
    (he : (∑ f, (e f : ℚ)) ≤ Fintype.card Ω * β^3*T)
    (budget : (A:ℚ) + β^2*T ≤ K*N*β^2) :
    ∃ f, 0 < b f ∧ A^3*(b f+e f) ≤ K*N*(b f)^3 := by
  classical
  let μ := β * A
  have hμ : 0 < μ := mul_pos hβ (by exact_mod_cast hA)
  have Mpos : 0 < (Fintype.card Ω : ℚ) := by exact_mod_cast Fintype.card_pos
  have exists_b : ∃ f, 0 < b f := by
    by_contra! hz
    have hz' : ∀ f, b f = 0 := fun f => by have := hz f; omega
    simp only [hz',Nat.cast_zero,sum_const_zero] at hb
    exact (mul_pos Mpos hμ).ne' hb.symm
  obtain ⟨f0, hf0⟩ := exists_b
  have cubes : (Fintype.card Ω : ℚ)*μ^3 ≤ ∑ f, (b f : ℚ)^3 := by
    have localBound (f : Ω) : 3*μ^2*(b f:ℚ) - 2*μ^3 ≤ (b f:ℚ)^3 := by
      nlinarith [mul_nonneg (sq_nonneg ((b f:ℚ)-μ)) (show 0 ≤ (b f:ℚ)+2*μ by positivity)]
    have hh := sum_le_sum (s:= (univ : Finset Ω)) fun f _ => localBound f
    rw [sum_sub_distrib, ←mul_sum, hb] at hh
    simp only [sum_const, card_univ, nsmul_eq_mul] at hh
    dsimp [μ] at hh ⊢
    linarith only [hh]
  by_contra! bad
  have bad' (f : Ω) (hf : 0 < b f) :
      (K:ℚ)*N*(b f:ℚ)^3 < (A:ℚ)^3*((b f:ℚ)+e f) := by exact_mod_cast bad f hf
  have hh := sum_lt_sum (s:= (univ : Finset Ω))
    (f:=fun f => (K:ℚ)*N*(b f:ℚ)^3) (g:=fun f => (A:ℚ)^3*((b f:ℚ)+e f))
    (fun f _ => by
      by_cases h : 0 < b f
      · exact (bad' f h).le
      · have hz : b f = 0 := by omega
        simp only [hz,Nat.cast_zero,zero_pow (by decide : 3 ≠ 0),mul_zero,zero_add]
        positivity)
    ⟨f0, mem_univ _, bad' f0 hf0⟩
  rw [←mul_sum,←mul_sum,sum_add_distrib,hb] at hh
  have right := mul_le_mul_of_nonneg_left
    (add_le_add_left he ((Fintype.card Ω:ℚ)*(β*A))) (show (0:ℚ) ≤ A^3 by positivity)
  have left := mul_le_mul_of_nonneg_left cubes (show (0:ℚ)≤K*N by positivity)
  have upper := mul_le_mul_of_nonneg_left budget (show (0:ℚ) ≤ Fintype.card Ω * β * A^3 by positivity)
  dsimp [μ] at left
  linarith only [left,hh,right,upper]

end Fiber142

namespace Fiber142
open Finset
noncomputable section

variable {ι β α ε : Type*} [Fintype ι] [DecidableEq ι] [Fintype β] [Nonempty β]
  [DecidableEq β] [DecidableEq α] [DecidableEq ε]

private theorem card_filterQ {γ : Type*} (A : Finset γ) (a : γ → Prop) [DecidablePred a] :
    ((A.filter a).card:ℚ) = ∑ x∈A, if a x then (1:ℚ) else 0 := by
  rw [←Finset.sum_filter]
  simp

omit [DecidableEq α] in
private theorem swap_card (S : Finset α) {Ω : Type*} [Fintype Ω]
    (p : Ω → α → Prop) [DecidableRel p] :
    (∑ f, ((S.filter (p f)).card:ℚ)) = ∑ x ∈ S, ((univ.filter (fun f => p f x)).card:ℚ) := by
  classical
  calc
    _ = ∑ f, ∑ x ∈ S, if p f x then (1:ℚ) else 0 :=
      sum_congr rfl (fun f _ => card_filterQ S (p f))
    _ = ∑ x ∈ S, ∑ f, if p f x then (1:ℚ) else 0 := sum_comm
    _ = _ := sum_congr rfl (fun x _ => (card_filterQ univ (fun f => p f x)).symm)

omit [DecidableEq α] [DecidableEq ε] in
theorem mask_profile (A : Finset α) (P R : Finset ε) (D : α → ι) (good : α → Finset β)
    (x y z : ε → α) (c : ℕ) (hc : 0<c) (hA : A.Nonempty) (hR : R ⊆ P)
    (sizes : ∀ a, (good a).card = c)
    (rainbow : ∀ e ∈ R, D (x e) ≠ D (y e) ∧ D (x e) ≠ D (z e) ∧ D (y e) ≠ D (z e))
    (blocked : ∀ e ∈ P, e ∉ R → ∀ f : ι → β, ¬
      (f (D (x e)) ∈ good (x e) ∧ f (D (y e)) ∈ good (y e) ∧ f (D (z e)) ∈ good (z e)))
    (N K : ℕ)
    (budget : (A.card:ℚ) + ((c:ℚ)/Fintype.card β)^2*R.card ≤
      K*N*((c:ℚ)/Fintype.card β)^2) :
    ∃ f : ι → β, let B := A.filter (fun a => f (D a) ∈ good a)
      let E := P.filter fun e =>
        f (D (x e)) ∈ good (x e) ∧ f (D (y e)) ∈ good (y e) ∧ f (D (z e)) ∈ good (z e)
      B.Nonempty ∧ A.card^3*(B.card+E.card) ≤ K*N*B.card^3 := by
  classical
  let B := fun f : ι → β => A.filter (fun a => f (D a) ∈ good a)
  let pass := fun (f : ι → β) e =>
    f (D (x e)) ∈ good (x e) ∧ f (D (y e)) ∈ good (y e) ∧ f (D (z e)) ∈ good (z e)
  let E := fun f => P.filter (pass f)
  let b := (c:ℚ)/Fintype.card β
  let M := (Fintype.card (ι → β):ℚ)
  have hb (a : α) : ((univ.filter (fun f : ι → β => f (D a) ∈ good a)).card:ℚ) = M*b := by
    have h := cylinder_mass ({D a} : Finset ι) (fun _ => good a) c (fun _ _ => sizes a)
    simpa [b,M] using h
  have one : (∑ f, ((B f).card:ℚ)) = M*(b*A.card) := by
    unfold B
    rw [swap_card]
    simp_rw [hb]
    simp
    ring
  have htr (e : ε) (he : e ∈ R) :
      ((univ.filter (fun f : ι → β => pass f e)).card:ℚ) = M*b^3 := by
    obtain ⟨hab,hac,hbc⟩ := rainbow e he
    let J : Finset ι := {D (x e), D (y e), D (z e)}
    let G := fun i => if i=D (x e) then good (x e) else if i=D (y e) then good (y e) else good (z e)
    have same : (univ.filter fun f : ι → β => pass f e) = (univ.filter (fun f : ι → β => ∀ i∈J, f i∈G i)) := by
      ext f
      simp [pass,J,G,hab.symm,hac.symm,hbc.symm]
    rw [same]
    have cs : ∀ i∈J, (G i).card = c := by
      intro i _
      dsimp [G]
      split <;> first | exact sizes _ | split <;> exact sizes _
    have h := cylinder_mass J G c cs
    simpa [J,M,b,hab,hac,hbc] using h
  have two : (∑ f, ((E f).card:ℚ)) = M*b^3*R.card := by
    have equal (f : ι → β) : E f = R.filter (pass f) := by
      ext e
      simp only [E,mem_filter]
      exact ⟨fun h => ⟨by_contra fun hn => blocked e h.1 hn f h.2,h.2⟩,
        fun h => ⟨hR h.1,h.2⟩⟩
    simp_rw [equal]
    rw [swap_card]
    rw [sum_congr rfl htr]
    simp
    ring
  obtain ⟨f, hf, hd⟩ := choose_sample (fun f => (B f).card) (fun f => (E f).card)
    A.card N K (card_pos.mpr hA) b (by dsimp [b]; positivity) R.card one two.le budget
  exact ⟨f,card_pos.mp hf,hd⟩

end
end Fiber142

namespace Fiber142
open Finset
noncomputable section

theorem residue_profile {A : Finset ℕ} {N m p K : ℕ} [NeZero m] [NeZero p]
    (hm : Odd m) (C : Finset (ZMod p)) (hC : (∀ v ∈ C, ∀ w : ZMod p, w ≠ 0 → ¬(v+w ∈ C ∧ v+2*w ∈ C))) (hc : C.Nonempty)
    (hs : A ⊆ Icc 1 N) (ha : A.Nonempty) (hN : N < m*p)
    (budget : (A.card:ℚ) + ((C.card:ℚ)/p)^2*(((((A ×ˢ Icc 1 N).filter (fun e => e.1+e.2 ∈ A ∧ e.1+2*e.2 ∈ A))).filter (fun e => ¬m ∣ e.2))).card ≤
      K*N*((C.card:ℚ)/p)^2) :
    ∃ B ⊆ A, B.Nonempty ∧ ∃ E : Finset (ℕ × ℕ),
      (∀ a t : ℕ, 0<t → a∈B → a+t∈B → a+2*t∈B → (a,t)∈E) ∧
      A.card^3*(B.card+E.card) ≤ K*N*B.card^3 := by
  classical
  let D := fun a : ℕ => (a : ZMod m)
  let u := fun a : ℕ => (↑(a/m) : ZMod p)
  let G := fun a => C.image (fun v => v-u a)
  have memG (a : ℕ) (b : ZMod p) : b ∈ G a ↔ b+u a∈C := by
    constructor
    · intro h
      obtain ⟨v,hv,rfl⟩ := mem_image.mp h
      simpa using hv
    · intro h
      exact mem_image.mpr ⟨b+u a,h,by simp⟩
  have sizes (a : ℕ) : (G a).card = C.card :=
    card_image_of_injective _ (fun _ _ h => sub_left_inj.mp h)
  have rb : ∀ e ∈ ((((A ×ˢ Icc 1 N).filter (fun e => e.1+e.2 ∈ A ∧ e.1+2*e.2 ∈ A))).filter (fun e => ¬m ∣ e.2)), D e.1 ≠ D (e.1+e.2) ∧
      D e.1 ≠ D (e.1+2*e.2) ∧ D (e.1+e.2) ≠ D (e.1+2*e.2) := by
    rintro ⟨a,t⟩ he
    have nd : ¬m ∣ t := (mem_filter.mp he).2
    dsimp [D]
    push_cast
    have nt : (t:ZMod m) ≠ 0 := fun h => nd ((ZMod.natCast_eq_zero_iff t m).mp h)
    have ntt : (2:ZMod m)*t ≠ 0 := by
      intro h
      apply nd
      apply hm.coprime_two_right.dvd_of_dvd_mul_left
      apply (ZMod.natCast_eq_zero_iff (2*t) m).mp
      simpa using h
    exact ⟨fun h => nt (by linear_combination -h), fun h => ntt (by linear_combination -h),
      fun h => nt (by linear_combination -h)⟩
  have bl : ∀ e∈((A ×ˢ Icc 1 N).filter (fun e => e.1+e.2 ∈ A ∧ e.1+2*e.2 ∈ A)), e∉((((A ×ˢ Icc 1 N).filter (fun e => e.1+e.2 ∈ A ∧ e.1+2*e.2 ∈ A))).filter (fun e => ¬m ∣ e.2)) → ∀ f : ZMod m → ZMod p, ¬
      (f (D e.1) ∈ G e.1 ∧ f (D (e.1+e.2)) ∈ G (e.1+e.2) ∧
      f (D (e.1+2*e.2)) ∈ G (e.1+2*e.2)) := by
    rintro ⟨a,t⟩ he hn f ⟨hx,hy,hz⟩
    have hdiv : m ∣ t := by by_contra h; exact hn (mem_filter.mpr ⟨he,h⟩)
    have ht := (mem_Icc.mp (mem_product.mp (mem_filter.mp he).1).2)
    obtain ⟨k,rfl⟩ := hdiv
    have hp : 0<k := by by_contra! h; rw [show k=0 by omega] at ht; simp at ht
    have hk : k<p := by
      by_contra! h
      exact (not_lt_of_ge (Nat.mul_le_mul_left m h)) (lt_of_le_of_lt ht.2 hN)
    have hkn : (k:ZMod p) ≠ 0 := fun h =>
      (Nat.not_dvd_of_pos_of_lt hp hk) ((ZMod.natCast_eq_zero_iff k p).mp h)
    have hm' : 0 < m := NeZero.pos m
    have nextResidue (j : ℕ) : D (a+m*j) = D a := by simp [D]
    have quotient (j : ℕ) : u (a+m*j) = u a + (j:ZMod p) := by
      simp [u,Nat.add_mul_div_left _ _ hm']
    have ht2 : 2*(m*k)=m*(2*k) := by ring
    have xv := (memG _ _).mp hx
    have yv := (memG _ _).mp hy
    have zv := (memG _ _).mp hz
    dsimp only at xv yv zv
    rw [nextResidue,quotient] at yv
    rw [ht2,nextResidue,quotient] at zv
    exact hC _ xv _ hkn ⟨by simpa [add_assoc] using yv,by simpa [add_assoc] using zv⟩
  obtain ⟨f,hf⟩ := mask_profile A (((A ×ˢ Icc 1 N).filter (fun e => e.1+e.2 ∈ A ∧ e.1+2*e.2 ∈ A))) (((((A ×ˢ Icc 1 N).filter (fun e => e.1+e.2 ∈ A ∧ e.1+2*e.2 ∈ A))).filter (fun e => ¬m ∣ e.2))) D G
    Prod.fst (fun w=>w.1+w.2) (fun w=>w.1+2*w.2) C.card (card_pos.mpr hc) ha
    (filter_subset _ _) sizes rb bl N K (by simpa using budget)
  refine ⟨_,filter_subset _ _,hf.1,_,?_,hf.2⟩
  intro a t ht hx hy hz
  have hz' := mem_filter.mp hz
  have hy' := mem_filter.mp hy
  have hx' := mem_filter.mp hx
  have hN' := (mem_Icc.mp (hs hz'.1)).2
  exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_product.mpr ⟨hx'.1,mem_Icc.mpr ⟨ht,by omega⟩⟩,
    hy'.1,hz'.1⟩,hx'.2,hy'.2,hz'.2⟩

end
end Fiber142

namespace Fiber142
open Finset
noncomputable section

private theorem residues3 (a t c : ℕ) (hc : c<3) (hx : a%3 ≠ c)
    (hy : (a+t)%3 ≠ c) (hz : (a+2*t)%3 ≠ c) : 3 ∣ t := by
  rw [Nat.add_mod] at hy
  rw [show (a+2*t)%3 = (a%3+2*(t%3))%3 by omega] at hz
  have hu := Nat.mod_lt a (by decide : 0<3)
  have hv := Nat.mod_lt t (by decide : 0<3)
  apply Nat.dvd_of_mod_eq_zero
  generalize a%3 = u at *
  generalize t%3 = v at *
  interval_cases u <;> interval_cases v <;> interval_cases c <;> simp_all

private theorem four_of_delete (S : Finset ℕ) (d : ℕ) :
    ∃ c<3, 2*S.card ≤ 3*(S.filter (fun x => x/d%3 ≠ c)).card := by
  have hs := card_eq_sum_card_fiberwise (s := S) (t := range 3) (f := fun x => x/d%3)
    (fun x _ => mem_range.mpr (Nat.mod_lt _ (by decide)))
  simp [sum_range_succ] at hs
  by_contra! h
  have h0 := h 0 (by decide)
  have h1 := h 1 (by decide)
  have h2 := h 2 (by decide)
  have e0 := card_filter_add_card_filter_not (s:=S) (fun x => x/d%3=0)
  have e1 := card_filter_add_card_filter_not (s:=S) (fun x => x/d%3=1)
  have e2 := card_filter_add_card_filter_not (s:=S) (fun x => x/d%3=2)
  simp only [ne_eq] at *
  omega

theorem band_model {A S : Finset ℕ} {N d m p : ℕ} [NeZero m] [NeZero p]
    (hm : Odd m) (C : Finset (ZMod p)) (hC : (∀ v ∈ C, ∀ w : ZMod p, w ≠ 0 → ¬(v+w ∈ C ∧ v+2*w ∈ C))) (hc : C.Nonempty)
    (hs : A ⊆ Icc 1 N) (ha : A.Nonempty) (ss : S⊆A) (hsz : A.card ≤ 2*S.card)
    (hd : 0 < d) (hN : N < m*p) (hden : (A.card:ℚ) ≤ N*((C.card:ℚ)/p)^2)
    (hfew : (((((((S ×ˢ Icc 1 N).filter (fun e => e.1+e.2 ∈ S ∧ e.1+2*e.2 ∈ S))).filter (fun e => ¬m ∣ e.2))).filter (fun e => ¬(d ∣ e.2 ∧ ¬3*d ∣ e.2)))).card ≤ N) : (∃ B ⊆ A, B.Nonempty ∧ ∃ (d : ℕ) (φ : ℕ → Fin d → ℤ) (E : Finset (ℕ × ℕ)),
    Set.InjOn φ (B : Set ℕ) ∧
    (∀ a t : ℕ, 0 < t → a ∈ B → a+t ∈ B → a+2*t ∈ B →
      (¬∀ i, φ a i+φ (a+2*t) i = 2*φ (a+t) i) → (a,t)∈E) ∧
    A.card^3*((B.image (fun x => ∑ i, (φ x i)^2)).card)^2*(B.card+E.card) ≤ 54*N*B.card^3) := by
  classical
  obtain ⟨c,hc3,hc'⟩ := four_of_delete S d
  let U := S.filter (fun a => a/d%3 ≠ c)
  have hsub : U ⊆ A := (filter_subset _ _).trans ss
  have hsz' : A.card ≤ 3*U.card := hsz.trans hc'
  have hApos := card_pos.mpr ha
  have hune : U.Nonempty := card_pos.mp (by omega)
  have hf : ((((U ×ˢ Icc 1 N).filter (fun e => e.1+e.2 ∈ U ∧ e.1+2*e.2 ∈ U))).filter (fun e => ¬m ∣ e.2)) ⊆ ((((((S ×ˢ Icc 1 N).filter (fun e => e.1+e.2 ∈ S ∧ e.1+2*e.2 ∈ S))).filter (fun e => ¬m ∣ e.2))).filter (fun e => ¬(d ∣ e.2 ∧ ¬3*d ∣ e.2))) := by
    rintro ⟨a,t⟩ he
    obtain ⟨hP,ht⟩ := mem_filter.mp he
    obtain ⟨hw,hy,hz⟩ := mem_filter.mp hP
    obtain ⟨hx,hi⟩ := mem_product.mp hw
    obtain ⟨hx,hx'⟩ := mem_filter.mp hx
    obtain ⟨hy,hy'⟩ := mem_filter.mp hy
    obtain ⟨hz,hz'⟩ := mem_filter.mp hz
    refine mem_filter.mpr ⟨mem_filter.mpr ⟨mem_filter.mpr ⟨mem_product.mpr ⟨hx,hi⟩,hy,hz⟩,ht⟩,?_⟩
    change ¬(d ∣ t ∧ ¬3*d ∣ t)
    rintro ⟨⟨k,hk⟩,hnd⟩
    change t = d*k at hk
    change _/d%3 ≠ c at hx' hy' hz'
    dsimp at hx' hy' hz'
    rw [hk,Nat.add_mul_div_left _ _ hd] at hy'
    rw [hk,show 2*(d*k)=d*(2*k) by ring,Nat.add_mul_div_left _ _ hd] at hz'
    obtain ⟨j,hj⟩ := residues3 (a/d) k c hc3 hx' hy' hz'
    apply hnd
    exact ⟨j,by rw [hk,hj]; ring⟩
  have cap : (((((U ×ˢ Icc 1 N).filter (fun e => e.1+e.2 ∈ U ∧ e.1+2*e.2 ∈ U))).filter (fun e => ¬m ∣ e.2))).card ≤ N := (card_le_card hf).trans hfew
  have ucard : (U.card:ℚ) ≤ A.card := by exact_mod_cast card_le_card hsub
  obtain ⟨B,hbu,hb,E,hcover,hcost⟩ := residue_profile (K:=2) hm C hC hc (hsub.trans hs)
    hune hN (by
      have hf' : ((((((U ×ˢ Icc 1 N).filter (fun e => e.1+e.2 ∈ U ∧ e.1+2*e.2 ∈ U))).filter (fun e => ¬m ∣ e.2))).card:ℚ) ≤ N := by exact_mod_cast cap
      have hp := mul_le_mul_of_nonneg_left hf' (sq_nonneg ((C.card:ℚ)/p))
      nlinarith)
  have hba := hbu.trans hsub
  obtain ⟨dim,φ,hi,he,ho⟩ :=
    OMA.R_Erdos142_erdos_142_variants_lower_R2_H1_R1_H2_R2_H1_R2_H1_R2_H2_R1.unit_sphere_model
      E (hba.trans hs) hb hcover
  refine ⟨B,hba,hb,dim,φ,E,hi,he,?_⟩
  rw [ho]
  simp only [one_pow,mul_one]
  calc
    _ ≤ (3*U.card)^3*(B.card+E.card) := Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hsz' 3)
    _ = 27*(U.card^3*(B.card+E.card)) := by ring
    _ ≤ 27*(2*N*B.card^3) := Nat.mul_le_mul_left _ hcost
    _ = _ := by ring

end
end Fiber142

namespace OMA.R_Erdos142_erdos_142_variants_lower_R2_H1_R1_H2_R2_H1_R2_H1_R2_H2_R1_H1_R1

open Finset Erdos142

/-- Some ternary valuation class contains more than N progressions. Every admissible quotient mask still leaves many progressions after any single layer is removed from each large subset. -/
def H1 : Prop :=
  ∃ K : ℕ, ∀ (N : ℕ) (A : Finset ℕ), 0 < N → A ⊆ Finset.Icc 1 N →
    (A : Set ℕ).IsAPOfLengthFree 4 →
    (∀ t M : ℕ, 0 < M → M < N →
      N * (A ∩ Finset.Icc (t + 1) (t + M)).card ^ 3 < M * A.card ^ 3) →
    N < ((A ×ˢ Finset.Icc 1 N).filter (fun p => p.1 + p.2 ∈ A ∧ p.1 + 2 * p.2 ∈ A)).card →
    ((A ×ˢ A).image (fun p => p.1 + p.2)).card ^ 2 ≤ N * A.card →
    N < A.card ^ 2 →
    N < A.card ^ 3 →
    4 * A.card < ((A ×ˢ A).image (fun p => p.1 + p.2)).card →
    16 * A.card < N →
    (Erdos142.r 3 N) ^ 2 < N * A.card →
    N < ((A ×ˢ Finset.Icc 1 N).filter
      (fun p => p.1 + p.2 ∈ A ∧ p.1 + 2 * p.2 ∈ A ∧ 3 ∣ p.2)).card →
    (∀ S ⊆ A, A.card ≤ 2*S.card → ∀ (m p d : ℕ) [NeZero m] [NeZero p], Odd m →
    ∀ C : Finset (ZMod p), (∀ v ∈ C, ∀ w : ZMod p, w ≠ 0 → ¬(v+w ∈ C ∧ v+2*w ∈ C)) → C.Nonempty → 0 < d → N < m*p →
    (A.card:ℚ) ≤ N*((C.card:ℚ)/p)^2 → N < (((((((S ×ˢ Icc 1 N).filter (fun e => e.1+e.2 ∈ S ∧ e.1+2*e.2 ∈ S))).filter (fun e => ¬m ∣ e.2))).filter (fun e => ¬(d ∣ e.2 ∧ ¬3*d ∣ e.2)))).card) → (∃ j : ℕ, N < ((((A ×ˢ Icc 1 N).filter (fun e => e.1+e.2 ∈ A ∧ e.1+2*e.2 ∈ A))).filter (fun e => (3^j ∣ e.2 ∧ ¬3*(3^j) ∣ e.2))).card) →
    ∃ B ⊆ A, B.Nonempty ∧ ∃ (d : ℕ) (φ : ℕ → Fin d → ℤ) (E : Finset (ℕ × ℕ)),
    Set.InjOn φ (B : Set ℕ) ∧
    (∀ a t : ℕ, 0 < t → a ∈ B → a+t ∈ B → a+2*t ∈ B →
      (¬∀ i, φ a i+φ (a+2*t) i = 2*φ (a+t) i) → (a,t)∈E) ∧
    A.card^3*((B.image (fun x => ∑ i, (φ x i)^2)).card)^2*(B.card+E.card) ≤ K*N*B.card^3

/-- Each ternary valuation class contains at most N progressions. Every admissible quotient mask still leaves many progressions after any single layer is removed from each large subset. -/
def H2 : Prop :=
  ∃ K : ℕ, ∀ (N : ℕ) (A : Finset ℕ), 0 < N → A ⊆ Finset.Icc 1 N →
    (A : Set ℕ).IsAPOfLengthFree 4 →
    (∀ t M : ℕ, 0 < M → M < N →
      N * (A ∩ Finset.Icc (t + 1) (t + M)).card ^ 3 < M * A.card ^ 3) →
    N < ((A ×ˢ Finset.Icc 1 N).filter (fun p => p.1 + p.2 ∈ A ∧ p.1 + 2 * p.2 ∈ A)).card →
    ((A ×ˢ A).image (fun p => p.1 + p.2)).card ^ 2 ≤ N * A.card →
    N < A.card ^ 2 →
    N < A.card ^ 3 →
    4 * A.card < ((A ×ˢ A).image (fun p => p.1 + p.2)).card →
    16 * A.card < N →
    (Erdos142.r 3 N) ^ 2 < N * A.card →
    N < ((A ×ˢ Finset.Icc 1 N).filter
      (fun p => p.1 + p.2 ∈ A ∧ p.1 + 2 * p.2 ∈ A ∧ 3 ∣ p.2)).card →
    (∀ S ⊆ A, A.card ≤ 2*S.card → ∀ (m p d : ℕ) [NeZero m] [NeZero p], Odd m →
    ∀ C : Finset (ZMod p), (∀ v ∈ C, ∀ w : ZMod p, w ≠ 0 → ¬(v+w ∈ C ∧ v+2*w ∈ C)) → C.Nonempty → 0 < d → N < m*p →
    (A.card:ℚ) ≤ N*((C.card:ℚ)/p)^2 → N < (((((((S ×ˢ Icc 1 N).filter (fun e => e.1+e.2 ∈ S ∧ e.1+2*e.2 ∈ S))).filter (fun e => ¬m ∣ e.2))).filter (fun e => ¬(d ∣ e.2 ∧ ¬3*d ∣ e.2)))).card) → ¬(∃ j : ℕ, N < ((((A ×ˢ Icc 1 N).filter (fun e => e.1+e.2 ∈ A ∧ e.1+2*e.2 ∈ A))).filter (fun e => (3^j ∣ e.2 ∧ ¬3*(3^j) ∣ e.2))).card) →
    ∃ B ⊆ A, B.Nonempty ∧ ∃ (d : ℕ) (φ : ℕ → Fin d → ℤ) (E : Finset (ℕ × ℕ)),
    Set.InjOn φ (B : Set ℕ) ∧
    (∀ a t : ℕ, 0 < t → a ∈ B → a+t ∈ B → a+2*t ∈ B →
      (¬∀ i, φ a i+φ (a+2*t) i = 2*φ (a+t) i) → (a,t)∈E) ∧
    A.card^3*((B.image (fun x => ∑ i, (φ x i)^2)).card)^2*(B.card+E.card) ≤ K*N*B.card^3

theorem main : H1 → H2 → OMA.R_Erdos142_erdos_142_variants_lower_R2_H1_R1_H2_R2_H1_R2_H1_R2_H2_R1.H1 := by
  classical
  rintro ⟨K,h1⟩ ⟨L,h2⟩
  refine ⟨max 54 (max K L),?_⟩
  intro N A hN ha hfree hflat htr hsum hsq hcube hdoub hsp hbeh h3
  have hne : A.Nonempty := card_pos.mp (by by_contra! h; simp [show A.card=0 by omega] at hsq)
  have liftK (k : ℕ) (hk : k ≤ max 54 (max K L)) (h : (∃ B ⊆ A, B.Nonempty ∧ ∃ (d : ℕ) (φ : ℕ → Fin d → ℤ) (E : Finset (ℕ × ℕ)),
    Set.InjOn φ (B : Set ℕ) ∧
    (∀ a t : ℕ, 0 < t → a ∈ B → a+t ∈ B → a+2*t ∈ B →
      (¬∀ i, φ a i+φ (a+2*t) i = 2*φ (a+t) i) → (a,t)∈E) ∧
    A.card^3*((B.image (fun x => ∑ i, (φ x i)^2)).card)^2*(B.card+E.card) ≤ k*N*B.card^3)) :
      (∃ B ⊆ A, B.Nonempty ∧ ∃ (d : ℕ) (φ : ℕ → Fin d → ℤ) (E : Finset (ℕ × ℕ)),
    Set.InjOn φ (B : Set ℕ) ∧
    (∀ a t : ℕ, 0 < t → a ∈ B → a+t ∈ B → a+2*t ∈ B →
      (¬∀ i, φ a i+φ (a+2*t) i = 2*φ (a+t) i) → (a,t)∈E) ∧
    A.card^3*((B.image (fun x => ∑ i, (φ x i)^2)).card)^2*(B.card+E.card) ≤ (max 54 (max K L))*N*B.card^3) := by
    obtain ⟨B,hb,hn,d,φ,E,hi,he,hh⟩ := h
    exact ⟨B,hb,hn,d,φ,E,hi,he,hh.trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right N hk))⟩
  by_cases hhard : (∀ S ⊆ A, A.card ≤ 2*S.card → ∀ (m p d : ℕ) [NeZero m] [NeZero p], Odd m →
    ∀ C : Finset (ZMod p), (∀ v ∈ C, ∀ w : ZMod p, w ≠ 0 → ¬(v+w ∈ C ∧ v+2*w ∈ C)) → C.Nonempty → 0 < d → N < m*p →
    (A.card:ℚ) ≤ N*((C.card:ℚ)/p)^2 → N < (((((((S ×ˢ Icc 1 N).filter (fun e => e.1+e.2 ∈ S ∧ e.1+2*e.2 ∈ S))).filter (fun e => ¬m ∣ e.2))).filter (fun e => ¬(d ∣ e.2 ∧ ¬3*d ∣ e.2)))).card)
  · by_cases hspike : (∃ j : ℕ, N < ((((A ×ˢ Icc 1 N).filter (fun e => e.1+e.2 ∈ A ∧ e.1+2*e.2 ∈ A))).filter (fun e => (3^j ∣ e.2 ∧ ¬3*(3^j) ∣ e.2))).card)
    · exact liftK K ((le_max_left K L).trans (le_max_right _ _))
        (h1 N A hN ha hfree hflat htr hsum hsq hcube hdoub hsp hbeh h3 hhard hspike)
    · exact liftK L ((le_max_right K L).trans (le_max_right _ _))
        (h2 N A hN ha hfree hflat htr hsum hsq hcube hdoub hsp hbeh h3 hhard hspike)
  · push Not at hhard
    obtain ⟨S,hs,hsize,m,p,d,hmn,hpn,hm,C,hC,hcn,hd,hh,hden,hrest⟩ := hhard
    exact liftK 54 (le_max_left _ _)
      (Fiber142.band_model hm C (fun v hv w hw h => hC v hv w hw h.1 h.2) hcn ha hne hs hsize hd hh hden (by push Not; exact hrest))

end OMA.R_Erdos142_erdos_142_variants_lower_R2_H1_R1_H2_R2_H1_R2_H1_R2_H2_R1_H1_R1
