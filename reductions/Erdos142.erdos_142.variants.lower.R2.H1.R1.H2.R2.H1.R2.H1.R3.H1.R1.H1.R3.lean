import OMAReductions.R_Erdos142_erdos_142_variants_lower_R2_H1_R1_H2_R2_H1_R2_H1_R3_H1_R1
import Mathlib

/-!
# Separated parallel progressions in reflected sum fibres

For a set U, let F(s) consist of points a in U whose reflection s-a
also lies in U. Its lower half L(s) contains the a with 2a ≤ s.
A progression of positive spacing d in L(s) corresponds to two
progressions of the same spacing in U. Their starts a,b satisfy
a+b+2d=s and a+2d≤b. Equality would give a four-term progression.
Thus each such pair has six distinct points and disjoint spans.

Write W(U) for the sum of |L(s)| cubed and P(U) for the count of these
separated pairs. H1 gives the counting identities and a chart whenever
a nonempty subfamily U has enough cubic mass and few separated pairs.
H2 asks for a chart only when P(A)>|A|² and every concentrated
subfamily has many such pairs. The last theorem proves equivalence
with the assigned popular-difference case.

The unit-sphere chart is from merged PR #50785. The four-progression
characterization follows merged PR #51023.
-/

namespace OMA.R_Erdos142_erdos_142_variants_lower_R2_H1_R1_H2_R2_H1_R2_H1_R3_H1_R1_H1_R3
open Finset

/-- Counting and chart selection on arbitrary subfamilies. -/
def H1 : Prop :=
  let fibre (A : Finset ℕ) (s : ℕ) := A.filter (fun a => a ≤ s ∧ s-a∈A)
  let starts (A : Finset ℕ) (d : ℕ) := A.filter (fun a => a+d∈A ∧ a+2*d∈A)
  let sums (A : Finset ℕ) := (A ×ˢ A).image (fun ab => ab.1+ab.2)
  let triples (A : Finset ℕ) (N : ℕ) := (A ×ˢ Icc 1 N).filter
    (fun p => p.1+p.2∈A ∧ p.1+2*p.2∈A)
  let lower (A : Finset ℕ) (s : ℕ) := (fibre A s).filter (fun a => 2*a ≤ s)
  let distant (A : Finset ℕ) (d : ℕ) := (starts A d ×ˢ starts A d).filter
    (fun ab => ab.1+2*d < ab.2)
  let W (U : Finset ℕ) := ∑ s∈sums U,(lower U s).card^3
  let P (U : Finset ℕ) (N : ℕ) := ∑ d∈Icc 1 N,(distant U d).card
  let Chart (A : Finset ℕ) (N K : ℕ) : Prop :=
    ∃ B ⊆ A, B.Nonempty ∧ ∃ (d : ℕ) (φ : ℕ → Fin d → ℤ) (E : Finset (ℕ × ℕ)),
      Set.InjOn φ (B : Set ℕ) ∧
      (∀ a t : ℕ, 0<t → a∈B → a+t∈B → a+2*t∈B →
        (¬ ∀ i, φ a i+φ (a+2*t) i=2*φ (a+t) i) → (a,t)∈E) ∧
      A.card^3 * (B.image (fun x => ∑ i,(φ x i)^2)).card^2 * (B.card+E.card)
        ≤ K*N*B.card^3
  (∀ (A : Finset ℕ) (N : ℕ),
    (∑ s∈sums A,(triples (fibre A s) N).card)=∑ d∈Icc 1 N,(starts A d).card^2) ∧
  (∀ (A : Finset ℕ) (N : ℕ), (A : Set ℕ).IsAPOfLengthFree 4 →
    (∑ s∈sums A,(triples (lower A s) N).card)=P A N) ∧
  (∀ (A : Finset ℕ) (N : ℕ), A.Nonempty →
    A.card^7 ≤ N*((((A ×ˢ A) ×ˢ (A ×ˢ A)).filter
      (fun q => q.1.1+q.1.2=q.2.1+q.2.2)).card)^2 → A.card^5 ≤ 8*N*W A) ∧
  (∀ (A U : Finset ℕ) (N K : ℕ), A⊆Icc 1 N → (A : Set ℕ).IsAPOfLengthFree 4 →
    U⊆A → U.Nonempty → A.card^3*U.card^2 ≤ K*N*W U →
    A.card^3*P U N ≤ K*N*W U → Chart A N (2*K))

/-- The inverse problem on sets where every concentrated subfamily contains
many separated parallel progressions. -/
def H2 : Prop :=
  let fibre (A : Finset ℕ) (s : ℕ) := A.filter (fun a => a ≤ s ∧ s-a∈A)
  let starts (A : Finset ℕ) (d : ℕ) := A.filter (fun a => a+d∈A ∧ a+2*d∈A)
  let sums (A : Finset ℕ) := (A ×ˢ A).image (fun ab => ab.1+ab.2)
  let lower (A : Finset ℕ) (s : ℕ) := (fibre A s).filter (fun a => 2*a ≤ s)
  let distant (A : Finset ℕ) (d : ℕ) := (starts A d ×ˢ starts A d).filter
    (fun ab => ab.1+2*d < ab.2)
  let W (U : Finset ℕ) := ∑ s∈sums U,(lower U s).card^3
  let P (U : Finset ℕ) (N : ℕ) := ∑ d∈Icc 1 N,(distant U d).card
  ∃ K : ℕ, ∀ (N : ℕ) (A : Finset ℕ) (t : ℕ), 0 < N → A ⊆ Finset.Icc 1 N →
    (A : Set ℕ).IsAPOfLengthFree 4 →
    (∀ u M : ℕ, 0 < M → M < N →
      N * (A ∩ Finset.Icc (u + 1) (u + M)).card ^ 3 < M * A.card ^ 3) →
    10 * N < ((A ×ˢ Finset.Icc 1 N).filter
      (fun p => p.1 + p.2 ∈ A ∧ p.1 + 2 * p.2 ∈ A)).card →
    ((A ×ˢ A).image (fun p => p.1 + p.2)).card ^ 2 ≤ N * A.card →
    4 * N < A.card ^ 3 →
    A.card ^ 7 ≤ N * (((A ×ˢ A) ×ˢ (A ×ˢ A)).filter
      (fun q => q.1.1 + q.1.2 = q.2.1 + q.2.2)).card ^ 2 →
    (Erdos142.r 3 N) ^ 2 < N * A.card →
    t ∈ Finset.Icc 1 N →
    A.card ^ 3 < 4 * N * (A.filter (fun a => a + t ∈ A)).card ^ 2 →
    (∀ a ∈ A.filter (fun a => a + t ∈ A),
      a + 2 * t ∉ A.filter (fun a => a + t ∈ A)) →
    4 * (A.filter (fun a => a + t ∈ A)).card <
      (((A.filter (fun a => a + t ∈ A)) ×ˢ Finset.Icc 1 N).filter
        (fun p => p.1 + p.2 ∈ A.filter (fun a => a + t ∈ A) ∧
          p.1 + 2 * p.2 ∈ A.filter (fun a => a + t ∈ A))).card →
    A.card^2 < P A N →
    (∀ U⊆A, U.Nonempty → A.card^3*U.card^2 ≤ 8*N*W U →
      8*N*W U < A.card^3*P U N) →
    ∃ B ⊆ A, B.Nonempty ∧ ∃ (d : ℕ) (φ : ℕ → Fin d → ℤ) (E : Finset (ℕ × ℕ)),
      Set.InjOn φ (B : Set ℕ) ∧
      (∀ a s : ℕ, 0 < s → a ∈ B → a + s ∈ B → a + 2 * s ∈ B →
        (¬ ∀ i, φ a i + φ (a + 2 * s) i = 2 * φ (a + s) i) → (a, s) ∈ E) ∧
      A.card ^ 3 * ((B.image (fun x => ∑ i, (φ x i) ^ 2)).card) ^ 2 * (B.card + E.card) ≤
        K * N * B.card ^ 3

theorem reflected_fibre_bounds : H1 := by
  classical
  let fibre (A : Finset ℕ) (s : ℕ) := A.filter (fun a => a ≤ s ∧ s-a∈A)
  let starts (A : Finset ℕ) (d : ℕ) := A.filter (fun a => a+d∈A ∧ a+2*d∈A)
  let sums (A : Finset ℕ) := (A ×ˢ A).image (fun ab => ab.1+ab.2)
  let triples (A : Finset ℕ) (N : ℕ) := (A ×ˢ Icc 1 N).filter
    (fun p => p.1+p.2∈A ∧ p.1+2*p.2∈A)
  let lower (A : Finset ℕ) (s : ℕ) := (fibre A s).filter (fun a => 2*a ≤ s)
  let distant (A : Finset ℕ) (d : ℕ) := (starts A d ×ˢ starts A d).filter
    (fun ab => ab.1+2*d < ab.2)
  let W (U : Finset ℕ) := ∑ s∈sums U,(lower U s).card^3
  let P (U : Finset ℕ) (N : ℕ) := ∑ d∈Icc 1 N,(distant U d).card
  let Chart (A : Finset ℕ) (N K : ℕ) : Prop :=
    ∃ B ⊆ A, B.Nonempty ∧ ∃ (d : ℕ) (φ : ℕ → Fin d → ℤ) (E : Finset (ℕ × ℕ)),
      Set.InjOn φ (B : Set ℕ) ∧
      (∀ a t : ℕ, 0<t → a∈B → a+t∈B → a+2*t∈B →
        (¬ ∀ i, φ a i+φ (a+2*t) i=2*φ (a+t) i) → (a,t)∈E) ∧
      A.card^3 * (B.image (fun x => ∑ i,(φ x i)^2)).card^2 * (B.card+E.card)
        ≤ K*N*B.card^3
  -- Project pairs of a prescribed sum onto their first coordinate.
  have fibre_card (A : Finset ℕ) (s : ℕ) :
      (fibre A s).card=((A ×ˢ A).filter (fun ab => ab.1+ab.2=s)).card := by
    apply card_bij' (fun a _ => (a,s-a)) (fun ab _ => ab.1)
    · intro a ha
      obtain ⟨ma,le,b⟩ := mem_filter.mp ha
      exact mem_filter.mpr ⟨mem_product.mpr ⟨ma,b⟩,by dsimp; omega⟩
    · rintro ⟨a,b⟩ hab
      obtain ⟨h,e⟩ := mem_filter.mp hab
      obtain ⟨ma,mb⟩ := mem_product.mp h
      change a+b=s at e
      exact mem_filter.mpr ⟨ma,by omega,by simpa only [show s-a=b by omega] using mb⟩
    · intros; rfl
    · rintro ⟨a,b⟩ h
      have eq : a+b=s := (mem_filter.mp h).2
      exact Prod.ext rfl (by change s-a=b; omega)
  -- Reflect the last point of a progression to obtain the start of its partner.
  have reflected_starts (A : Finset ℕ) (s d : ℕ) :
      (starts (fibre A s) d).card =
        ((starts A d ×ˢ starts A d).filter (fun ab => ab.1+ab.2+2*d=s)).card := by
    apply card_bij' (fun a _ => (a,s-(a+2*d))) (fun ab _ => ab.1)
    · intro a ha
      simp only [starts,fibre,mem_filter] at ha
      obtain ⟨⟨a0,_,b2⟩,⟨a1,_,b1⟩,a2,le,b0⟩ := ha
      let b := s-(a+2*d)
      have eb : a+b+2*d=s := by dsimp [b]; omega
      have hb : b∈starts A d := mem_filter.mpr ⟨b0,
        (show b+d=s-(a+d) by omega) ▸ b1,(show b+2*d=s-a by omega) ▸ b2⟩
      exact mem_filter.mpr ⟨mem_product.mpr ⟨mem_filter.mpr ⟨a0,a1,a2⟩,hb⟩,eb⟩
    · rintro ⟨a,b⟩ hab
      obtain ⟨h,e⟩ := mem_filter.mp hab
      change a+b+2*d=s at e
      obtain ⟨⟨a0,a1,a2⟩,b0,b1,b2⟩ := by
        simpa only [mem_product,starts,mem_filter] using h
      simp only [starts,fibre,mem_filter]
      exact ⟨⟨a0,by omega,(show s-a=b+2*d by omega) ▸ b2⟩,
        ⟨a1,by omega,(show s-(a+d)=b+d by omega) ▸ b1⟩,
        a2,by omega,(show s-(a+2*d)=b by omega) ▸ b0⟩
    · intros; rfl
    · rintro ⟨a,b⟩ hab
      have e : a+b+2*d=s := (mem_filter.mp hab).2
      exact Prod.ext rfl (by change s-(a+2*d)=b; omega)
  have fixed_spacing (A : Finset ℕ) (d : ℕ) :
      (∑ s∈sums A,(starts (fibre A s) d).card)=(starts A d).card^2 := by
    classical
    simp only [reflected_starts]
    let P := starts A d ×ˢ starts A d
    let g (ab : ℕ×ℕ) := ab.1+ab.2+2*d
    have maps (ab) (h : ab∈P) : g ab∈sums A := by
      obtain ⟨ha,hb⟩ := mem_product.mp h
      have hmem : (ab.1,ab.2+2*d)∈A ×ˢ A := mem_product.mpr ⟨(mem_filter.mp ha).1,(mem_filter.mp hb).2.2⟩
      have inSum := mem_image_of_mem (fun z : ℕ×ℕ => z.1+z.2) hmem
      simpa only [sums,g,Nat.add_assoc] using inSum
    have eq := card_eq_sum_card_fiberwise (f:=g) maps
    simpa only [P,g,card_product,pow_two] using eq.symm
  have all_triples (A : Finset ℕ) (N : ℕ) :
      (triples A N).card=∑ d∈Icc 1 N,(starts A d).card := by
    classical
    simp only [triples,starts,card_eq_sum_ones,sum_filter,sum_product]
    rw [sum_comm]
  have parallel_identity (A : Finset ℕ) (N : ℕ) :
      (∑ s∈sums A,(triples (fibre A s) N).card)=∑ d∈Icc 1 N,(starts A d).card^2 := by
    simp only [all_triples]
    rw [sum_comm]
    exact sum_congr rfl fun d _ => fixed_spacing A d
  -- The first two moments count all ordered pairs and the additive energy.
  have first_moment (A : Finset ℕ) : (∑ s∈sums A,(fibre A s).card)=A.card^2 := by
    simp only [fibre_card,sums]
    rw [←card_eq_sum_card_fiberwise (s:=A ×ˢ A) (fun ab hab => mem_image_of_mem (fun ab : ℕ×ℕ => ab.1+ab.2) hab)]
    simp [pow_two]
  have energy_moment (A : Finset ℕ) :
      (((A ×ˢ A) ×ˢ (A ×ˢ A)).filter (fun q => q.1.1+q.1.2=q.2.1+q.2.2)).card =
        ∑ s∈sums A,(fibre A s).card^2 := by
    classical
    let P := A ×ˢ A
    let f (ab : ℕ×ℕ) := ab.1+ab.2
    let U := (P ×ˢ P).filter (fun q => f q.1=f q.2)
    change U.card=_
    rw [card_eq_sum_card_fiberwise (s:=U) (t:=sums A) (f:=fun q => f q.1)
      (fun q h => mem_image_of_mem f (mem_product.mp (mem_filter.mp h).1).1)]
    apply sum_congr rfl
    intro s _
    let T := P.filter (fun ab => f ab=s)
    have eq : U.filter (fun q => f q.1=s)=T ×ˢ T := by
      ext q
      simp only [U,T,mem_product,mem_filter]
      grind
    rw [eq,card_product,fibre_card,pow_two]
  -- Use one basis vector for each selected point, as in PR #50785.
  have fit_subset {N K : ℕ} {A B : Finset ℕ} (bounded : A⊆Icc 1 N) (sub : B⊆A)
      (ne : B.Nonempty) (budget : A.card^3*(B.card+(triples B N).card)≤K*N*B.card^3) : Chart A N K := by
    have cover (a d : ℕ) (hd : 0<d) (ha : a∈B) (hb : a+d∈B) (hc : a+2*d∈B) :
        (a,d)∈triples B N := by
      have endBound := (mem_Icc.mp (bounded (sub hc))).2
      exact mem_filter.mpr ⟨mem_product.mpr ⟨ha,mem_Icc.mpr ⟨hd,by omega⟩⟩,hb,hc⟩
    obtain ⟨d,φ,inj,exceptions,palette⟩ :=
      OMA.R_Erdos142_erdos_142_variants_lower_R2_H1_R1_H2_R2_H1_R2_H1_R3_H1_R1.unit_sphere_model
        (triples B N) (sub.trans bounded) ne cover
    exact ⟨B,sub,ne,d,φ,triples B N,inj,exceptions,by simpa only [palette,one_pow,mul_one] using budget⟩
  -- Discard empty fibres before selecting a pointwise bound from the sum.
  have select_fibre {N K : ℕ} {A I : Finset ℕ} (F : ℕ → Finset ℕ)
      (bounded : A⊆Icc 1 N) (real : ∃ i∈I,(F i).Nonempty) (sub : ∀ i∈I,F i⊆A)
      (budget : A.card^3*((∑ s∈I,(F s).card)+(∑ s∈I,(triples (F s) N).card)) ≤
        K*N*(∑ s∈I,(F s).card^3)) : Chart A N K := by
    classical
    let J := I.filter (fun s => (F s).Nonempty)
    have ne : J.Nonempty := by obtain ⟨i,hi,exists_mem⟩ := real; exact ⟨i,mem_filter.mpr ⟨hi,exists_mem⟩⟩
    have remove (f : Finset ℕ → ℕ) (zero : f ∅=0) : (∑ s∈J,f (F s))=∑ s∈I,f (F s) := by
      apply sum_subset (filter_subset _ _)
      intro i hi out
      have empty : F i=∅ := not_nonempty_iff_eq_empty.mp (fun h => out (mem_filter.mpr ⟨hi,h⟩))
      rw [empty,zero]
    have sums_ok : (∑ s∈J,A.card^3*((F s).card+(triples (F s) N).card))≤∑ s∈J,K*N*(F s).card^3 := by
      rw [←mul_sum,←mul_sum,sum_add_distrib,remove (fun B => B.card) (by simp),
        remove (fun B => (triples B N).card) (by simp [triples]),remove (fun B => B.card^3) (by simp)]
      exact budget
    obtain ⟨s,hs,fit⟩ := exists_le_of_sum_le ne sums_ok
    exact fit_subset bounded (sub s (mem_filter.mp hs).1) (mem_filter.mp hs).2 fit
  have energy_cube (A : Finset ℕ) :
      ((((A ×ˢ A) ×ˢ (A ×ˢ A)).filter (fun q => q.1.1+q.1.2=q.2.1+q.2.2)).card)^2 ≤
        A.card^2*(∑ s∈sums A,(fibre A s).card^3) := by
    rw [energy_moment,←first_moment]
    apply sum_sq_le_sum_mul_sum_of_sq_le_mul _ (fun _ _ => Nat.zero_le _) (fun _ _ => Nat.zero_le _)
    intro s _
    exact le_of_eq (by ring)
  -- Reflection maps the upper half injectively to the lower half.
  have cardinal_double (A : Finset ℕ) (s : ℕ) : (fibre A s).card≤2*(lower A s).card := by
    classical
    let f (a : ℕ) := s-a
    have cover : fibre A s ⊆ lower A s ∪ (lower A s).image f := by
      intro a ha
      obtain ⟨ma,le,mb⟩ := mem_filter.mp ha
      by_cases left : 2*a ≤ s
      · exact mem_union_left _ (mem_filter.mpr ⟨ha,left⟩)
      · apply mem_union_right
        refine mem_image.mpr ⟨s-a,mem_filter.mpr ⟨mem_filter.mpr ⟨mb,by omega,?_⟩,by omega⟩,?_⟩
        · rwa [show s-(s-a)=a by omega]
        · dsimp [f]; omega
    have c := (card_le_card cover).trans (card_union_le _ _)
    have hi : ((lower A s).image f).card≤(lower A s).card := card_image_le
    omega
  have lower_reflection (A : Finset ℕ) (s d : ℕ) :
      (starts (lower A s) d).card =
        ((starts A d ×ˢ starts A d).filter (fun ab => ab.1+2*d≤ab.2 ∧ ab.1+ab.2+2*d=s)).card := by
    apply card_bij' (fun a _ => (a,s-(a+2*d))) (fun ab _ => ab.1)
    · intro a ha
      simp only [starts,lower,fibre,mem_filter] at ha
      obtain ⟨⟨⟨a0,_,b2⟩,_⟩,⟨⟨a1,_,b1⟩,_⟩,⟨a2,le,b0⟩,l⟩ := ha
      let b := s-(a+2*d)
      have eq : a+b+2*d=s := by dsimp [b]; omega
      have bs : b∈starts A d := mem_filter.mpr ⟨b0,
        (show b+d=s-(a+d) by omega) ▸ b1,(show b+2*d=s-a by omega) ▸ b2⟩
      exact mem_filter.mpr ⟨mem_product.mpr ⟨mem_filter.mpr ⟨a0,a1,a2⟩,bs⟩,by change a+2*d≤b; omega,eq⟩
    · rintro ⟨a,b⟩ hab
      obtain ⟨h,le,eq⟩ := mem_filter.mp hab
      change a+2*d≤b at le
      change a+b+2*d=s at eq
      obtain ⟨⟨a0,a1,a2⟩,b0,b1,b2⟩ := by simpa only [starts,mem_filter,mem_product] using h
      simp only [starts,lower,fibre,mem_filter]
      exact ⟨⟨⟨a0,by omega,(show s-a=b+2*d by omega) ▸ b2⟩,by omega⟩,
        ⟨⟨a1,by omega,(show s-(a+d)=b+d by omega) ▸ b1⟩,by omega⟩,
        ⟨a2,by omega,(show s-(a+2*d)=b by omega) ▸ b0⟩,by omega⟩
    · intros; rfl
    · rintro ⟨a,b⟩ hab
      have eq : a+b+2*d=s := (mem_filter.mp hab).2.2
      exact Prod.ext rfl (by change s-(a+2*d)=b; omega)
  -- This finite progression characterization is from PR #51023.
  have no_ap4 {D : Finset ℕ} (hD : (D : Set ℕ).IsAPOfLengthFree 4)
      {u t : ℕ} (ht : 0 < t) (h0 : u ∈ D) (h1 : u + t ∈ D) (h2 : u + 2 * t ∈ D)
      (h3 : u + 3 * t ∈ D) : False := by
    let f : ℕ → ℕ := fun i => u + i * t
    let T : Finset ℕ := (Finset.range 4).image f
    have hf : Function.Injective f := fun i j hij =>
      Nat.eq_of_mul_eq_mul_right ht (Nat.add_left_cancel hij)
    have hT : ((T : Finset ℕ) : Set ℕ) = {u + n • t | (n : ℕ) (_ : (n : ℕ∞) < (4 : ℕ∞))} := by
      ext x
      simp [T, f]
    have hcard : T.card = 4 := by simp [T, Finset.card_image_of_injective _ hf]
    have hsub : (T : Set ℕ) ⊆ (D : Set ℕ) := by
      intro x hx
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hx
      have hi4 : i < 4 := Finset.mem_range.mp hi
      interval_cases i
      · simpa [f] using h0
      · simpa [f] using h1
      · simpa [f] using h2
      · simpa [f] using h3
    have hk : (1 : ℕ∞) < (4 : ℕ∞) := by norm_num
    exact hk.not_ge (hD _ hsub ⟨u, t, by simp [hcard], hT⟩)
  have strict_gap {A : Finset ℕ} (free : (A : Set ℕ).IsAPOfLengthFree 4)
      {a b d : ℕ} (hd : 0<d) (ha : a∈starts A d) (hb : b∈starts A d)
      (gap : a+2*d≤b) : a+2*d<b := by
    by_contra no
    have eq : b=a+2*d := by omega
    obtain ⟨a0,a1,a2⟩ := mem_filter.mp ha
    have next := (mem_filter.mp hb).2.1
    exact no_ap4 free hd a0 a1 a2 ((show a+3*d=b+d by omega) ▸ next)
  have far_spacing (A : Finset ℕ) (free : (A : Set ℕ).IsAPOfLengthFree 4)
      {d : ℕ} (hd : 0<d) : (∑ s∈sums A,(starts (lower A s) d).card)=(distant A d).card := by
    classical
    let g (ab : ℕ×ℕ) := ab.1+ab.2+2*d
    have maps (ab) (ha : ab∈distant A d) : g ab∈sums A := by
      obtain ⟨a,b⟩ := mem_product.mp (mem_filter.mp ha).1
      have h : (ab.1,ab.2+2*d) ∈ A ×ˢ A := mem_product.mpr ⟨(mem_filter.mp a).1,(mem_filter.mp b).2.2⟩
      simpa only [sums,g,Nat.add_assoc] using mem_image_of_mem (fun z : ℕ×ℕ => z.1+z.2) h
    rw [card_eq_sum_card_fiberwise (f:=g) maps]
    apply sum_congr rfl
    intro s _
    rw [lower_reflection]
    congr 1
    ext ab
    simp only [distant,g,mem_filter,mem_product]
    constructor
    · rintro ⟨⟨ha,hb⟩,gap,eq⟩
      exact ⟨⟨⟨ha,hb⟩,strict_gap free hd ha hb gap⟩,eq⟩
    · rintro ⟨⟨hab,gap⟩,eq⟩
      exact ⟨hab,gap.le,eq⟩
  -- Cauchy–Schwarz and reflection transfer the ambient energy to the lower halves.
  have own_mass {A : Finset ℕ} {N : ℕ} (ne : A.Nonempty)
      (energy : A.card^7 ≤ N*((((A ×ˢ A) ×ˢ (A ×ˢ A)).filter
        (fun q => q.1.1+q.1.2=q.2.1+q.2.2)).card)^2) :
      A.card^5 ≤ 8*N*∑ s∈sums A,(lower A s).card^3 := by
    let W := ∑ s∈sums A,(lower A s).card^3
    have cube : (∑ s∈sums A,(fibre A s).card^3)≤8*W := by
      dsimp [W]
      rw [mul_sum]
      apply sum_le_sum
      intro s _
      simpa only [mul_pow,show (2:ℕ)^3=8 by decide] using Nat.pow_le_pow_left (cardinal_double A s) 3
    have bound : A.card^7 ≤ N*(A.card^2*(8*W)) :=
      energy.trans (Nat.mul_le_mul_left N ((energy_cube A).trans (Nat.mul_le_mul_left _ cube)))
    exact Nat.le_of_mul_le_mul_left
      (show A.card^2*A.card^5≤A.card^2*(8*N*W) by convert bound using 1 <;> ring)
      (pow_pos (card_pos.mpr ne) _)
  have family_chart {A U : Finset ℕ} {N K : ℕ}
      (bounded : A⊆Icc 1 N) (free : (A : Set ℕ).IsAPOfLengthFree 4)
      (sub : U⊆A) (ne : U.Nonempty)
      (mass : A.card^3*U.card^2 ≤ K*N*(∑ s∈sums U,(lower U s).card^3))
      (few : A.card^3*(∑ d∈Icc 1 N,(distant U d).card) ≤ K*N*(∑ s∈sums U,(lower U s).card^3)) :
      Chart A N (2*K) := by
    have freeU : (U : Set ℕ).IsAPOfLengthFree 4 := fun T hT h => free T (hT.trans sub) h
    have count : (∑ s∈sums U,(triples (lower U s) N).card)=(∑ d∈Icc 1 N,(distant U d).card) := by
      simp only [all_triples]
      rw [sum_comm]
      exact sum_congr rfl fun d hd => far_spacing U freeU (mem_Icc.mp hd).1
    have small : (∑ s∈sums U,(lower U s).card)≤U.card^2 := by
      rw [←first_moment]
      exact sum_le_sum fun s _ => card_le_card (filter_subset _ _)
    refine select_fibre (I:=sums U) (lower U) bounded ?_ ?_ ?_
    · obtain ⟨a,ha⟩ := ne
      refine ⟨a+a,mem_image.mpr ⟨(a,a),mem_product.mpr ⟨ha,ha⟩,rfl⟩,a,mem_filter.mpr
        ⟨mem_filter.mpr ⟨ha,by omega,by simpa using ha⟩,by omega⟩⟩
    · intro s _
      exact (filter_subset _ _).trans ((filter_subset _ _).trans sub)
    · rw [count,mul_add]
      have le := Nat.add_le_add ((Nat.mul_le_mul_left (A.card^3) small).trans mass) few
      convert le using 1; ring
  refine ⟨parallel_identity,?_,fun A N ne energy => own_mass ne energy,
    fun A U N K hA free sub ne mass few => family_chart hA free sub ne mass few⟩
  intro A N free
  change (∑ s∈sums A,(triples (lower A s) N).card) = ∑ d∈Icc 1 N,(distant A d).card
  simp only [all_triples]
  rw [sum_comm]
  exact sum_congr rfl fun d hd => far_spacing A free (mem_Icc.mp hd).1

theorem main : H1 → H2 → OMA.R_Erdos142_erdos_142_variants_lower_R2_H1_R1_H2_R2_H1_R2_H1_R3_H1_R1.H1 := by
  classical
  intro facts residual
  obtain ⟨K,chart⟩ := residual
  let fibre (A : Finset ℕ) (s : ℕ) := A.filter (fun a => a ≤ s ∧ s-a∈A)
  let starts (A : Finset ℕ) (d : ℕ) := A.filter (fun a => a+d∈A ∧ a+2*d∈A)
  let sums (A : Finset ℕ) := (A ×ˢ A).image (fun ab => ab.1+ab.2)
  let lower (A : Finset ℕ) (s : ℕ) := (fibre A s).filter (fun a => 2*a ≤ s)
  let distant (A : Finset ℕ) (d : ℕ) := (starts A d ×ˢ starts A d).filter
    (fun ab => ab.1+2*d < ab.2)
  let W (U : Finset ℕ) := ∑ s∈sums U,(lower U s).card^3
  let P (U : Finset ℕ) (N : ℕ) := ∑ d∈Icc 1 N,(distant U d).card
  let Chart (A : Finset ℕ) (N K : ℕ) : Prop :=
    ∃ B ⊆ A, B.Nonempty ∧ ∃ (d : ℕ) (φ : ℕ → Fin d → ℤ) (E : Finset (ℕ × ℕ)),
      Set.InjOn φ (B : Set ℕ) ∧
      (∀ a t : ℕ, 0<t → a∈B → a+t∈B → a+2*t∈B →
        (¬ ∀ i, φ a i+φ (a+2*t) i=2*φ (a+t) i) → (a,t)∈E) ∧
      A.card^3 * (B.image (fun x => ∑ i,(φ x i)^2)).card^2 * (B.card+E.card)
        ≤ K*N*B.card^3
  have monotone (A : Finset ℕ) (N u v : ℕ) (le : u≤v) (fit : Chart A N u) : Chart A N v := by
    obtain ⟨B,sub,ne,d,φ,E,inj,bad,budget⟩ := fit
    exact ⟨B,sub,ne,d,φ,E,inj,bad,budget.trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right N le))⟩
  refine ⟨max K 16,?_⟩
  intro N A t Npos bounded free intervals many doubling dense energy behrend shift popular excluded rich
  have ne : A.Nonempty := card_pos.mp (Nat.pos_of_ne_zero (by intro zero; rw [zero] at dense; norm_num at dense))
  obtain ⟨_,_,own,select⟩ := facts
  by_cases high : ∀ U⊆A, U.Nonempty → A.card^3*U.card^2 ≤ 8*N*W U →
      8*N*W U < A.card^3*P U N
  · have mass : A.card^3*A.card^2 ≤ 8*N*W A := by
      convert own A N ne energy using 1; ring
    have gap := high A (Subset.rfl) ne mass
    have necessary : A.card^2 < P A N := by
      by_contra! low
      have h := Nat.mul_le_mul_left (A.card^3) low
      omega
    exact monotone A N K _ (le_max_left _ _)
      (chart N A t Npos bounded free intervals many doubling dense energy behrend shift popular excluded rich necessary high)
  · push Not at high
    obtain ⟨U,sub,un,mass,few⟩ := high
    exact monotone A N 16 _ (le_max_right _ _)
      (select A U N 8 bounded free sub un mass few)

/-- The concentrated six-point case is necessary and sufficient. -/
theorem residual_iff : OMA.R_Erdos142_erdos_142_variants_lower_R2_H1_R1_H2_R2_H1_R2_H1_R3_H1_R1.H1 ↔ H2 := by
  constructor
  · rintro ⟨K,h⟩
    refine ⟨K,?_⟩
    intro N A t Npos bounded free intervals many doubling dense energy behrend shift popular excluded rich _ _
    exact h N A t Npos bounded free intervals many doubling dense energy behrend shift popular excluded rich
  · exact main reflected_fibre_bounds

end OMA.R_Erdos142_erdos_142_variants_lower_R2_H1_R1_H2_R2_H1_R2_H1_R3_H1_R1_H1_R3
