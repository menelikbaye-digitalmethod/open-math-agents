import OMAReductions.R_CongruentNumber_Tunnell_even_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1
import Mathlib


/-! The norm quotient of the restricted local product is the product of its unrestricted norm indices. Each such local index is its place stabilizer order. -/

namespace OMA.R_CongruentNumber_Tunnell_even_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1

section

open NumberField IsDedekindDomain
open scoped NumberField TensorProduct Classical

def H1 : Prop :=
  (
∀(D N:Type)[Field D][NumberField D][Field N][NumberField N][Algebra D N]
   [FiniteDimensional D N][IsGalois D N](g:Gal(N/D)),(∀s,s∈Subgroup.zpowers g) →
   let G:=Gal(N/D)
   let V:=HeightOneSpectrum (𝓞 D)
   let W:=HeightOneSpectrum (𝓞 N)
   let F(v:V):=v.adicCompletion D
   let o(B:Type)[CommRing B][Algebra D B](v:V)(e:B→F v)(x:B⊗[D]N):=∀(w:W),w.asIdeal.LiesOver v.asIdeal →
    ∀(m:F v→+*w.adicCompletion N)(f:B⊗[D]N→+*w.adicCompletion N),Continuous m →
    (∀d:D,m (algebraMap D _ d)=algebraMap N _ (algebraMap D N d)) →
    (∀a:B,∀b:N,f (a ⊗ₜ[D] b)=m (e a)*algebraMap N _ b) → f x∈w.adicCompletionIntegers N
   let a(B:Type)[CommRing B][Algebra D B](s:G):=Units.mapEquiv (Algebra.TensorProduct.congr (AlgEquiv.refl (R:=B) (A₁:=B)) s).toMulEquiv
   let t(v:V)(x:(F v⊗[D]N)ˣ):=o (F v) v id x.val ∧ o (F v) v id x.inv
   let n(v:V)(x:(F v⊗[D]N)ˣ):=∏s:G,a (F v) s x
   let b(v:V)(x:(F v⊗[D]N)ˣ):=a (F v) g x/x
   ∀v:V,(∀w:W,w.asIdeal.LiesOver v.asIdeal → w.asIdeal.ramificationIdx (𝓞 D)=1) →
   ∀x:(F v⊗[D]N)ˣ,t v x →
    (b v x=1 → ∃y,t v y ∧ n v y=x) ∧ (n v x=1 → ∃y,t v y ∧ b v y=x)
)

end

section

open NumberField IsDedekindDomain
open scoped NumberField TensorProduct Classical

def H2 : Prop :=
  (
∀(D N:Type)[Field D][NumberField D][Field N][NumberField N][Algebra D N]
   [FiniteDimensional D N][IsGalois D N](g:Gal(N/D)),(∀s,s∈Subgroup.zpowers g) →
   let G:=Gal(N/D)
   let V:=HeightOneSpectrum (𝓞 D)
   let W:=HeightOneSpectrum (𝓞 N)
   let F(v:V):=v.adicCompletion D
   let o(B:Type)[CommRing B][Algebra D B](v:V)(e:B→F v)(x:B⊗[D]N):=∀(w:W),w.asIdeal.LiesOver v.asIdeal →
    ∀(m:F v→+*w.adicCompletion N)(f:B⊗[D]N→+*w.adicCompletion N),Continuous m →
    (∀d:D,m (algebraMap D _ d)=algebraMap N _ (algebraMap D N d)) →
    (∀a:B,∀b:N,f (a ⊗ₜ[D] b)=m (e a)*algebraMap N _ b) → f x∈w.adicCompletionIntegers N
   let a(B:Type)[CommRing B][Algebra D B](s:G):=Units.mapEquiv (Algebra.TensorProduct.congr (AlgEquiv.refl (R:=B) (A₁:=B)) s).toMulEquiv
   let t(v:V)(x:(F v⊗[D]N)ˣ):=o (F v) v id x.val ∧ o (F v) v id x.inv
   let n(v:V)(x:(F v⊗[D]N)ˣ):=∏s:G,a (F v) s x
   let b(v:V)(x:(F v⊗[D]N)ˣ):=a (F v) g x/x
   let A:=AdeleRing (𝓞 D) D
   let T:=A⊗[D]N
   let d(P:Type)[Field P][Algebra D P]:=(Units.map (Algebra.norm P (S:=P⊗[D]N))).range.index
   ∀(R:Finset V)(J:Subgroup Tˣ),(∀v:V,v∉R → ∀x:(F v⊗[D]N)ˣ,t v x →
    (b v x=1 → ∃y,t v y ∧ n v y=x) ∧ (n v x=1 → ∃y,t v y ∧ b v y=x)) →
   (∀x:Tˣ,x∈J ↔ ∀v:V,v∉R → o A v (fun a=>a.2 v) x.val ∧ o A v (fun a=>a.2 v) x.inv) →
   ∃ β:MulDistribMulAction G J,letI:=β; (∀s:G,∀x:J,(s•x).val=a A s x.val) ∧
   let b(s:G):J→*J:=MulDistribMulAction.toMonoidEnd G J s
   let n:J→*J:=∏s:G,b s
   let t:=b g / MonoidHom.id J
   t.range.relIndex n.ker=1 ∧ n.range.relIndex t.ker=(∏w:InfinitePlace D,d w.Completion)*∏v:↥R,d (F v.val)
)

end

section

open NumberField IsDedekindDomain
open scoped NumberField TensorProduct Classical

def H3 : Prop :=
  (
∀(F:Type)[Field F][ValuativeRel F][TopologicalSpace F][IsNonarchimedeanLocalField F]
   (Y:Type)[Field Y][Algebra F Y][FiniteDimensional F Y][IsGalois F Y][IsCyclic Gal(Y/F)],
   (Units.map (Algebra.norm F (S:=Y))).range.index=Module.finrank F Y
)

end

section

open NumberField IsDedekindDomain
open scoped NumberField TensorProduct Classical

def H4 : Prop :=
  (
(∀(F:Type)[Field F][ValuativeRel F][TopologicalSpace F][IsNonarchimedeanLocalField F]
   (Y:Type)[Field Y][Algebra F Y][FiniteDimensional F Y][IsGalois F Y][IsCyclic Gal(Y/F)],
   (Units.map (Algebra.norm F (S:=Y))).range.index=Module.finrank F Y) →
  ∀(D N:Type)[Field D][NumberField D][Field N][NumberField N][Algebra D N]
   [FiniteDimensional D N][IsGalois D N](g:Gal(N/D)),(∀s,s∈Subgroup.zpowers g) →
   let G:=Gal(N/D)
   let V:=HeightOneSpectrum (𝓞 D)
   let W:=HeightOneSpectrum (𝓞 N)
   let p(s:G):=HeightOneSpectrum.equivOfRingEquiv (RingOfIntegers.mapAlgEquiv s).toRingEquiv
   let d(F:Type)[Field F][Algebra D F]:=(Units.map (Algebra.norm F (S:=F⊗[D]N))).range.index
   ∀(R:Finset V)(S:Finset W),(∀w:W,w∈S ↔ ∃v∈R,w.asIdeal.LiesOver v.asIdeal) →
   let X:=InfinitePlace N ⊕ ↥S
   ∃ z:MulAction G X, letI:=z; letI:Fintype (MulAction.orbitRel.Quotient G X):=Fintype.ofFinite _
   (∀s:G,∀w:InfinitePlace N,s•(Sum.inl w:X)=Sum.inl (s•w)) ∧
   (∀s:G,∀w:↥S,Sum.map id Subtype.val (s•(Sum.inr w:X))=Sum.inr (p s w.val)) ∧
   (∏w:InfinitePlace D,d w.Completion)*∏v:↥R,d (v.val.adicCompletion D)=∏t:MulAction.orbitRel.Quotient G X,Nat.card (MulAction.stabilizer G t.out)
)

end

end OMA.R_CongruentNumber_Tunnell_even_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1

section
open NumberField IsDedekindDomain
open scoped NumberField TensorProduct Classical

 
namespace OMA.R_CongruentNumber_Tunnell_even_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1
open NumberField IsDedekindDomain
open scoped NumberField TensorProduct Classical
noncomputable section



set_option maxHeartbeats 2400000 in
theorem deriveSupportedNormLocalDegrees : (
∀(D N:Type)[Field D][NumberField D][Field N][NumberField N][Algebra D N]
   [FiniteDimensional D N][IsGalois D N](g:Gal(N/D)),(∀s,s∈Subgroup.zpowers g) →
   let G:=Gal(N/D)
   let V:=HeightOneSpectrum (𝓞 D)
   let W:=HeightOneSpectrum (𝓞 N)
   let A:=AdeleRing (𝓞 D) D
   let T:=A⊗[D]N
   let o(v:V)(x:T):=∀(w:W),w.asIdeal.LiesOver v.asIdeal →
    ∀(m:v.adicCompletion D→+*w.adicCompletion N)(f:T→+*w.adicCompletion N),Continuous m →
    (∀d:D,m (algebraMap D _ d)=algebraMap N _ (algebraMap D N d)) →
    (∀a:A,∀b:N,f (a ⊗ₜ[D] b)=m (a.2 v)*algebraMap N _ b) → f x∈w.adicCompletionIntegers N
   let a(s:G):=Units.mapEquiv (Algebra.TensorProduct.congr (AlgEquiv.refl (R:=A) (A₁:=A)) s).toMulEquiv
   let d(F:Type)[Field F][Algebra D F]:=(Units.map (Algebra.norm F (S:=F⊗[D]N))).range.index
   ∀(R:Finset V)(J:Subgroup Tˣ),(∀v:V,v∉R → ∀w:W,w.asIdeal.LiesOver v.asIdeal → w.asIdeal.ramificationIdx (𝓞 D)=1) →
   (∀x:Tˣ,x∈J ↔ ∀v:V,v∉R → o v x.val ∧ o v x.inv) →
   ∃ β:MulDistribMulAction G J,letI:=β; (∀s:G,∀x:J,(s•x).val=a s x.val) ∧
   let b(s:G):J→*J:=MulDistribMulAction.toMonoidEnd G J s
   let n:J→*J:=∏s:G,b s
   let t:=b g / MonoidHom.id J
   t.range.relIndex n.ker=1 ∧ n.range.relIndex t.ker=(∏w:InfinitePlace D,d w.Completion)*∏v:↥R,d (v.val.adicCompletion D)
) → (
∀(D N:Type)[Field D][NumberField D][Field N][NumberField N][Algebra D N]
   [FiniteDimensional D N][IsGalois D N](g:Gal(N/D)),(∀s,s∈Subgroup.zpowers g) →
   let G:=Gal(N/D)
   let V:=HeightOneSpectrum (𝓞 D)
   let W:=HeightOneSpectrum (𝓞 N)
   let p(s:G):=HeightOneSpectrum.equivOfRingEquiv (RingOfIntegers.mapAlgEquiv s).toRingEquiv
   let d(F:Type)[Field F][Algebra D F]:=(Units.map (Algebra.norm F (S:=F⊗[D]N))).range.index
   ∀(R:Finset V)(S:Finset W),(∀w:W,w∈S ↔ ∃v∈R,w.asIdeal.LiesOver v.asIdeal) →
   let X:=InfinitePlace N ⊕ ↥S
   ∃ z:MulAction G X, letI:=z; letI:Fintype (MulAction.orbitRel.Quotient G X):=Fintype.ofFinite _
   (∀s:G,∀w:InfinitePlace N,s•(Sum.inl w:X)=Sum.inl (s•w)) ∧
   (∀s:G,∀w:↥S,Sum.map id Subtype.val (s•(Sum.inr w:X))=Sum.inr (p s w.val)) ∧
   (∏w:InfinitePlace D,d w.Completion)*∏v:↥R,d (v.val.adicCompletion D)=∏t:MulAction.orbitRel.Quotient G X,Nat.card (MulAction.stabilizer G t.out)
) → OMA.R_CongruentNumber_Tunnell_even_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.H4 := by
  intro supported places D N _ _ _ _ _ _ _ g gen
  dsimp only
  intro R S J above ram actual
  obtain ⟨j,ha,hb,hp⟩:=places D N g gen R S above
  obtain ⟨β,he,hm,hz⟩:=supported D N g gen R J ram actual
  refine ⟨j,ha,hb,β,he,?_,?_,?_⟩
  · rw [hz,hp]
    apply Finset.prod_pos
    intro t _
    exact Nat.card_pos
  · rw [hm]
    decide
  · rw [hm,one_mul]
    exact hz.trans hp

end
end OMA.R_CongruentNumber_Tunnell_even_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1

end

section
open NumberField IsDedekindDomain
open scoped NumberField TensorProduct Classical

 
namespace OMA.R_CongruentNumber_Tunnell_even_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H1_R1
open NumberField IsDedekindDomain
open scoped NumberField TensorProduct Classical
noncomputable section



set_option maxHeartbeats 2400000 in
theorem deriveUnramifiedTensorAssembly : (
∀(D N:Type)[Field D][NumberField D][Field N][NumberField N][Algebra D N]
   [FiniteDimensional D N][IsGalois D N](g:Gal(N/D)),(∀s,s∈Subgroup.zpowers g) →
   let G:=Gal(N/D)
   let V:=HeightOneSpectrum (𝓞 D)
   let W:=HeightOneSpectrum (𝓞 N)
   let F(v:V):=v.adicCompletion D
   let o(B:Type)[CommRing B][Algebra D B](v:V)(e:B→F v)(x:B⊗[D]N):=∀(w:W),w.asIdeal.LiesOver v.asIdeal →
    ∀(m:F v→+*w.adicCompletion N)(f:B⊗[D]N→+*w.adicCompletion N),Continuous m →
    (∀d:D,m (algebraMap D _ d)=algebraMap N _ (algebraMap D N d)) →
    (∀a:B,∀b:N,f (a ⊗ₜ[D] b)=m (e a)*algebraMap N _ b) → f x∈w.adicCompletionIntegers N
   let a(B:Type)[CommRing B][Algebra D B](s:G):=Units.mapEquiv (Algebra.TensorProduct.congr (AlgEquiv.refl (R:=B) (A₁:=B)) s).toMulEquiv
   let t(v:V)(x:(F v⊗[D]N)ˣ):=o (F v) v id x.val ∧ o (F v) v id x.inv
   let n(v:V)(x:(F v⊗[D]N)ˣ):=∏s:G,a (F v) s x
   let b(v:V)(x:(F v⊗[D]N)ˣ):=a (F v) g x/x
   ∀v:V,(∀w:W,w.asIdeal.LiesOver v.asIdeal → w.asIdeal.ramificationIdx (𝓞 D)=1) →
   ∀x:(F v⊗[D]N)ˣ,t v x →
    (b v x=1 → ∃y,t v y ∧ n v y=x) ∧ (n v x=1 → ∃y,t v y ∧ b v y=x)
) → (
∀(D N:Type)[Field D][NumberField D][Field N][NumberField N][Algebra D N]
   [FiniteDimensional D N][IsGalois D N](g:Gal(N/D)),(∀s,s∈Subgroup.zpowers g) →
   let G:=Gal(N/D)
   let V:=HeightOneSpectrum (𝓞 D)
   let W:=HeightOneSpectrum (𝓞 N)
   let F(v:V):=v.adicCompletion D
   let o(B:Type)[CommRing B][Algebra D B](v:V)(e:B→F v)(x:B⊗[D]N):=∀(w:W),w.asIdeal.LiesOver v.asIdeal →
    ∀(m:F v→+*w.adicCompletion N)(f:B⊗[D]N→+*w.adicCompletion N),Continuous m →
    (∀d:D,m (algebraMap D _ d)=algebraMap N _ (algebraMap D N d)) →
    (∀a:B,∀b:N,f (a ⊗ₜ[D] b)=m (e a)*algebraMap N _ b) → f x∈w.adicCompletionIntegers N
   let a(B:Type)[CommRing B][Algebra D B](s:G):=Units.mapEquiv (Algebra.TensorProduct.congr (AlgEquiv.refl (R:=B) (A₁:=B)) s).toMulEquiv
   let t(v:V)(x:(F v⊗[D]N)ˣ):=o (F v) v id x.val ∧ o (F v) v id x.inv
   let n(v:V)(x:(F v⊗[D]N)ˣ):=∏s:G,a (F v) s x
   let b(v:V)(x:(F v⊗[D]N)ˣ):=a (F v) g x/x
   let A:=AdeleRing (𝓞 D) D
   let T:=A⊗[D]N
   let d(P:Type)[Field P][Algebra D P]:=(Units.map (Algebra.norm P (S:=P⊗[D]N))).range.index
   ∀(R:Finset V)(J:Subgroup Tˣ),(∀v:V,v∉R → ∀x:(F v⊗[D]N)ˣ,t v x →
    (b v x=1 → ∃y,t v y ∧ n v y=x) ∧ (n v x=1 → ∃y,t v y ∧ b v y=x)) →
   (∀x:Tˣ,x∈J ↔ ∀v:V,v∉R → o A v (fun a=>a.2 v) x.val ∧ o A v (fun a=>a.2 v) x.inv) →
   ∃ β:MulDistribMulAction G J,letI:=β; (∀s:G,∀x:J,(s•x).val=a A s x.val) ∧
   let b(s:G):J→*J:=MulDistribMulAction.toMonoidEnd G J s
   let n:J→*J:=∏s:G,b s
   let t:=b g / MonoidHom.id J
   t.range.relIndex n.ker=1 ∧ n.range.relIndex t.ker=(∏w:InfinitePlace D,d w.Completion)*∏v:↥R,d (F v.val)
) → (
∀(D N:Type)[Field D][NumberField D][Field N][NumberField N][Algebra D N]
   [FiniteDimensional D N][IsGalois D N](g:Gal(N/D)),(∀s,s∈Subgroup.zpowers g) →
   let G:=Gal(N/D)
   let V:=HeightOneSpectrum (𝓞 D)
   let W:=HeightOneSpectrum (𝓞 N)
   let A:=AdeleRing (𝓞 D) D
   let T:=A⊗[D]N
   let o(v:V)(x:T):=∀(w:W),w.asIdeal.LiesOver v.asIdeal →
    ∀(m:v.adicCompletion D→+*w.adicCompletion N)(f:T→+*w.adicCompletion N),Continuous m →
    (∀d:D,m (algebraMap D _ d)=algebraMap N _ (algebraMap D N d)) →
    (∀a:A,∀b:N,f (a ⊗ₜ[D] b)=m (a.2 v)*algebraMap N _ b) → f x∈w.adicCompletionIntegers N
   let a(s:G):=Units.mapEquiv (Algebra.TensorProduct.congr (AlgEquiv.refl (R:=A) (A₁:=A)) s).toMulEquiv
   let d(F:Type)[Field F][Algebra D F]:=(Units.map (Algebra.norm F (S:=F⊗[D]N))).range.index
   ∀(R:Finset V)(J:Subgroup Tˣ),(∀v:V,v∉R → ∀w:W,w.asIdeal.LiesOver v.asIdeal → w.asIdeal.ramificationIdx (𝓞 D)=1) →
   (∀x:Tˣ,x∈J ↔ ∀v:V,v∉R → o v x.val ∧ o v x.inv) →
   ∃ β:MulDistribMulAction G J,letI:=β; (∀s:G,∀x:J,(s•x).val=a s x.val) ∧
   let b(s:G):J→*J:=MulDistribMulAction.toMonoidEnd G J s
   let n:J→*J:=∏s:G,b s
   let t:=b g / MonoidHom.id J
   t.range.relIndex n.ker=1 ∧ n.range.relIndex t.ker=(∏w:InfinitePlace D,d w.Completion)*∏v:↥R,d (v.val.adicCompletion D)
) := by
  intro unram glue D N _ _ _ _ _ _ _ g gen
  dsimp only
  intro R J hr hJ
  exact glue D N g gen R J (fun v hv=>unram D N g gen v (hr v hv)) hJ

end
end OMA.R_CongruentNumber_Tunnell_even_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H1_R1

end

section
open NumberField IsDedekindDomain
open scoped NumberField TensorProduct Classical

 
namespace OMA.R_CongruentNumber_Tunnell_even_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1
open NumberField IsDedekindDomain
open scoped NumberField TensorProduct Classical
noncomputable section



set_option maxHeartbeats 2400000 in
theorem deriveSupportedCompletionNormIndex : (
∀(F:Type)[Field F][ValuativeRel F][TopologicalSpace F][IsNonarchimedeanLocalField F]
   (Y:Type)[Field Y][Algebra F Y][FiniteDimensional F Y][IsGalois F Y][IsCyclic Gal(Y/F)],
   (Units.map (Algebra.norm F (S:=Y))).range.index=Module.finrank F Y
) → (
(∀(F:Type)[Field F][ValuativeRel F][TopologicalSpace F][IsNonarchimedeanLocalField F]
   (Y:Type)[Field Y][Algebra F Y][FiniteDimensional F Y][IsGalois F Y][IsCyclic Gal(Y/F)],
   (Units.map (Algebra.norm F (S:=Y))).range.index=Module.finrank F Y) →
  ∀(D N:Type)[Field D][NumberField D][Field N][NumberField N][Algebra D N]
   [FiniteDimensional D N][IsGalois D N](g:Gal(N/D)),(∀s,s∈Subgroup.zpowers g) →
   let G:=Gal(N/D)
   let V:=HeightOneSpectrum (𝓞 D)
   let W:=HeightOneSpectrum (𝓞 N)
   let p(s:G):=HeightOneSpectrum.equivOfRingEquiv (RingOfIntegers.mapAlgEquiv s).toRingEquiv
   let d(F:Type)[Field F][Algebra D F]:=(Units.map (Algebra.norm F (S:=F⊗[D]N))).range.index
   ∀(R:Finset V)(S:Finset W),(∀w:W,w∈S ↔ ∃v∈R,w.asIdeal.LiesOver v.asIdeal) →
   let X:=InfinitePlace N ⊕ ↥S
   ∃ z:MulAction G X, letI:=z; letI:Fintype (MulAction.orbitRel.Quotient G X):=Fintype.ofFinite _
   (∀s:G,∀w:InfinitePlace N,s•(Sum.inl w:X)=Sum.inl (s•w)) ∧
   (∀s:G,∀w:↥S,Sum.map id Subtype.val (s•(Sum.inr w:X))=Sum.inr (p s w.val)) ∧
   (∏w:InfinitePlace D,d w.Completion)*∏v:↥R,d (v.val.adicCompletion D)=∏t:MulAction.orbitRel.Quotient G X,Nat.card (MulAction.stabilizer G t.out)
) → (
∀(D N:Type)[Field D][NumberField D][Field N][NumberField N][Algebra D N]
   [FiniteDimensional D N][IsGalois D N](g:Gal(N/D)),(∀s,s∈Subgroup.zpowers g) →
   let G:=Gal(N/D)
   let V:=HeightOneSpectrum (𝓞 D)
   let W:=HeightOneSpectrum (𝓞 N)
   let p(s:G):=HeightOneSpectrum.equivOfRingEquiv (RingOfIntegers.mapAlgEquiv s).toRingEquiv
   let d(F:Type)[Field F][Algebra D F]:=(Units.map (Algebra.norm F (S:=F⊗[D]N))).range.index
   ∀(R:Finset V)(S:Finset W),(∀w:W,w∈S ↔ ∃v∈R,w.asIdeal.LiesOver v.asIdeal) →
   let X:=InfinitePlace N ⊕ ↥S
   ∃ z:MulAction G X, letI:=z; letI:Fintype (MulAction.orbitRel.Quotient G X):=Fintype.ofFinite _
   (∀s:G,∀w:InfinitePlace N,s•(Sum.inl w:X)=Sum.inl (s•w)) ∧
   (∀s:G,∀w:↥S,Sum.map id Subtype.val (s•(Sum.inr w:X))=Sum.inr (p s w.val)) ∧
   (∏w:InfinitePlace D,d w.Completion)*∏v:↥R,d (v.val.adicCompletion D)=∏t:MulAction.orbitRel.Quotient G X,Nat.card (MulAction.stabilizer G t.out)
) := by
  intro localDegree places
  exact places localDegree

end
end OMA.R_CongruentNumber_Tunnell_even_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1

end

namespace OMA.R_CongruentNumber_Tunnell_even_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1
theorem main : H1 → H2 → H3 → H4 → OMA.R_CongruentNumber_Tunnell_even_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.H4 :=
  fun v1 v2 v3 v4 =>
    (OMA.R_CongruentNumber_Tunnell_even_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.deriveSupportedNormLocalDegrees (OMA.R_CongruentNumber_Tunnell_even_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H1_R1.deriveUnramifiedTensorAssembly v1 v2) (OMA.R_CongruentNumber_Tunnell_even_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1.deriveSupportedCompletionNormIndex v3 v4))
end OMA.R_CongruentNumber_Tunnell_even_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1
