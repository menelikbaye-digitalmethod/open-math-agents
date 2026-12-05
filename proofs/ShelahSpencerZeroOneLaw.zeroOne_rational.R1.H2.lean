import OMAReductions.R_ShelahSpencerZeroOneLaw_zeroOne_rational_R1
import Mathlib.Probability.Combinatorics.BinomialRandomGraph.Defs
import Mathlib.Combinatorics.SetFamily.FourFunctions
/-! Rooted paths for Shelah–Spencer (1988). Graph measure,formulas and tower adapted from @mattdorman,PR #37374 (Apache-2.0). -/
open Nat renaming mul_le_mul_right → natMulR, mul_le_mul_left → natMulL, pow_le_pow_right → natPowR, le_mul_of_pos_right → leMulR, sub_add_cancel → subAdd, le_self_pow → lePow, cast_nonneg → castPos, one_le_two_pow → oneTwoPow, one_le_pow → onePow, lt_two_pow_self → ltTwoPow, div_mul_le_self → divMulLe, mul_le_mul → natMul, le_mul_of_pos_left → leMulL
open MeasureTheory renaming measureReal_biUnion_finset_le → probUnionFin, measureReal_mono → probMono, measure_ne_top → measFinite, measureReal_union_le → probUnion, IsProbabilityMeasure → ProbMeas, measureReal_nonneg → probNonneg
open Fintype renaming card → fcard
open _root_ renaming SimpleGraph → SGraph, Finset → FSet, mul_le_mul_of_nonneg_left → mulLeft, mul_le_mul_of_nonneg_right → mulRight, pow_le_pow_left₀ → powLeft, pow_le_pow_of_le_one → powAnti, unitInterval → UnitI
open ShelahSpencerZeroOneLaw renaming sparseRandomGraph→sparseRG,sparseProbability→sparseP
open Function (Injective)
open SimpleGraph (binomialRandom)
open Finset renaming mem_filter→k0,mem_image→k1,mem_univ→k2,card_le_card→k3,sum_le_sum→k4,mem_sdiff→k5,mem_image_of_mem→k6,card_biUnion_le→k7,mem_biUnion→k8,mem_range→k9,card_univ→k10,card_image_le→k11,mem_insert→k12,mem_product→k13,mem_union_left→k14,mem_union_right→k15,mem_union→k16,mem_erase→k17,card_image_of_injective→k18,mem_powersetCard→k19,sum_nonneg→k20,card_pos→k21,card_union_le→k22,sum_le_sum_of_subset_of_nonneg→k24,disjoint_left→k25,mem_map→k124,mem_inter→k125,card_powerset→k127,mem_singleton→k128,filter_congr→k129,sum_congr→k132,mem_powerset→k133
open Nat renaming cast_pow→k27,mul_comm→k28,mul_assoc→k29,add_mul→k30,cast_ofNat→k33,cast_mul→k36,mul_pos→k37,two_pow_pos→k40,add_le_add→k94
open Set renaming range→k46,mem_toFinset→k47,mem_iUnion₂→k48,disjoint_left→k49,mem_iUnion→k86,PairwiseDisjoint→k87
open Sum renaming elim→k50,inl→k51,inr→k52
open Function renaming Injective→k53,uncurry→k54
open Fintype renaming equivFin→k55,card_fin→k92
open _root_ renaming congrArg→k56,Disjoint→k57,DecidableEq→k58,pow_mul→k59,pow_add→k60,pow_succ→k61,add_le_add→k62,mul_comm→k63,pow_nonneg→k64,pow_pos→k66,mul_nonneg→k67,le_trans→k68,le_rfl→k72,pow_two→k73,le_of_not_gt→k74,mul_assoc→k77,sub_nonneg→k134,add_comm→k135,mul_pow→k137,one_div→k138,mul_one→k141,pow_le_one₀→k144,inv_pow→k145,div_le_iff₀→k146,le_div_iff₀→k147,one_mul→k150
open SimpleGraph renaming binomialRandom→k78
open Or renaming inl→k80,inr→k81
open Fin renaming last→k82,snoc→k83,ext→k84,elim0→k85
open Real renaming exp→k113
open False renaming elim→k115
open Subtype renaming ext→k116,val→k117
open Prod renaming fst→k118,snd→k119
open OMA.R_ShelahSpencerZeroOneLaw_zeroOne_rational_R1 renaming measurableSet_simpleGraph→k123
open scoped Classical
namespace ShelahSpencerH2
section
open Finset
def step (p q i:ℕ):=(i+1)*q/p - i*q/p
def roots (p q i:ℕ):=step p q i - (if i=0 then 0 else 1)
private lemma u2 {p q:ℕ} (hp:0<p) (hpq:p≤q) (i:ℕ):
 0< step p q i:=by
 have h:i*q/p+1≤(i+1)*q/p:=by
  rw [Nat.le_div_iff_mul_le hp,k30,k150,k30,k150]
  exact k94 (divMulLe _ _) hpq
 unfold step
 omega
private lemma step_flow {p q:ℕ} (hp:0<p) (hpq:p≤q) (i:ℕ):
 step p q i*p+((i+1)*q) % p=q+(i*q) % p:=by
 have h:=u2 hp hpq i
 have h':i*q/p≤(i+1)*q/p:=by unfold step at h; omega
 have h₀:=Nat.mod_add_div (i*q) p
 have h₁:=Nat.mod_add_div ((i+1)*q) p
 have hm:(i+1)*q=i*q+q:=by ring
 unfold step
 rw [Nat.sub_mul]
 have a:=natMulR p h'
 rw [k28 p] at h₀ h₁
 omega
def edges (p q:ℕ) (T:FSet ℕ):ℕ→ℕ
 | 0=>0
 | i+1=>edges p q T i+if i∈T then
   roots p q i+(if i≠0∧i-1∈T then 1 else 0) else 0
def selected (T:FSet ℕ) (k:ℕ):=((range k).filter (·∈T)).card
private lemma s200 (T:FSet ℕ) (i:ℕ):
 selected T (i+1)=selected T i+if i∈T then 1 else 0:=by
 classical
 by_cases hi:i∈T <;> simp [selected,range_add_one,filter_insert,hi]
private theorem s52 {p q:ℕ} (hp:0<p) (hpq:p≤q)
 (T:FSet ℕ) (k:ℕ):
 edges p q T k*p+(if k≠0∧k-1∈T then (k*q)%p else 0) ≤
  selected T k*q:=by
 induction k with
 | zero=> simp [edges,selected]
 | succ i ih =>
   have a:=step_flow hp hpq i
   have b:=u2 hp hpq i
   rw [edges,s200]
   have c:i+1≠0:=by omega
   simp only [Nat.add_one_sub_one]
   by_cases hi:i∈T
   · rw [if_pos hi,if_pos hi,if_pos (show i+1≠0∧i∈T from ⟨c,hi⟩)]
     by_cases hprev:i≠0∧i-1∈T
     · rw [if_pos hprev,roots,if_neg hprev.1,subAdd b]
       rw [if_pos hprev] at ih
       simp only [k30,k150] at a ⊢
       omega
     · rw [if_neg hprev,Nat.add_zero,roots]
       rw [if_neg hprev,Nat.add_zero] at ih
       by_cases hz:i=0
       · subst i
         simp at a
         simpa [k30,a,Nat.add_assoc] using
          (show edges p q T 0*p+(step p q 0*p+q % p)≤ selected T 0*q+q by omega)
       · rw [if_neg hz]
         simp only [k30,Nat.sub_mul,k150] at a ⊢
         have h:=Nat.mod_lt (i*q) hp
         have d:p≤ step p q i*p:=by nlinarith
         omega
   · rw [if_neg hi,if_neg hi,if_neg (show ¬ (i+1≠0∧i∈T) from fun h=>hi h.2)]
     simp only [Nat.add_zero]
     omega
private lemma u8 {T:FSet ℕ} {p:ℕ} (h:T⊆range p):
 selected T p=T.card:=by
 unfold selected
 congr 1
 ext i
 simp only [k0]
 exact ⟨And.right,fun hi=>⟨h hi,hi⟩⟩
theorem s215 {p q:ℕ} (hp:0<p) (hpq:p≤q)
 (cop:p.Coprime q) (T:FSet ℕ) (hT:T⊂range p) (hn:T.Nonempty):
 edges p q T p*p<T.card*q:=by
 have h:=s52 hp hpq T p
 rw [u8 hT.le] at h
 have hc:T.card<p:=by simpa using card_lt_card hT
 have hd:¬ p ∣ T.card:=fun d=>(Nat.le_of_dvd (k21.mpr hn) d).not_gt hc
 by_contra! he
 have a:T.card*q=edges p q T p*p:=by omega
 apply hd
 apply cop.dvd_of_dvd_mul_right
 rw [a]
 exact dvd_mul_left _ _
private theorem s51 {p q:ℕ} (hp:0<p) (hpq:p≤q)
 (k:ℕ) (hk:k≤p):edges p q (range p) k=k*q/p:=by
 induction k with
 | zero=> simp [edges]
 | succ i ih =>
   have hi:i<p:=by omega
   have hs:=u2 hp hpq i
   rw [edges,ih (by omega),if_pos (k9.mpr hi)]
   by_cases hz:i=0
   · subst i
     simp [roots,step]
   · have hm:i-1∈range p:=k9.mpr (by omega)
     rw [if_pos ⟨hz,hm⟩,roots,if_neg hz,subAdd hs]
     unfold step at hs ⊢
     omega
theorem edges_all {p q:ℕ} (hp:0<p) (hpq:p≤q):
 edges p q (range p) p=q:=by
 simp [s51 hp hpq p k72,Nat.mul_div_cancel_left _ hp]
theorem s86 {p q:ℕ} (hp:0<p) (hpq:p≤q)
 (cop:p.Coprime q) (T:FSet ℕ) (hT:T⊂range p) (hn:T.Nonempty):
 (p - T.card)*q+1≤(q - edges p q T p)*p:=by
 have h:=s215 hp hpq cop T hT hn
 have hc:T.card<p:=by simpa using card_lt_card hT
 rw [Nat.sub_mul,Nat.sub_mul,k28 q p]
 have hm:=natMulR q hc.le
 omega
end
section
theorem s212 (R p q:ℕ) (hq:0<q)
 (hα:0<(p:ℝ)/q):
 (sparseP (R^q) ((p:ℝ)/q) hα:ℝ) =
  ((R:ℝ)^p)⁻¹:=by
 change ((↑(R^q):ℝ) ^ (- ((p:ℝ)/q)))=_
 rw [k27,Real.rpow_neg (by positivity),
  ← Real.rpow_natCast_mul (castPos R)]
 have h:(q:ℝ)≠0:=by positivity
 rw [show (q:ℝ)*(p/q)=p by field_simp,Real.rpow_natCast]
theorem u14 {R:ℝ} (hR:0<R) (p q:ℕ) (hq:0<q):
 (R^q)^p*(R^p)⁻¹^(q-1)=R^p:=by
 obtain ⟨k,rfl⟩:=Nat.exists_eq_succ_of_ne_zero hq.ne'
 rw [Nat.succ_sub_one,← k59,k28,k59,k61,k145]
 field_simp
open Finset MeasureTheory ProbabilityTheory unitInterval
theorem s151 (n:ℕ) (t:UnitI) (E:FSet (Sym2 (Fin n)))
 (hE:∀ e∈E,¬ e.IsDiag):
 (k78 (Fin n) t).real {G | (E:Set _)⊆G.edgeSet} =
  (t:ℝ)^E.card:=by
 classical
 rw [measureReal_def,SimpleGraph.binomialRandom_eq_map,Measure.map_apply
  SimpleGraph.measurable_fromEdgeSet
  (k123 _),
  setBernoulli_apply']
 let S:=(E:Set (Sym2 (Fin n))).pi (fun _=>({True}:Set Prop))
 have a:((fun f:Sym2 (Fin n)→Prop=>{e | f e}) ⁻¹'
  (SimpleGraph.fromEdgeSet ⁻¹' {G:SGraph (Fin n) | (E:Set _)⊆G.edgeSet}))=S:=by
  ext f
  simp only [S,Set.mem_preimage,Set.mem_ofPred_eq,SimpleGraph.edgeSet_fromEdgeSet,
   Set.mem_pi,Set.mem_singleton_iff,eq_iff_iff,iff_true]
  exact ⟨fun h e he=>(h he).1,fun h e he=>⟨h e he,hE e he⟩⟩
 rw [a]
 dsimp only [S]
 rw [Measure.infinitePi_pi _ (fun _ _=>MeasurableSet.singleton _)]
 simp +contextual [Measure.add_apply,Measure.smul_apply,hE]
end
section
open Finset
abbrev u16:=ℕ ⊕ (ℕ × ℕ)
def u17:ℕ × Option ℕ→Sym2 u16
 | (i,none)=> s(k51 i,k51 (i-1))
 | (i,some j)=> s(k51 i,k52 (i,j))
theorem s225:k53 u17:=by
 rintro ⟨i,a⟩ ⟨j,b⟩ h
 cases a <;> cases b <;> simp_all [u17]
 omega
private def u19 (i:ℕ):Option ℕ ↪ ℕ × Option ℕ:=
 ⟨fun j=>(i,j),fun _ _ h=>k56 k119 h⟩
private def u20 (p q:ℕ) (T:FSet ℕ) (i:ℕ):FSet (Option ℕ):=
 let R:=(range (roots p q i)).image some
 if i≠0∧i-1∈T then insert none R else R
def u21 (p q:ℕ) (T:FSet ℕ):ℕ→FSet (ℕ × Option ℕ)
 | 0=>∅
 | i+1=>u21 p q T i∪(if i∈T then (u20 p q T i).map (u19 i) else ∅)
private lemma token_lt {p q:ℕ} {T:FSet ℕ} {k:ℕ} {b:ℕ × Option ℕ}
 (hb:b∈u21 p q T k):b.1<k:=by
 induction k with
 | zero=> simp [u21] at hb
 | succ i ih =>
   rcases k16.mp hb with hold | hnew
   · exact (ih hold).trans (Nat.lt_succ_self _)
   · split_ifs at hnew with hi
     · obtain ⟨j,_,rfl⟩:=k124.mp hnew
       exact Nat.lt_succ_self _
     · simp at hnew
private lemma card_local (p q:ℕ) (T:FSet ℕ) (i:ℕ):
 (u20 p q T i).card=roots p q i+if i≠0∧i-1∈T then 1 else 0:=by
 have a:=@Option.some_injective ℕ
 by_cases h:i≠0∧i-1∈T <;>
  simp [u20,h,k18 _ a]
theorem card_tokens (p q:ℕ) (T:FSet ℕ) (k:ℕ):
 (u21 p q T k).card=edges p q T k:=by
 induction k with
 | zero=> simp [u21,edges]
 | succ i ih =>
   by_cases hi:i∈T
   · have hd:k57 (u21 p q T i) ((u20 p q T i).map (u19 i)):=by
       rw [k25]
       intro b hb hnew
       obtain ⟨j,_,rfl⟩:=k124.mp hnew
       exact (Nat.lt_irrefl i) (token_lt hb)
     simp [u21,edges,hi,card_union_of_disjoint hd,ih,card_local]
   · simp [u21,edges,hi,ih]
def u25 (p q:ℕ) (T:FSet ℕ):FSet (Sym2 u16):=
 (u21 p q T p).map ⟨u17,s225⟩
theorem s26 (p q:ℕ) (T:FSet ℕ):
 (u25 p q T).card=edges p q T p:=by
 simp [u25,card_tokens]
private theorem s226 {p q:ℕ} {T:FSet ℕ} {k:ℕ} {b:ℕ × Option ℕ}
 (hb:b∈u21 p q T k):¬ (u17 b).IsDiag:=by
 induction k with
 | zero=> simp [u21] at hb
 | succ i ih =>
   rcases k16.mp hb with hold | hnew
   · exact ih hold
   · split_ifs at hnew with hi
     · obtain ⟨j,hj,rfl⟩:=k124.mp hnew
       cases j with
       | some j =>
         change ¬ (u17 (i,some j)).IsDiag
         simp [u17]
       | none =>
         have a:i≠0:=by
          rintro rfl
          simp [u20] at hj
         change ¬ (u17 (i,none)).IsDiag
         simp [u17]
         omega
     · simp at hnew
theorem s135 {p q:ℕ} {T:FSet ℕ} {d:Sym2 u16}
 (hd:d∈u25 p q T):¬ d.IsDiag:=by
 rcases k124.mp hd with ⟨b,hb,rfl⟩
 exact s226 hb
end
section
open FirstOrder Language
abbrev Root (p q:ℕ):=(i:Fin p) × Fin (roots p q i)
noncomputable def s47 (α:Type) [Finite α]:FirstOrder.Language.graph.Formula α:=
 Formula.iInf fun ij:{ij:α × α // ij.1≠ij.2} =>
  (Term.equal (.var ij.val.1) (.var ij.val.2)).not
theorem s174 {α V:Type} [Finite α] (G:SGraph V) (x:α→V):
 @Formula.Realize _ _ G.structure _ (s47 α) x↔k53 x:=by
 let _:=G.structure
 rw [s47,Formula.realize_iInf]
 simp only [Formula.realize_not,Formula.realize_equal,Term.realize_var]
 exact ⟨fun h i j hij=>by by_contra hn; exact h ⟨(i,j),hn⟩ hij,
  fun h ij he=>ij.2 (h he)⟩
private def u32 {α:Type} (i j:α):FirstOrder.Language.graph.Formula α:=
 adj.formula₂ (.var i) (.var j)
private theorem s168 {α V:Type} (G:SGraph V) (x:α→V) (i j:α):
 @Formula.Realize _ _ G.structure _ (u32 i j) x↔G.Adj (x i) (x j):=Iff.rfl
end
section
open Finset
private theorem s106 {p q:ℕ} (hp:1<p) (hpq:p<q):
 0< roots p q (p-1):=by
 have b:(p-1)*q/p<q-1:=by
  rw [Nat.div_lt_iff_lt_mul (by omega)]
  rw [Nat.sub_mul,Nat.sub_mul,k150,k150,k28 p q]
  have h:=natMulR q hp.le
  rw [k150,k28 p q] at h
  omega
 have a:p-1≠0:=by omega
 simp only [roots,step,if_neg a,subAdd (by omega:1≤p),
  Nat.mul_div_cancel_left q (by omega:0<p)]
 omega
end
section
open Finset MeasureTheory
open scoped Classical in
private theorem atoms {n:ℕ} (μ:Measure (SGraph (Fin n))) [IsFiniteMeasure μ]
 (P:SGraph (Fin n)→Prop):
  (∑ G,if P G then μ.real {G} else 0)=μ.real {G | P G}:=by
 classical
 have:MeasurableSingletonClass (SGraph (Fin n)):=
  ⟨fun G=>k123 {G}⟩
 rw [← sum_filter,show (∑ G∈univ.filter P,μ.real {G})=_ from
  sum_measureReal_singleton (μ:=μ) (univ.filter P)]
 congr 1
 ext G
 simp
private theorem s251 {ι:Type*} {n:ℕ} (t:UnitI)
 (A:FSet ι) (E:ι→FSet (Sym2 (Fin n)))
 (hE:∀ i∈A,∀ e∈E i,¬ e.IsDiag):
 let μ:=k78 (Fin n) t
 let N:=fun G:SGraph (Fin n)=>∑ i∈A,
  if (E i:Set _)⊆G.edgeSet then (1:ℝ) else 0
 (∑ G,μ.real {G}*N G) = ∑ i∈A,(t:ℝ)^(E i).card ∧
  (∑ G,μ.real {G}*N G^2) = ∑ i∈A,∑ j∈A,(t:ℝ)^((E i∪E j).card):=by
 classical
 let μ:=k78 (Fin n) t
 let w:=fun G:SGraph (Fin n)=>μ.real {G}
 let I:=fun (D:FSet (Sym2 (Fin n))) (G:SGraph (Fin n)) =>
  if (D:Set _)⊆G.edgeSet then (1:ℝ) else 0
 let N:=fun G=>∑ i∈A,I (E i) G
 have wt (D:FSet (Sym2 (Fin n))) (hd:∀ e∈D,¬e.IsDiag):
  (∑ G,w G*I D G)=(t:ℝ)^D.card:=by
  simpa [I,w,mul_ite] using (atoms μ (fun G=>(D:Set _)⊆G.edgeSet)).trans
   (s151 n t D hd)
 have b:(∑ G,w G*N G) = ∑ i∈A,(t:ℝ)^(E i).card:=by
  simp only [N,mul_sum]
  rw [sum_comm]
  exact k132 rfl fun i hi=>wt _ (hE i hi)
 have c (i j:ι) (G):
  I (E i) G*I (E j) G=I (E i∪E j) G:=by
  simp only [I,coe_union,Set.union_subset_iff]
  split_ifs <;> simp_all
 have a:(∑ G,w G*N G ^ 2) =
  ∑ i∈A,∑ j∈A,(t:ℝ)^((E i∪E j).card):=by
  simp only [N,sq,sum_mul,mul_sum,c]
  rw [sum_comm]
  refine k132 rfl fun i hi=>?_
  rw [sum_comm]
  refine k132 rfl fun j hj=>?_
  rw [union_comm (E j) (E i)]
  apply wt
  intro d hd
  exact (k16.mp hd).elim (hE i hi d) (hE j hj d)
 exact ⟨b,a⟩
end
section
open Finset MeasureTheory
def agree {p m:ℕ} (a b:Fin p→Fin m):=univ.filter (fun i=>a i=b i)
end
section
open Finset
theorem u38 {p q k i:ℕ} {T:FSet ℕ} (b:Option ℕ):
 (i,b)∈u21 p q T k↔i<k∧i∈T ∧
  match b with
  | none=>i≠0∧i-1∈T
  | some j=>j< roots p q i:=by
 induction k with
 | zero=> simp [u21]
 | succ k ih =>
   by_cases hik:i=k
   · subst k
     have a:(i,b)∉u21 p q T i:=fun hb=>Nat.lt_irrefl i (token_lt hb)
     by_cases hi:i∈T
     · simp only [u21,k16,a,false_or,if_true,Nat.lt_succ_self,
         hi,true_and]
       have hm:(i,b)∈(u20 p q T i).map (u19 i) ↔
        b∈u20 p q T i:=
        ⟨fun h => by
         obtain ⟨j,hj,he⟩:=k124.mp h
         have:j=b:=k56 k119 he
         rwa [← this],fun h=>k124.mpr ⟨b,h,rfl⟩⟩
       rw [hm]
       cases b <;> unfold u20 <;> split <;> simp_all
     · simp [u21,hi,a]
   · have hm:(i,b)∉(u20 p q T k).map (u19 k):=by
       rintro h
       obtain ⟨j,_,he⟩:=k124.mp h
       exact hik (k56 k118 he).symm
     by_cases hk:k∈T <;> simp [u21,hk,hm,ih,show i<k+1↔i<k by omega]
abbrev u39:=(ℕ × ℕ) ⊕ (ℕ × ℕ)
def colour (a:ℕ→ℕ):u16→u39:=
 k50 (fun i=>k51 (i,a i)) k52
def forget:u39→u16:=Sum.map k118 id
private lemma s96 (a:ℕ→ℕ):forget ∘ colour a=id:=by
 funext v
 cases v <;> rfl
private lemma u43 (a:ℕ→ℕ):k53 (colour a):=by
 intro x y h
 have h':=k56 forget h
 simpa only [← Function.comp_apply (f:=forget),s96,id_eq] using h'
def u44 (p q:ℕ) (a:ℕ→ℕ):FSet (Sym2 u39):=
 (u25 p q (range p)).image (Sym2.map (colour a))
theorem s27 {p q:ℕ} (hp:0<p) (hpq:p≤q) (a:ℕ→ℕ):
 (u44 p q a).card=q:=by
 rw [u44,k18 _ (Sym2.map.injective (u43 a)),
  s26,edges_all hp hpq]
end
section
open Finset MeasureTheory
abbrev Slots (p q m:ℕ):=(Fin p × Fin m) ⊕ Root p q
private def u47 (p q m:ℕ):Slots p q m ↪ u39 where
 toFun:=k50 (fun z=>k51 (z.1.val,z.2.val)) (fun z=>k52 (z.1.val,z.2.val))
 inj':=by
  rintro (⟨i,k⟩ | ⟨i,k⟩) (⟨j,l⟩ | ⟨j,l⟩) h <;> simp_all
  · exact ⟨k84 h.1,k84 h.2⟩
  · obtain rfl:=k84 h.1
    obtain rfl:=k84 h.2
    exact ⟨rfl,HEq.rfl⟩
def u48 {p m:ℕ} (a:Fin p→Fin m) (i:ℕ):=
 if h:i<p then (a ⟨i,h⟩).val else 0
private lemma s147 {p q m:ℕ} (a:Fin p→Fin m) {d:Sym2 u39}
 (hd:d∈u44 p q (u48 a)):
 d∈k46 (u47 p q m).sym2Map:=by
 obtain ⟨e,he,rfl⟩:=k1.mp hd
 obtain ⟨⟨i,j⟩,ht,rfl⟩:=k124.mp he
 obtain ⟨hi,_,hj⟩:=(u38 j).mp ht
 let x:Fin p:=⟨i,hi⟩
 cases j with
 | none =>
   have hl:i-1<p:=by omega
   let y:Fin p:=⟨i-1,hl⟩
   refine ⟨s(k51 (x,a x),k51 (y,a y)),?_⟩
   change s(k51 (i,(a x).val),k51 (i-1,(a y).val)) =
    s(k51 (i,u48 a i),k51 (i-1,u48 a (i-1)))
   simp [u48,hi,hl,x,y]
 | some j =>
   refine ⟨s(k51 (x,a x),k52 (⟨x,⟨j,hj⟩⟩:Root p q)),?_⟩
   change s(k51 (i,(a x).val),k52 (i,j)) =
    s(k51 (i,u48 a i),k52 (i,j))
   simp [u48,hi,x]
private def u50 {p m:ℕ} (q:ℕ) (a:Fin p→Fin m):FSet (Sym2 (Slots p q m)):=
 univ.filter (fun e=>(u47 p q m).sym2Map e∈u44 p q (u48 a))
private lemma named_edges {p q m:ℕ} (a:Fin p→Fin m):
 (u50 q a).map (u47 p q m).sym2Map=u44 p q (u48 a):=by
 ext d
 constructor
 · intro h
   obtain ⟨e,he,rfl⟩:=k124.mp h
   exact (k0.mp he).2
 · intro h
   obtain ⟨e,rfl⟩:=s147 a h
   exact k124.mpr ⟨e,k0.mpr ⟨k2 _,h⟩,rfl⟩
def u52 {p q m n:ℕ} (place:Slots p q m ↪ Fin n) (a:Fin p→Fin m):=
 (u50 q a).map place.sym2Map
private theorem u53 {p q m n:ℕ} (hp:0<p) (hpq:p≤q)
 (place:Slots p q m ↪ Fin n) (a:Fin p→Fin m):
 (u52 place a).card=q:=by
 simpa [u52,← named_edges] using s27 hp hpq (u48 a)
private theorem s145 {p q m n:ℕ} (place:Slots p q m ↪ Fin n)
 (a:Fin p→Fin m) {e} (he:e∈u52 place a):¬e.IsDiag:=by
 obtain ⟨d,hd,rfl⟩:=k124.mp he
 have h:=(k0.mp hd).2
 obtain ⟨f,hf,hname⟩:=k1.mp h
 intro hdiag
 have hd':d.IsDiag:=(Sym2.isDiag_map place.injective).mp hdiag
 have b:=hd'.map (f:=u47 p q m)
 rw [show Sym2.map (u47 p q m) d=_ from hname.symm] at b
 exact s135 hf ((Sym2.isDiag_map (u43 _)).mp b)
end
section
open Finset FirstOrder MeasureTheory
private def required {p q m:ℕ} (a:Fin p→Fin m) (d:Sym2 (Slots p q m)):=
 (∃ r:Root p q,d=s(k51 (r.1,a r.1),k52 r)) ∨
 ∃ (i j:Fin p),j.val=i.val+1∧d=s(k51 (j,a j),k51 (i,a i))
private lemma s112 {p q m:ℕ} (a:Fin p→Fin m) (d:Sym2 (Slots p q m)):
 d∈u50 q a↔required a d:=by
 have c {e:Sym2 (Slots p q m)}:
  e∈u50 q a↔(u47 p q m).sym2Map e∈u44 p q (u48 a):=by
  simp [u50]
 rw [c]
 constructor
 · intro hd
   obtain ⟨e,he,hde⟩:=k1.mp hd
   obtain ⟨⟨i,j⟩,ht,rfl⟩:=k124.mp he
   obtain ⟨hi,_,hj⟩:=(u38 j).mp ht
   let x:Fin p:=⟨i,hi⟩
   cases j with
   | none =>
     have f:=hj.1
     let y:Fin p:=⟨i-1,by omega⟩
     refine k81 ⟨y,x,by dsimp [x,y]; omega,(u47 p q m).sym2Map.injective ?_⟩
     change _=s(k51 (i,(a x).val),k51 (i-1,(a y).val))
     have hl:i-1<p:=by omega
     simpa [u48,u17,colour,x,y,hi,hl] using hde.symm
   | some j =>
     refine k80 ⟨⟨x,⟨j,hj⟩⟩,(u47 p q m).sym2Map.injective ?_⟩
     change _=s(k51 (i,(a x).val),k52 (i,j))
     simpa [u48,u17,colour,x,hi] using hde.symm
 · rintro (⟨⟨i,j⟩,rfl⟩ | ⟨i,k,hik,rfl⟩)
   · refine k1.mpr ⟨u17 (i,some j),k124.mpr ⟨(i,some j),?_,rfl⟩,?_⟩
     · exact (u38 _).mpr ⟨i.isLt,k9.mpr i.isLt,j.isLt⟩
     · change s(k51 (i.val,u48 a i),k52 (i.val,j.val)) =
         s(k51 (i.val,(a i).val),k52 (i.val,j.val))
       simp [u48]
   · have b:k.val-1=i.val:=by omega
     refine k1.mpr ⟨u17 (k,none),k124.mpr ⟨(k,none),?_,rfl⟩,?_⟩
     · exact (u38 _).mpr ⟨k.isLt,k9.mpr k.isLt,(by omega:k.val≠0),
         k9.mpr (b ▸ i.isLt)⟩
     · change s(k51 (k.val,u48 a k),k51 (k.val-1,u48 a (k.val-1))) =
         s(k51 (k.val,(a k).val),k51 (i.val,(a i).val))
       simp [b,u48]
private theorem s146 {p q m n:ℕ} (place:Slots p q m ↪ Fin n)
 (a:Fin p→Fin m) (G:SGraph (Fin n)):
 (u52 place a:Set _)⊆G.edgeSet ↔
  (∀ r:Root p q,G.Adj (place (.inl (r.1,a r.1))) (place (.inr r))) ∧
  ∀ i j:Fin p,j.val=i.val+1 →
   G.Adj (place (.inl (i,a i))) (place (.inl (j,a j))):=by
 constructor
 · intro h
   have hr {d:Sym2 (Slots p q m)} (hd:required a d):
    place.sym2Map d∈G.edgeSet:=h (k124.mpr ⟨d,(s112 a d).mpr hd,rfl⟩)
   exact ⟨fun r=>hr (k80 ⟨r,rfl⟩),fun i j hij=>G.adj_symm (hr (k81 ⟨i,j,hij,rfl⟩))⟩
 · rintro ⟨hr,hp⟩ d hd
   obtain ⟨e,he,rfl⟩:=k124.mp hd
   rcases (s112 a e).mp he with ⟨r,rfl⟩ | ⟨i,j,hij,rfl⟩
   · exact hr r
   · exact G.adj_symm (hp i j hij)
private def s208 {p q n:ℕ} (root:Root p q→Fin n) (w:Fin p→Fin n)
 (hw:k53 (k50 root w)):Slots p q 1 ↪ Fin n where
 toFun:=k50 (fun z=>w z.1) root
 inj':=by
  rintro (⟨i,k⟩ | i) (⟨j,l⟩ | j) h
  · have hh:=hw (a₁:=k52 i) (a₂:=k52 j) h
    obtain rfl:=k52.inj hh
    obtain rfl:=Subsingleton.elim k l
    rfl
  · cases hw (a₁:=k52 i) (a₂:=k51 j) h
  · cases hw (a₁:=k51 i) (a₂:=k52 j) h
  · exact k56 k52 (k51.inj (hw (a₁:=k51 i) (a₂:=k51 j) h))
end
section
open Finset MeasureTheory
theorem s153 {n:ℕ} (t:UnitI) (off onEdges:FSet (Sym2 (Fin n)))
 (hd:k57 off onEdges) (h0:∀ e∈off,¬ e.IsDiag)
 (h1:∀ e∈onEdges,¬ e.IsDiag):
 (k78 (Fin n) t).real
  {G | (onEdges:Set _)⊆G.edgeSet∧∀ e∈off,e∉G.edgeSet} =
   (t:ℝ)^onEdges.card*(1-(t:ℝ))^off.card:=by
 classical
 let μ:=k78 (Fin n) t
 let C:=fun (a b:FSet (Sym2 (Fin n))) =>
  {G:SGraph (Fin n) | (a:Set _)⊆G.edgeSet∧∀ e∈b,e∉G.edgeSet}
 change μ.real (C onEdges off)=_
 induction off using Finset.induction_on generalizing onEdges with
 | empty=> simpa [C,μ] using s151 n t onEdges h1
 | insert e s he ih =>
   have h:=(Finset.disjoint_insert_left.mp hd).1
   have c:=(Finset.disjoint_insert_left.mp hd).2
   have d:∀ f∈s,¬ f.IsDiag:=fun f hf=>h0 f (mem_insert_of_mem hf)
   have hu:C onEdges (insert e s)=C onEdges s \ C (insert e onEdges) s:=by
    ext G
    simp [C,Set.insert_subset_iff]
    tauto
   have g:C (insert e onEdges) s⊆C onEdges s:=by
    intro G hG
    exact ⟨fun _ hf=>hG.1 (mem_insert_of_mem (b:=e) hf),hG.2⟩
   rw [hu,measureReal_sdiff (μ:=μ) g
    (k123 _),
    ih _ c d h1,ih _ (Finset.disjoint_insert_right.mpr ⟨he,c⟩) d
     (by simpa using And.intro (h0 e (mem_insert_self _ _)) h1),
    card_insert_of_notMem h,card_insert_of_notMem he,k61,k61]
   ring
theorem s80 {n:ℕ} {ι:Type*} (t:UnitI) (I:FSet ι)
 (B:ι→FSet (Sym2 (Fin n))) (off onEdges:FSet (Sym2 (Fin n)))
 (hd:k57 off onEdges) (h0:∀ e∈off,¬ e.IsDiag)
 (h1:∀ e∈onEdges,¬ e.IsDiag)
 (hb:∀ i∈I,∀ e∈B i,¬ e.IsDiag)
 (hsep:∀ i∈I,k57 (B i) off∧k57 (B i) onEdges)
 (hpair:k87 (I:Set ι) B):
 (k78 (Fin n) t).real
  {G | ((onEdges:Set _)⊆G.edgeSet∧∀ e∈off,e∉G.edgeSet) ∧
   ∀ i∈I,∃ e∈B i,e∈G.edgeSet} =
  ((t:ℝ)^onEdges.card*(1-(t:ℝ))^off.card) *
   ∏ i∈I,(1 - (1-(t:ℝ))^(B i).card):=by
 classical
 let μ:=k78 (Fin n) t
 let H:=fun (s:FSet ι) (f:FSet (Sym2 (Fin n))) =>
  {G:SGraph (Fin n) | ((onEdges:Set _)⊆G.edgeSet∧∀ e∈f,e∉G.edgeSet) ∧
   ∀ i∈s,∃ e∈B i,e∈G.edgeSet}
 change μ.real (H I off)=_
 induction I using Finset.induction_on generalizing off with
 | empty=> simpa [H,μ] using s153 t off onEdges hd h0 h1
 | insert i s hi ih =>
   have hk:=mem_insert_self i s
   have a:=subset_insert i s
   have hp:=hpair.subset a
   have hs (j) (hj:j∈s):k57 (B j) off∧k57 (B j) onEdges:=hsep j (a hj)
   have b (j) (hj:j∈s):∀ e∈B j,¬ e.IsDiag:=hb j (a hj)
   have d (j) (hj:j∈s):k57 (B j) (B i):=
    hpair (a hj) hk (fun he=>hi (he ▸ hj))
   have hu:H (insert i s) off=H s off \ H s (off∪B i):=by
    ext G
    simp [H]
    grind
   have c:H s (off∪B i)⊆H s off:=fun G hG =>
    ⟨⟨hG.1.1,fun e he=>hG.1.2 e (k14 _ he)⟩,hG.2⟩
   rw [hu,measureReal_sdiff (μ:=μ) c
    (k123 _),
    ih off hd h0 b hs hp,ih (off∪B i) (disjoint_union_left.mpr ⟨hd,(hsep i hk).2⟩)
     (fun e he=>(k16.mp he).elim (h0 e) (hb i hk e)) b
     (fun j hj=>⟨disjoint_union_right.mpr ⟨(hs j hj).1,d j hj⟩,(hs j hj).2⟩) hp,
    card_union_of_disjoint (hsep i hk).1.symm,k60,prod_insert hi]
   ring
end
section
open FirstOrder Language Finset
def endpointSet {p q:ℕ} {V:Type} (G:SGraph V) (U:Set V)
 (r:Root p q) (a:{s:Root p q // s≠r}→V):Set V:=
 {u | ∃ w:Fin p→V,w r.1=u∧(∀ i,w i∈U) ∧
  k53 w∧(∀ i s,w i≠a s) ∧
  (∀ s,G.Adj (w s.val.1) (a s)) ∧
  ∀ i:Fin (p-1),G.Adj (w ⟨i.val,by have:=i.isLt; omega⟩)
   (w ⟨i.val+1,by have:=i.isLt; omega⟩)}
end
section
open Finset MeasureTheory
theorem s253 {n:ℕ} {ι:Type*} [Fintype ι] (t:UnitI)
 (E:ι→FSet (Sym2 (Fin n))) (hloop:∀ i,∀ e∈E i,¬ e.IsDiag)
 (r K:ℕ):
 (K:ℝ)^r*(k78 (Fin n) t).real
  {G | K≤(univ.filter (fun i=>(E i:Set _)⊆G.edgeSet)).card} ≤
 ∑ f:Fin r→ι,(t:ℝ)^((univ.biUnion (fun j=>E (f j))).card):=by
 classical
 let μ:=k78 (Fin n) t
 let P:=fun (G:SGraph (Fin n)) i=>(E i:Set _)⊆G.edgeSet
 let b:=fun G=>(univ.filter (P G)).card
 let a:=fun (f:Fin r→ι)=>univ.biUnion (fun j=>E (f j))
 have hc (G):(b G:ℝ) = ∑ i,if P G i then (1:ℝ) else 0:=by
  simp [b]
 have hm (G):(b G:ℝ)^r =
  ∑ f:Fin r→ι,if (a f:Set _)⊆G.edgeSet then (1:ℝ) else 0:=by
  rw [hc,← show (∏ _:Fin r,∑ i,if P G i then (1:ℝ) else 0) =
   (∑ i,if P G i then (1:ℝ) else 0)^r by simp,Fintype.prod_sum]
  apply k132 rfl
  intro f _
  have hf:(a f:Set _)⊆G.edgeSet↔∀ j,P G (f j):=by
   simp [a,P]
  by_cases h:∀ j,P G (f j)
  · simp [hf,h]
  · obtain ⟨j,hj⟩:=not_forall.mp h
    rw [if_neg (mt hf.mp h)]
    exact prod_eq_zero (k2 j) (if_neg hj)
 change (K:ℝ)^r*μ.real {G | K≤b G}≤_
 rw [← atoms μ (fun G=>K≤b G),mul_sum]
 calc
  _≤ ∑ G,μ.real {G}*(b G:ℝ)^r:=by
   apply k4
   intro G _
   split_ifs with h
   · rw [k63]
     gcongr
   · simp [k67,probNonneg]
  _ = ∑ f:Fin r→ι,∑ G,if (a f:Set _)⊆G.edgeSet then μ.real {G} else 0:=by
   simp_rw [hm,mul_sum,mul_ite,k141,mul_zero]
   exact sum_comm
  _=_:=by
   refine k132 rfl fun f _=>(atoms μ _).trans (s151 n t _ ?_)
   intro d hd
   obtain ⟨i,_,hi⟩:=k8.mp hd
   exact hloop (f i) d hi
end
section
open Finset MeasureTheory
theorem s84 {Ω ι:Type*} [MeasurableSpace Ω] (μ:Measure Ω) [IsFiniteMeasure μ]
 (D:Set Ω) (hD:MeasurableSet D) (A:ι→Set Ω) (hA:∀ i,MeasurableSet (A i))
 (P:FSet ι) (s:ι→ℝ)
 (hall:∀ S⊆P,μ.real (D∩⋂ i∈S,A i)=μ.real D * ∏ i∈S,s i)
 (F S:FSet ι) (hF:F⊆P) (hS:S⊆P) (hdis:k57 F S):
 μ.real ((D∩⋂ i∈S,A i) \ (⋃ i∈F,A i)) =
  (μ.real D * ∏ i∈S,s i) * ∏ i∈F,(1-s i):=by
 classical
 let E:=fun (s f:FSet ι)=>(D∩⋂ i∈s,A i) \ (⋃ i∈f,A i)
 have a (s f):MeasurableSet (E s f):=
  (hD.inter (s.measurableSet_biInter (fun i _=>hA i))).diff
   (f.measurableSet_biUnion (fun i _=>hA i))
 change μ.real (E S F)=_
 induction F using Finset.induction_on generalizing S with
 | empty=> simpa [E] using hall S hS
 | insert i f hi ih =>
   have e:=(disjoint_insert_left.mp hdis).1
   have c:=(disjoint_insert_left.mp hdis).2
   have hp:=(subset_insert i f).trans hF
   have g:insert i S⊆P:=insert_subset (hF (mem_insert_self _ _)) hS
   have b:E (insert i S) f⊆E S f:=by
    simp [E,Set.subset_def]
    grind
   have d:E S (insert i f)=E S f \ E (insert i S) f:=by
    ext x
    simp [E]
    tauto
   rw [d,measureReal_sdiff (μ:=μ) b (a _ _),ih S hp hS c,
    ih (insert i S) hp g (disjoint_insert_right.mpr ⟨hi,c⟩),prod_insert e,prod_insert hi]
   ring
end
section
open FirstOrder Language
abbrev s4 {p q:ℕ} (r:Root p q):={s:Root p q // s≠r}
end
section
open Finset MeasureTheory
theorem s114 {Ω ι:Type*} [MeasurableSpace Ω]
 (μ:Measure Ω) [IsFiniteMeasure μ] (D:Set Ω) (hD:MeasurableSet D)
 (A:ι→Set Ω) (hA:∀ i,MeasurableSet (A i)) (P:FSet ι) (u:ℝ)
 (hall:∀ S⊆P,μ.real (D∩⋂ i∈S,A i)=μ.real D*u^S.card)
 (F:FSet (FSet ι)) (k:ℕ) (hF:F⊆P.powersetCard k):
 μ.real {x | x∈D∧P.filter (fun i=>x∈A i)∈F} =
  F.card*(μ.real D*u^k*(1-u)^(P.card-k)):=by
 classical
 let E:=fun S:FSet ι=>{x | x∈D∧P.filter (fun i=>x∈A i)=S}
 have a (S) (h:S⊆P):
  E S=(D∩⋂ i∈S,A i) \ (⋃ i∈P \ S,A i):=by
  ext x
  simp only [E,Set.mem_ofPred_eq,Set.mem_sdiff,Set.mem_inter_iff,Set.mem_iInter,
   k86,k5,Finset.ext_iff,k0]
  constructor
  · rintro ⟨hx,he⟩
    exact ⟨⟨hx,fun i hi=>((he i).mpr hi).2⟩,fun ⟨i,⟨hi,hn⟩,ha⟩=>hn ((he i).mp ⟨hi,ha⟩)⟩
  · rintro ⟨⟨hx,hs⟩,hf⟩
    refine ⟨hx,fun i=>⟨fun ⟨hi,ha⟩=>?_,fun hi=>⟨h hi,hs i hi⟩⟩⟩
    by_contra hn
    exact hf ⟨i,⟨hi,hn⟩,ha⟩
 have pS (S) (hS:S∈F):
  μ.real (E S)=μ.real D*u^k*(1-u)^(P.card-k):=by
  obtain ⟨hs,hk⟩:=k19.mp (hF hS)
  rw [a S hs]
  have h:=s84 μ D hD A hA P (fun _=>u) (by simpa using hall)
   (P \ S) S sdiff_subset hs sdiff_disjoint
  simpa [card_sdiff_of_subset hs,hk] using h
 have hu:{x | x∈D∧P.filter (fun i=>x∈A i)∈F} = ⋃ S∈F,E S:=by
  ext x
  simp [E]
 rw [hu,measureReal_biUnion_finset (μ:=μ) (by
  intro S _ T _ hne
  exact k49.mpr fun _ h1 h2=>hne (h1.2.symm.trans h2.2))
  (fun S hS=>by
   rw [a S (k19.mp (hF hS)).1]
   exact (hD.inter (S.measurableSet_biInter (fun i _=>hA i))).diff
    ((P \ S).measurableSet_biUnion (fun i _=>hA i)))]
 simp +contextual [pS]
end
section
open Finset MeasureTheory
private def u66 {V:Type*} [k58 V] (v:V) (W:FSet V):=
 W.image (fun w=> s(v,w))
private lemma s213 {V:Type*} [k58 V] (v:V) (W:FSet V):
 (u66 v W).card=W.card:=
 k18 _ (fun _ _ h=>Sym2.congr_right.mp h)
private lemma s46 {V:Type*} [k58 V] {v w:V} {A B:FSet V}
 (hv:v∉B) (h:v≠w∨k57 A B):
 k57 (u66 v A) (u66 w B):=by
 refine k25.mpr ?_
 intro e he hf
 obtain ⟨x,hx,rfl⟩:=k1.mp he
 obtain ⟨y,hy,heq⟩:=k1.mp hf
 rcases Sym2.eq_iff.mp heq with ⟨rfl,rfl⟩ | ⟨_,rfl⟩
 · exact h.elim (fun hn=>hn rfl) (fun hd=>k25.mp hd hx hy)
 · exact hv hy
theorem s149 {n:ℕ} {ι:Type*} [k58 ι] (t:UnitI)
 (P N:FSet (Fin n)) (J:FSet ι) (W:ι→FSet (Fin n))
 (onEdges off:FSet (Sym2 (Fin n)))
 (hd:k57 off onEdges) (h0:∀ e∈off,¬ e.IsDiag)
 (h1:∀ e∈onEdges,¬ e.IsDiag)
 (hPN:k57 P N) (hPW:∀ j∈J,k57 P (W j))
 (hWN:∀ j∈J,k57 (W j) N) (hWW:k87 (J:Set ι) W)
 (hfree:∀ v∈P,∀ w∈N∪J.biUnion W,s(v,w)∉off∧s(v,w)∉onEdges):
 (k78 (Fin n) t).real
  {G | ((onEdges:Set _)⊆G.edgeSet∧∀ e∈off,e∉G.edgeSet) ∧
   ∀ v∈P,(∀ w∈N,¬ G.Adj v w)∧∀ j∈J,∃ w∈W j,G.Adj v w} =
 ((t:ℝ)^onEdges.card*(1-(t:ℝ))^off.card) *
  (((1-(t:ℝ))^N.card) * ∏ j∈J,(1-(1-(t:ℝ))^(W j).card))^P.card:=by
 classical
 let a:=P.biUnion (fun v=>u66 v N)
 let d:=fun i:Fin n × ι=>u66 i.1 (W i.2)
 have hN (v) (hv:v∈P) (w) (hw:w∈N):=hfree v hv w (k14 _ hw)
 have hW (v) (hv:v∈P) (j) (hj:j∈J) (w) (hw:w∈W j):=
  hfree v hv w (k15 _ (k8.mpr ⟨j,hj,hw⟩))
 have b (e):e∈a↔∃ v∈P,∃ w∈N,s(v,w)=e:=by simp [a,u66]
 have g:k57 a off:=k25.mpr (fun e he=>by
  obtain ⟨v,hv,w,hw,rfl⟩:=(b e).mp he
  exact (hN v hv w hw).1)
 have p:k57 a onEdges:=k25.mpr (fun e he=>by
  obtain ⟨v,hv,w,hw,rfl⟩:=(b e).mp he
  exact (hN v hv w hw).2)
 have o (e) (he:e∈a):¬ e.IsDiag:=by
  obtain ⟨v,hv,w,hw,rfl⟩:=(b e).mp he
  exact fun hh=>k25.mp hPN hv ((Sym2.mk_isDiag_iff.mp hh).symm ▸ hw)
 have f:=s80 t (P ×ˢ J) d (off∪a) onEdges
  (disjoint_union_left.mpr ⟨hd,p⟩) (fun e he=>(k16.mp he).elim (h0 e) (o e)) h1
  (by
   rintro ⟨v,j⟩ hi e he
   obtain ⟨hv,hj⟩:=k13.mp hi
   obtain ⟨w,hw,rfl⟩:=k1.mp he
   exact fun hh=>k25.mp (hPW j hj) hv ((Sym2.mk_isDiag_iff.mp hh).symm ▸ hw))
  (by
   rintro ⟨v,j⟩ hi
   obtain ⟨hv,hj⟩:=k13.mp hi
   refine ⟨disjoint_union_right.mpr ⟨k25.mpr ?_,(disjoint_biUnion_right _ _ _).mpr ?_⟩,
    k25.mpr ?_⟩
   · intro e he
     obtain ⟨w,hw,rfl⟩:=k1.mp he
     exact (hW v hv j hj w hw).1
   · intro w _
     exact s46 (k25.mp hPN hv) (.inr (hWN j hj))
   · intro e he
     obtain ⟨w,hw,rfl⟩:=k1.mp he
     exact (hW v hv j hj w hw).2)
  (by
   rintro ⟨v,j⟩ hvj ⟨w,k⟩ hwk hn
   obtain ⟨hv,hj⟩:=k13.mp hvj
   obtain ⟨_,hk⟩:=k13.mp hwk
   apply s46 (k25.mp (hPW k hk) hv)
   by_cases h:v=w
   · exact .inr (hWW hj hk (fun h'=>hn (Prod.ext h h')))
   · exact .inl h)
 have cN:a.card=P.card*N.card:=by
  dsimp only [a]
  rw [card_biUnion (fun v hv _ _ h=> s46 (k25.mp hPN hv) (.inl h))]
  simp [s213]
 have c (G:SGraph (Fin n)):
  (((onEdges:Set _)⊆G.edgeSet∧∀ e∈off∪a,e∉G.edgeSet) ∧
   ∀ i∈P ×ˢ J,∃ e∈d i,e∈G.edgeSet) ↔
  (((onEdges:Set _)⊆G.edgeSet∧∀ e∈off,e∉G.edgeSet) ∧
   ∀ v∈P,(∀ w∈N,¬ G.Adj v w)∧∀ j∈J,∃ w∈W j,G.Adj v w):=by
  constructor
  · rintro ⟨⟨ha,hb⟩,hc⟩
    refine ⟨⟨ha,fun e he=>hb e (k14 _ he)⟩,?_⟩
    intro v hv
    refine ⟨fun w hw=>hb _ (k15 _ ((b _).mpr ⟨v,hv,w,hw,rfl⟩)),?_⟩
    intro j hj
    obtain ⟨e,he,hadj⟩:=hc (v,j) (k13.mpr ⟨hv,hj⟩)
    obtain ⟨w,hw,rfl⟩:=k1.mp he
    exact ⟨w,hw,hadj⟩
  · rintro ⟨⟨ha,hb⟩,hc⟩
    refine ⟨⟨ha,?_⟩,?_⟩
    · intro e he
      rcases k16.mp he with he | he
      · exact hb e he
      · obtain ⟨v,hv,w,hw,rfl⟩:=(b e).mp he
        exact (hc v hv).1 w hw
    · rintro ⟨v,j⟩ hvj
      obtain ⟨hv,hj⟩:=k13.mp hvj
      obtain ⟨w,hw,hadj⟩:=(hc v hv).2 j hj
      exact ⟨s(v,w),k6 _ hw,hadj⟩
 simp_rw [c] at f
 rw [f,card_union_of_disjoint g.symm,cN,k60,prod_product]
 simp only [d,s213,prod_const,k137]
 rw [k28 P.card N.card,k59]
 ring
end
section
open Finset
theorem s13 {V:Type*} [k58 V] (p q:ℕ) (f:u16→V)
 (old:FSet (Sym2 V)) (used:FSet V) (drop:FSet (Sym2 u16))
 (hsupp:∀ x y,s(x,y)∈old→x∈used∧y∈used):
 let T:=(range p).filter (fun i=>f (.inl i)∈used)
 ((u25 p q (range p) \ drop).image (Sym2.map f))∩old ⊆
  (u25 p q T \ drop).image (Sym2.map f):=by
 classical
 intro T e he
 obtain ⟨em,ho⟩:=k125.mp he
 obtain ⟨d,hd,rfl⟩:=k1.mp em
 obtain ⟨htok,hkeep⟩:=k5.mp hd
 refine k1.mpr ⟨d,k5.mpr ⟨?_,hkeep⟩,rfl⟩
 obtain ⟨⟨i,j⟩,ht,rfl⟩:=k124.mp htok
 refine k124.mpr ⟨(i,j),?_,rfl⟩
 rw [u38] at ht ⊢
 obtain ⟨hi,hi',hj⟩:=ht
 cases j with
 | none =>
   have h:=hsupp (f (.inl i)) (f (.inl (i-1))) ho
   exact ⟨hi,k0.mpr ⟨hi',h.1⟩,hj.1,k0.mpr ⟨hj.2,h.2⟩⟩
 | some j =>
   have h:=hsupp (f (.inl i)) (f (.inr (i,j))) ho
   exact ⟨hi,k0.mpr ⟨hi',h.1⟩,hj⟩
theorem s12 {V:Type*} [k58 V] (p q:ℕ) (f:u16→V)
 (old:FSet (Sym2 V)) (used:FSet V)
 (hsupp:∀ x y,s(x,y)∈old→x∈used∧y∈used):
 let T:=(range p).filter (fun i=>f (.inl i)∈used)
 (((u25 p q (range p)).image (Sym2.map f))∩old).card≤edges p q T p:=by
 classical
 intro T
 have h:=s13 p q f old used ∅ hsupp
 simp only [sdiff_empty] at h
 exact (k3 h).trans (k11.trans_eq (s26 p q T))
end
section
open Finset MeasureTheory
theorem s201 {ι ε:Type*} [Fintype ι] [k58 ε]
 (E:ι→FSet ε) {u a:ℝ} (hu:0≤u) (ha:0≤a) (r:ℕ)
 (stepBound:∀ j< r,∀ h:Fin j→ι,
  ∑ i,u ^ (E i \ univ.biUnion (fun k=>E (h k))).card≤a):
 ∑ h:Fin r→ι,u ^ (univ.biUnion (fun k=>E (h k))).card≤a ^ r:=by
 classical
 induction r with
 | zero=> simp
 | succ r ih =>
   let c (h:Fin r→ι):=univ.biUnion (fun k=>E (h k))
   let b (h:Fin (r+1)→ι):=univ.biUnion (fun k=>E (h k))
   have hc (i:ι) (h:Fin r→ι):b (Fin.cons i h)=E i∪c h:=by
    ext e
    simp only [b,c,k8,k2,true_and,k16]
    exact Fin.exists_fin_succ
   have hs:=ih (fun j hj=> stepBound j (by omega))
   change ∑ h:Fin (r+1)→ι,u ^ (b h).card≤_
   rw [← (Fin.consEquiv (fun _:Fin (r+1)=>ι)).sum_comp,Fintype.sum_prod_type]
   change ∑ i,∑ h:Fin r→ι,u ^ (b (Fin.cons i h)).card≤_
   simp_rw [hc,← card_sdiff_add_card,k60]
   rw [pow_one,← k61]
   rw [sum_comm]
   calc
    _≤ ∑ h:Fin r→ι,a*u ^ (c h).card:=by
     apply k4
     intro h _
     rw [← sum_mul]
     exact mulRight (stepBound r (by omega) h) (k64 hu _)
    _≤a*a ^ r:=by
     rw [← mul_sum]
     exact mulLeft hs ha
    _=_:=(pow_succ' a r).symm
theorem s202 {n:ℕ} {ι:Type*} [Fintype ι]
 (t:UnitI) (E:ι→FSet (Sym2 (Fin n)))
 (hloop:∀ i,∀ e∈E i,¬ e.IsDiag) (r K:ℕ) {a:ℝ} (ha:0≤a)
 (stepBound:∀ j< r,∀ h:Fin j→ι,
  ∑ i,(t:ℝ) ^ (E i \ univ.biUnion (fun k=>E (h k))).card≤a):
 (K:ℝ)^r*(k78 (Fin n) t).real
  {G | K≤(univ.filter (fun i=>(E i:Set _)⊆G.edgeSet)).card}≤a^r:=
 (s253 t E hloop r K).trans (s201 E t.property.1 ha r stepBound)
end
section
open Finset
def zd:ℕ→ℕ
 | 0=>1
 | i+1=>2 ^ zd i
lemma zd_pos:∀ i:ℕ,0<zd i
 | 0=>by simp [zd]
 | i+1=>k40 (zd i)
lemma s254:StrictMono zd:=by
 refine strictMono_nat_of_lt_succ fun i=>?_
 change zd i<2 ^ zd i
 exact ltTwoPow
lemma u77:Monotone zd:=s254.monotone
lemma u78:∀ m:ℕ,2≤ m→m≤zd (m - 1):=by
 intro m hm
 obtain ⟨r,rfl⟩:∃ r,m=r+2:=⟨m - 2,by omega⟩
 induction r with
 | zero=> simp [zd]
 | succ r ih =>
   have h1:r+2≤zd (r+1):=ih (by omega)
   have h2:zd (r+1)<zd (r+2):=s254 (Nat.lt_succ_self _)
   have a:r+1+2 - 1=r+2:=by omega
   rw [a]
   omega
private lemma s69 {α:Type*} [k58 α] (D:FSet α)
 (lt:α→α→Prop)
 (hirr:∀ x∈D,¬ lt x x)
 (htrans:∀ x∈D,∀ y∈D,∀ z∈D,lt x y→lt y z→lt x z)
 (htrich:∀ x∈D,∀ y∈D,lt x y∨x=y∨lt y x):
 ∃ e:Fin D.card→α,
  (∀ i,e i∈D) ∧
  (∀ x∈D,∃ i,e i=x) ∧
  (∀ i j:Fin D.card,i< j→lt (e i) (e j)):=by
 classical
 suffices ∀ r (D:FSet α),D.card=r →
  (∀ x∈D,¬ lt x x) →
  (∀ x∈D,∀ y∈D,∀ z∈D,lt x y→lt y z→lt x z) →
  (∀ x∈D,∀ y∈D,lt x y∨x=y∨lt y x) →
  ∃ e:Fin r→α,
   (∀ i,e i∈D) ∧
   (∀ x∈D,∃ i,e i=x) ∧
   (∀ i j:Fin r,i< j→lt (e i) (e j)) by
  exact this D.card D rfl hirr htrans htrich
 intro r
 induction r with
 | zero =>
   intro D b _ _ _
   refine ⟨k85,fun i=>k85 i,fun x hx=>?_,fun i=>k85 i⟩
   have h:D = ∅:=card_eq_zero.mp b
   rw [h] at hx; exact k115 (notMem_empty x hx)
 | succ r ih =>
   intro D b hirr htrans htrich
   have g:∃ m∈D,∀ y∈D,y≠m→lt m y:=by
    have d:D.Nonempty:=k21.mp (by omega)
    clear b ih
    induction D using Finset.induction_on with
    | empty=>exact absurd d not_nonempty_empty
    | insert a s has ihs =>
      by_cases hs:s.Nonempty
      · have v2:∀ x∈s,¬ lt x x:=fun x hx=>hirr x (mem_insert_of_mem hx)
        have v1:∀ x∈s,∀ y∈s,∀ z∈s,lt x y→lt y z→lt x z:=
         fun x hx y hy z hz=>htrans x (mem_insert_of_mem hx)
          y (mem_insert_of_mem hy) z (mem_insert_of_mem hz)
        have v0:∀ x∈s,∀ y∈s,lt x y∨x=y∨lt y x:=
         fun x hx y hy=>htrich x (mem_insert_of_mem hx) y (mem_insert_of_mem hy)
        obtain ⟨m,hm,hmless⟩:=ihs v2 v1 v0 hs
        rcases htrich a (mem_insert_self a s) m (mem_insert_of_mem hm) with hlt | heq | hgt
        · refine ⟨a,mem_insert_self a s,fun y hy d=>?_⟩
          rcases k12.mp hy with rfl | hys
          · exact absurd rfl d
          · by_cases hym:y=m
            · rwa [hym]
            · exact htrans a (mem_insert_self a s) m (mem_insert_of_mem hm)
                y (mem_insert_of_mem hys) hlt (hmless y hys hym)
        · exact absurd (heq ▸ hm) has
        · refine ⟨m,mem_insert_of_mem hm,fun y hy d=>?_⟩
          rcases k12.mp hy with rfl | hys
          · exact hgt
          · exact hmless y hys d
      · rw [not_nonempty_iff_eq_empty] at hs
        subst hs
        exact ⟨a,mem_singleton_self a,fun y hy d =>
         absurd (k128.mp hy) d⟩
   obtain ⟨m,hmD,hmless⟩:=g
   let D':=D.erase m
   have b':D'.card=r:=by
    dsimp only [D']
    rw [card_erase_of_mem hmD,b]
    rfl
   have c:D'⊆D:=erase_subset m D
   obtain ⟨e',he'_mem,he'_surj,he'_lt⟩:=ih D' b'
    (fun x hx=>hirr x (c hx))
    (fun x hx y hy z hz=>htrans x (c hx) y (c hy) z (c hz))
    (fun x hx y hy=>htrich x (c hx) y (c hy))
   let e:Fin (r+1)→α:=Fin.cons m e'
   refine ⟨e,?_,?_,?_⟩
   · intro i
     refine Fin.cases hmD (fun j=>c (he'_mem j)) i
   · intro x hx
     by_cases hxm:x=m
     · exact ⟨0,hxm.symm⟩
     · obtain ⟨j,hj⟩:=he'_surj x (k17.mpr ⟨hxm,hx⟩)
       exact ⟨j.succ,hj⟩
   · intro i j
     refine Fin.cases ?_ (fun i'=>?_) i
     · refine Fin.cases (fun hij=>absurd hij (lt_irrefl _)) (fun j' _=>?_) j
       have f:e' j'∈D':=he'_mem j'
       exact hmless (e' j') (c f) (k17.mp f).1
     · refine Fin.cases (fun hij=>absurd hij (Fin.not_lt_zero _)) (fun j' hij=>?_) j
       exact he'_lt i' j' (Fin.succ_lt_succ_iff.mp hij)
def s195 {V:Type*} (rel:V→V→Prop) (A:FSet V):Prop:=
 ∀ S⊆A,∃ v,∀ z∈A,rel v z↔z∈S
def s216 {V:Type*} (rel:V→V→Prop) (A B:FSet V):Prop:=
 (∀ u∈B,∀ v∈B,u≠v→∃ z∈A,¬ (rel u z↔rel v z)) ∧
 (∀ v,∃ u∈B,∀ z∈A,rel u z↔rel v z)
theorem s28 {V:Type*} [k58 V] {AxSet AySet:FSet V}
 {rel:V→V→Prop} (hstep:s216 rel AxSet AySet)
 (huniv:s195 rel AxSet):AySet.card=2 ^ AxSet.card:=by
 classical
 let a:V→FSet (V):=fun u=>AxSet.filter (fun z=>rel u z)
 have b:AySet.card=AxSet.powerset.card:=by
  refine card_bij (fun u _=>a u) ?_ ?_ ?_
  · intro u _
    exact k133.mpr (filter_subset _ _)
  · intro u₁ hu₁ u₂ hu₂ hsig
    by_contra hne
    obtain ⟨z,hzx,hdiff⟩:=hstep.1 u₁ hu₁ u₂ hu₂ hne
    have v0:z∈a u₁↔z∈a u₂:=by rw [hsig]
    simp only [a,k0,hzx,true_and] at v0
    exact hdiff v0
  · intro S hS
    obtain ⟨v,hv⟩:=huniv S (k133.mp hS)
    obtain ⟨u,huy,huv⟩:=hstep.2 v
    refine ⟨u,huy,?_⟩
    ext z
    simp only [a,k0]
    constructor
    · rintro ⟨hz,hR⟩
      exact (hv z hz).mp ((huv z hz).mp hR)
    · intro hzS
      have hz:z∈AxSet:=(k133.mp hS) hzS
      exact ⟨hz,(huv z hz).mpr ((hv z hz).mpr hzS)⟩
 rw [b,k127]
theorem s25 {V:Type*} [k58 V] {m:ℕ} (hm:2≤ m)
 (D:FSet V) (A:V→FSet V) (lt rel:V→V→Prop) (allowed:V→Prop)
 (hne:D.Nonempty) (hirr:∀ x∈D,¬ lt x x)
 (htrans:∀ x∈D,∀ y∈D,∀ z∈D,lt x y→lt y z→lt x z)
 (htrich:∀ x∈D,∀ y∈D,lt x y∨x=y∨lt y x)
 (hbase:∀ x∈D,(∀ y∈D,¬ lt y x)→(A x).card=1)
 (hstep:∀ x∈D,∀ y∈D,lt x y→(∀ z∈D,¬ (lt x z∧lt z y)) →
  s216 rel (A x) (A y))
 (hstop:∀ x∈D,(∀ y∈D,¬ lt x y)→¬ ∃ y,allowed y∧s216 rel (A x) (A y))
 (hE1:∀ x∈D,(A x).card<zd m)
 (hE2:∀ x∈D,(A x).card≤zd (m-1)→s195 rel (A x))
 (hdom:D.card≤zd (m-1)→s195 rel D)
 (hE3:∀ x∈D,(A x).card≤zd (m-2)→∃ y,allowed y∧s216 rel (A x) (A y)):
 D.card=m∧s195 rel D:=by
 classical
 obtain ⟨e,hmem,hsurj,hlt⟩:=s69 D lt hirr htrans htrich
 have b (i j:Fin D.card):lt (e i) (e j)↔i< j:=by
  refine ⟨fun h=>?_,hlt i j⟩
  by_contra! hji
  obtain he | hrev:=hji.eq_or_lt
  · subst i
    exact hirr _ (hmem j) h
  · exact hirr _ (hmem i) (htrans _ (hmem i) _ (hmem j) _ (hmem i) h (hlt _ _ hrev))
 have a (j:ℕ) (hj:j<D.card) (hmj:j≤ m):(A (e ⟨j,hj⟩)).card=zd j:=by
  induction j with
  | zero =>
    apply hbase _ (hmem _)
    intro z hz
    obtain ⟨i,rfl⟩:=hsurj z hz
    exact fun h=>Nat.not_lt_zero _ ((b _ _).mp h)
  | succ j ih =>
    let i:Fin D.card:=⟨j,by omega⟩
    let i':Fin D.card:=⟨j+1,hj⟩
    have he:(A (e i)).card=zd j:=ih i.isLt (by omega)
    have hs:=hstep _ (hmem i) _ (hmem i') (hlt i i' (Nat.lt_succ_self _)) (by
     intro z hz ⟨h1,h2⟩
     obtain ⟨k,rfl⟩:=hsurj z hz
     have hl:j<k.val:=(b _ _).mp h1
     have hr:k.val< j+1:=(b _ _).mp h2
     omega)
    exact (s28 hs (hE2 _ (hmem i) (he.le.trans (u77 (by omega))))).trans
     (k56 (2 ^ ·) he)
 have hd:D.card=m:=by
  apply le_antisymm
  · by_contra! h
    exact (hE1 _ (hmem ⟨m,h⟩)).ne (a m h k72)
  · by_contra! h
    have hp:=k21.mpr hne
    let i:Fin D.card:=⟨D.card-1,by omega⟩
    have he:=a i.val i.isLt (by omega)
    apply hstop _ (hmem i) _ (hE3 _ (hmem i) (he.le.trans (u77 (by dsimp [i]; omega))))
    intro y hy hiy
    obtain ⟨j,rfl⟩:=hsurj y hy
    have c:D.card-1< j.val:=(b _ _).mp hiy
    omega
 exact ⟨hd,hdom (hd.le.trans (u78 m hm))⟩
end
section
namespace Tower
open FirstOrder Language Finset
structure Gadgets (k:ℕ) where
 level:Language.graph.Formula (Fin k ⊕ Fin 2)
 domain:Language.graph.Formula (Fin k ⊕ Fin 1)
 marker:Language.graph.Formula (Fin k ⊕ Fin 1)
 relation:Language.graph.Formula (Fin k ⊕ Fin 2)
variable {k:ℕ}
def holds {d n:ℕ} (φ:Language.graph.Formula (Fin k ⊕ Fin d))
 (G:SGraph (Fin n)) (a:Fin k→Fin n) (v:Fin d→Fin n):Prop:=
 @Formula.Realize _ _ G.structure _ φ (k50 a v)
def Ax (g:Gadgets k) {n:ℕ} (G:SGraph (Fin n))
 (a:Fin k→Fin n) (x y:Fin n):Prop:=
 holds g.level G a ![x,y]
def inDom (g:Gadgets k) {n:ℕ} (G:SGraph (Fin n))
 (a:Fin k→Fin n) (x:Fin n):Prop:=
 holds g.domain G a ![x]
def inE (g:Gadgets k) {n:ℕ} (G:SGraph (Fin n))
 (a:Fin k→Fin n) (x:Fin n):Prop:=
 holds g.marker G a ![x]
def Rrel (g:Gadgets k) {n:ℕ} (G:SGraph (Fin n))
 (a:Fin k→Fin n) (x y:Fin n):Prop:=
 holds g.relation G a ![x,y]
def named {n:ℕ} (a:Fin k→Fin n) (x:Fin n):Prop:=∃ i,x=a i
def less (g:Gadgets k) {n:ℕ} (G:SGraph (Fin n))
 (a:Fin k→Fin n) (x y:Fin n):Prop:=
 (∀ z:Fin n,inE g G a z→Rrel g G a x z→Rrel g G a y z) ∧
 (∃ z:Fin n,inE g G a z∧Rrel g G a y z∧¬ Rrel g G a x z)
def u92 (g:Gadgets k) {n:ℕ} (G:SGraph (Fin n))
 (a:Fin k→Fin n) (x y:Fin n):Prop:=
 (∀ u₁ u₂:Fin n,Ax g G a y u₁→Ax g G a y u₂→u₁≠u₂ →
  ∃ z:Fin n,Ax g G a x z∧¬ (Rrel g G a u₁ z↔Rrel g G a u₂ z)) ∧
 (∀ v:Fin n,∃ u:Fin n,Ax g G a y u ∧
  ∀ z:Fin n,Ax g G a x z→(Rrel g G a u z↔Rrel g G a v z))
def u93 (g:Gadgets k) {n:ℕ} (G:SGraph (Fin n))
 (a:Fin k→Fin n) (x y:Fin n):Prop:=
 inDom g G a x∧inDom g G a y∧less g G a x y ∧
  ∀ z:Fin n,inDom g G a z→¬ (less g G a x z∧less g G a z y)
def valid (g:Gadgets k) {n:ℕ} (G:SGraph (Fin n))
 (a:Fin k→Fin n):Prop:=
 k53 a ∧
 (∃ x:Fin n,inDom g G a x) ∧
 (∀ x y:Fin n,inDom g G a x→inDom g G a y →
  less g G a x y∨x=y∨less g G a y x) ∧
 (∀ x:Fin n,inDom g G a x→(∀ y:Fin n,inDom g G a y→¬ less g G a y x) →
  ∃ z:Fin n,Ax g G a x z∧∀ z':Fin n,Ax g G a x z'→z'=z) ∧
 (∀ x y:Fin n,u93 g G a x y→u92 g G a x y) ∧
 (∀ x:Fin n,inDom g G a x→(∀ y:Fin n,inDom g G a y→¬ less g G a x y) →
  ¬ ∃ y:Fin n,¬ named a y∧u92 g G a x y)
lemma s110 (g:Gadgets k) {n:ℕ} (G:SGraph (Fin n))
 (a:Fin k→Fin n) (x:Fin n):¬ less g G a x x:=by
 rintro ⟨_,z,_,h1,h2⟩
 exact h2 h1
lemma u96 (g:Gadgets k) {n:ℕ} (G:SGraph (Fin n))
 (a:Fin k→Fin n) {x y z:Fin n}
 (hxy:less g G a x y) (hyz:less g G a y z):
 less g G a x z:=by
 refine ⟨fun w hw hx=>hyz.1 w hw (hxy.1 w hw hx),?_⟩
 rcases hxy.2 with ⟨w,hw,hy,hnx⟩
 exact ⟨w,hw,hyz.1 w hw hy,hnx⟩
abbrev GBF (α:Type*) (l:ℕ):=FirstOrder.Language.graph.BoundedFormula α l
abbrev u98 (α:Type*) (l:ℕ):=FirstOrder.Language.graph.Term (α ⊕ Fin l)
def pVar {α:Type*} {l:ℕ} (i:α):u98 α l:=
 FirstOrder.Language.Term.var (k51 i)
def bVar {α:Type*} {l:ℕ} (j:Fin l):u98 α l:=
 FirstOrder.Language.Term.var (k52 j)
def u101 {α:Type*} {l:ℕ}:u98 α l→u98 α (l+1)
 | .var (k51 i)=>.var (k51 i)
 | .var (k52 j)=>.var (k52 j.castSucc)
 | .func f _=>Empty.elim f
lemma s190 {α:Type*} {l n:ℕ} (G:SGraph (Fin n))
 (v:α→Fin n) (xs:Fin l→Fin n) (y:Fin n) (t:u98 α l):
 @Term.realize FirstOrder.Language.graph (Fin n) G.structure _ (k50 v (k83 xs y)) (u101 t) =
  @Term.realize FirstOrder.Language.graph (Fin n) G.structure _ (k50 v xs) t:=by
 cases t with
 | var s =>
   cases s with
   | inl i=>rfl
   | inr j=> simp [u101,Fin.snoc_castSucc]
 | func f _=>exact Empty.elim f
def eqBF {α:Type*} {l:ℕ} (t₁ t₂:u98 α l):GBF α l:=
 Term.bdEqual t₁ t₂
lemma s178 {α:Type*} {l n:ℕ} (G:SGraph (Fin n))
 (v:α→Fin n) (xs:Fin l→Fin n) (t₁ t₂:u98 α l):
 @BoundedFormula.Realize FirstOrder.Language.graph (Fin n) G.structure α l (eqBF t₁ t₂) v xs ↔
  @Term.realize FirstOrder.Language.graph (Fin n) G.structure _ (k50 v xs) t₁ =
  @Term.realize FirstOrder.Language.graph (Fin n) G.structure _ (k50 v xs) t₂:=by
 let _:FirstOrder.Language.graph.Structure (Fin n):=G.structure
 simp [eqBF]
def allFin {α:Type*} {l m:ℕ} (f:Fin m→GBF α l):GBF α l:=
 ((List.finRange m).map f).foldr (· ⊓ ·) ⊤
lemma s169 {α:Type*} {l m n:ℕ} (G:SGraph (Fin n))
 (v:α→Fin n) (xs:Fin l→Fin n) (f:Fin m→GBF α l):
 @BoundedFormula.Realize FirstOrder.Language.graph (Fin n) G.structure α l (allFin f) v xs ↔
  ∀ i:Fin m,@BoundedFormula.Realize FirstOrder.Language.graph (Fin n) G.structure α l (f i) v xs:=by
 let _:FirstOrder.Language.graph.Structure (Fin n):=G.structure
 dsimp only [allFin]
 rw [BoundedFormula.realize_foldr_inf]
 constructor
 · intro h i
   exact h (f i) (List.mem_map.mpr ⟨i,List.mem_finRange i,rfl⟩)
 · intro h φ hφ
   rcases List.mem_map.mp hφ with ⟨i,_,rfl⟩
   exact h i
def anyFin {α:Type*} {l m:ℕ} (f:Fin m→GBF α l):GBF α l:=
 ((List.finRange m).map f).foldr (· ⊔ ·) ⊥
lemma s170 {α:Type*} {l m n:ℕ} (G:SGraph (Fin n))
 (v:α→Fin n) (xs:Fin l→Fin n) (f:Fin m→GBF α l):
 @BoundedFormula.Realize FirstOrder.Language.graph (Fin n) G.structure α l (anyFin f) v xs ↔
  ∃ i:Fin m,@BoundedFormula.Realize FirstOrder.Language.graph (Fin n) G.structure α l (f i) v xs:=by
 let _:FirstOrder.Language.graph.Structure (Fin n):=G.structure
 dsimp only [anyFin]
 rw [BoundedFormula.realize_foldr_sup]
 constructor
 · rintro ⟨φ,hφ,hreal⟩
   rcases List.mem_map.mp hφ with ⟨i,_,rfl⟩
   exact ⟨i,hreal⟩
 · rintro ⟨i,hreal⟩
   exact ⟨f i,List.mem_map.mpr ⟨i,List.mem_finRange i,rfl⟩,hreal⟩
private def termVar {α:Type*} {l:ℕ}:u98 α l→α ⊕ Fin l
 | .var i=>i
 | .func f _=>Empty.elim f
private theorem readTerm {α:Type*} {l n:ℕ} (G:SGraph (Fin n)) (a:α→Fin n)
 (s:Fin l→Fin n) (t:u98 α l):
 k50 a s (termVar t) = @Term.realize _ _ G.structure _ (k50 a s) t:=by
 cases t with
 | var i=>rfl
 | func f _=>exact Empty.elim f
private def s11 {d l:ℕ} {α:Type*} (φ:Language.graph.Formula (Fin k ⊕ Fin d))
 (p:Fin k→α) (args:Fin d→u98 α l):GBF α l:=
 BoundedFormula.relabel (k50 (k51 ∘ p) (termVar ∘ args)) φ
private theorem s171 {α:Type*} {d l n:ℕ}
 (G:SGraph (Fin n)) (a:α→Fin n) (s:Fin l→Fin n)
 (φ:Language.graph.Formula (Fin k ⊕ Fin d)) (p:Fin k→α) (args:Fin d→u98 α l):
 @BoundedFormula.Realize _ _ G.structure _ _ (s11 φ p args) a s ↔
  holds φ G (a ∘ p) (fun j=>@Term.realize _ _ G.structure _ (k50 a s) (args j)):=by
 let _:=G.structure
 rw [s11,BoundedFormula.realize_relabel,holds,Formula.Realize]
 rw [Subsingleton.elim (s ∘ Fin.natAdd l:Fin 0→Fin n) default]
 apply Iff.of_eq
 congr 1
 funext i
 cases i with
 | inl i=>rfl
 | inr i=>exact readTerm G a s _
section FormulaBuilders
variable (g:Gadgets k) {α:Type*} (p:Fin k→α)
def namedBF {l:ℕ} (tv:u98 α l):GBF α l:=
 anyFin fun r:Fin k=>eqBF tv (pVar (p r))
def u114 {l:ℕ} (tu tv:u98 α l):GBF α l:=
 s11 g.relation p ![tu,tv]
def AxBF {l:ℕ} (tu tv:u98 α l):GBF α l:=
 s11 g.level p ![tu,tv]
def u116 {l:ℕ} (tv:u98 α l):GBF α l:=
 s11 g.domain p ![tv]
def u117 {l:ℕ} (tv:u98 α l):GBF α l:=
 s11 g.marker p ![tv]
def u118 {l:ℕ} (tx ty:u98 α l):GBF α l:=
 let z:u98 α (l+1):=bVar (k82 l)
 let x1:=u101 tx
 let y1:=u101 ty
 ((u117 g p z ⊓ u114 g p x1 z).imp (u114 g p y1 z)).all ⊓
 (u117 g p z ⊓ u114 g p y1 z ⊓ (u114 g p x1 z).not).ex
def u119 {l:ℕ} (tx ty:u98 α l):GBF α l:=
 let x2:=u101 (u101 tx)
 let y2:=u101 (u101 ty)
 let u1_2:u98 α (l+2):=bVar (k82 l).castSucc
 let u2_2:u98 α (l+2):=bVar (k82 (l+1))
 let z3:u98 α (l+3):=bVar (k82 (l+2))
 let part1:GBF α l:=
  (((AxBF g p y2 u1_2 ⊓ AxBF g p y2 u2_2 ⊓ (eqBF u1_2 u2_2).not).imp
   ((AxBF g p (u101 x2) z3 ⊓
    ((u114 g p (u101 u1_2) z3).iff (u114 g p (u101 u2_2) z3)).not).ex))).all.all
 let x2':=u101 (u101 tx)
 let y2':=u101 (u101 ty)
 let v2:u98 α (l+2):=bVar (k82 l).castSucc
 let u2:u98 α (l+2):=bVar (k82 (l+1))
 let z3':u98 α (l+3):=bVar (k82 (l+2))
 let part2:GBF α l:=
  ((AxBF g p y2' u2 ⊓
   ((AxBF g p (u101 x2') z3').imp
    ((u114 g p (u101 u2) z3').iff (u114 g p (u101 v2) z3'))).all).ex).all
 part1 ⊓ part2
def s33 {l:ℕ} (tx ty:u98 α l):GBF α l:=
 let z:u98 α (l+1):=bVar (k82 l)
 u116 g p tx ⊓ u116 g p ty ⊓ u118 g p tx ty ⊓
  ((u116 g p z).imp
   (u118 g p (u101 tx) z ⊓ u118 g p z (u101 ty)).not).all
def validBF:GBF α 0:=
 let injBF:GBF α 0:=
  allFin fun r₁:Fin k=>allFin fun r₂:Fin k =>
   if r₁=r₂ then ⊤ else (eqBF (pVar (p r₁)) (pVar (p r₂))).not
 let x1:u98 α 1:=bVar (k82 0)
 let nonempBF:GBF α 0:=(u116 g p x1).ex
 let x2:u98 α 2:=bVar (k82 0).castSucc
 let y2:u98 α 2:=bVar (k82 1)
 let trichBF:GBF α 0:=
  (((u116 g p x2 ⊓ u116 g p y2).imp
   (u118 g p x2 y2 ⊔ eqBF x2 y2 ⊔ u118 g p y2 x2))).all.all
 let isMin1:GBF α 1:=
  ((u116 g p y2).imp (u118 g p y2 x2).not).all
 let card1:GBF α 1:=
  let z2:u98 α 2:=bVar (k82 1)
  let z3:u98 α 3:=bVar (k82 2)
  (AxBF g p x2 z2 ⊓
   ((AxBF g p (u101 x2) z3).imp (eqBF z3 (u101 z2))).all).ex
 let baseBF:GBF α 0:=((u116 g p x1 ⊓ isMin1).imp card1).all
 let stepBF:GBF α 0:=((s33 g p x2 y2).imp (u119 g p x2 y2)).all.all
 let isMax1:GBF α 1:=
  ((u116 g p y2).imp (u118 g p x2 y2).not).all
 let noStep1:GBF α 1:=
  ((namedBF p y2).not ⊓ u119 g p x2 y2).ex.not
 let stopBF:GBF α 0:=((u116 g p x1 ⊓ isMax1).imp noStep1).all
 injBF ⊓ nonempBF ⊓ trichBF ⊓ baseBF ⊓ stepBF ⊓ stopBF
lemma s184 {l n:ℕ} (G:SGraph (Fin n)) (v:α→Fin n) (xs:Fin l→Fin n)
 (tv:u98 α l):
 @BoundedFormula.Realize _ _ G.structure _ _ (namedBF p tv) v xs ↔
  named (v ∘ p) (@Term.realize _ _ G.structure _ (k50 v xs) tv):=by
 simp only [namedBF,named,Function.comp_apply,s170,s178]
 rfl
lemma s187 {l n:ℕ} (G:SGraph (Fin n)) (v:α→Fin n) (xs:Fin l→Fin n)
 (tu tv:u98 α l):@BoundedFormula.Realize _ _ G.structure _ _ (u114 g p tu tv) v xs ↔
 Rrel g G (v ∘ p) (@Term.realize _ _ G.structure _ (k50 v xs) tu) (@Term.realize _ _ G.structure _ (k50 v xs) tv):=by
 rw [u114,s171,Rrel]
 apply Iff.of_eq
 congr 1
 funext i
 fin_cases i <;> rfl
lemma s180 {l n:ℕ} (G:SGraph (Fin n)) (v:α→Fin n) (xs:Fin l→Fin n)
 (tu tv:u98 α l):@BoundedFormula.Realize _ _ G.structure _ _ (AxBF g p tu tv) v xs ↔
 Ax g G (v ∘ p) (@Term.realize _ _ G.structure _ (k50 v xs) tu) (@Term.realize _ _ G.structure _ (k50 v xs) tv):=by
 rw [AxBF,s171,Ax]
 apply Iff.of_eq
 congr 1
 funext i
 fin_cases i <;> rfl
lemma s176 {l n:ℕ} (G:SGraph (Fin n)) (v:α→Fin n) (xs:Fin l→Fin n)
 (tv:u98 α l):@BoundedFormula.Realize _ _ G.structure _ _ (u116 g p tv) v xs ↔
 inDom g G (v ∘ p) (@Term.realize _ _ G.structure _ (k50 v xs) tv):=by
 rw [u116,s171,inDom]
 apply Iff.of_eq
 congr 1
 funext i
 fin_cases i
 rfl
lemma s182 {l n:ℕ} (G:SGraph (Fin n)) (v:α→Fin n) (xs:Fin l→Fin n)
 (tv:u98 α l):@BoundedFormula.Realize _ _ G.structure _ _ (u117 g p tv) v xs ↔
 inE g G (v ∘ p) (@Term.realize _ _ G.structure _ (k50 v xs) tv):=by
 rw [u117,s171,inE]
 apply Iff.of_eq
 congr 1
 funext i
 fin_cases i
 rfl
lemma s179 {l n:ℕ} (G:SGraph (Fin n)) (v:α→Fin n) (xs:Fin l→Fin n)
 (tx ty:u98 α l):
 @BoundedFormula.Realize _ _ G.structure _ _ (u118 g p tx ty) v xs ↔
  less g G (v ∘ p)
   (@Term.realize _ _ G.structure _ (k50 v xs) tx)
   (@Term.realize _ _ G.structure _ (k50 v xs) ty):=by
 let _:FirstOrder.Language.graph.Structure (Fin n):=G.structure
 simp only [u118,less,BoundedFormula.realize_inf,BoundedFormula.realize_all,
  BoundedFormula.realize_ex,BoundedFormula.realize_imp,BoundedFormula.realize_not,
  s182,s187,s190,bVar,Term.realize,Sum.elim_inr,
  Fin.snoc_last,and_imp,and_assoc]
lemma s185 {l n:ℕ} (G:SGraph (Fin n)) (v:α→Fin n) (xs:Fin l→Fin n)
 (tx ty:u98 α l):
 @BoundedFormula.Realize _ _ G.structure _ _ (u119 g p tx ty) v xs ↔
  u92 g G (v ∘ p)
   (@Term.realize _ _ G.structure _ (k50 v xs) tx)
   (@Term.realize _ _ G.structure _ (k50 v xs) ty):=by
 let _:FirstOrder.Language.graph.Structure (Fin n):=G.structure
 simp only [u119,u92,BoundedFormula.realize_inf,BoundedFormula.realize_all,
  BoundedFormula.realize_ex,BoundedFormula.realize_imp,BoundedFormula.realize_not,
  BoundedFormula.realize_iff,s180,s187,s178,
  s190,bVar,Term.realize,Sum.elim_inr,Fin.snoc_last,Fin.snoc_castSucc,
  and_imp]
lemma s173 {l n:ℕ} (G:SGraph (Fin n)) (v:α→Fin n) (xs:Fin l→Fin n)
 (tx ty:u98 α l):
 @BoundedFormula.Realize _ _ G.structure _ _ (s33 g p tx ty) v xs ↔
  u93 g G (v ∘ p)
   (@Term.realize _ _ G.structure _ (k50 v xs) tx)
   (@Term.realize _ _ G.structure _ (k50 v xs) ty):=by
 let _:FirstOrder.Language.graph.Structure (Fin n):=G.structure
 simp only [s33,u93,BoundedFormula.realize_inf,BoundedFormula.realize_all,
  BoundedFormula.realize_imp,BoundedFormula.realize_not,s176,s179,
  s190,bVar,Term.realize,Sum.elim_inr,Fin.snoc_last,and_assoc]
lemma s188 {n:ℕ} (G:SGraph (Fin n)) (v:α→Fin n) (xs:Fin 0→Fin n):
 @BoundedFormula.Realize _ _ G.structure _ _ (validBF g p) v xs ↔
  valid g G (v ∘ p):=by
 let _:FirstOrder.Language.graph.Structure (Fin n):=G.structure
 simp only [validBF,valid,BoundedFormula.realize_inf,BoundedFormula.realize_all,
  BoundedFormula.realize_ex,BoundedFormula.realize_imp,BoundedFormula.realize_not,
  BoundedFormula.realize_sup,s169,s176,s179,
  s178,s180,s173,s185,s184,
  s190,bVar,pVar,Term.realize,Sum.elim_inr,
  Fin.snoc_last,Fin.snoc_castSucc,and_imp,and_assoc,or_assoc]
 have a:(∀ r₁ r₂:Fin k,
  (if r₁=r₂ then (⊤:GBF α 0)
   else (eqBF (Term.var (k51 (p r₁))) (Term.var (k51 (p r₂)))).not).Realize v xs) ↔
  k53 (v ∘ p):=by
  constructor
  · intro h r₁ r₂ heq
    by_contra hne
    have h1:=h r₁ r₂
    rw [if_neg hne,BoundedFormula.realize_not,s178] at h1
    exact h1 heq
  · intro a r₁ r₂
    split_ifs with heq
    · simp
    · rw [BoundedFormula.realize_not,s178]
      intro h; exact heq (a h)
 rw [a]
end FormulaBuilders
def s248 (g:Gadgets k):FirstOrder.Language.graph.Formula (Fin k):=
 validBF g id
def u132 (g:Gadgets k):FirstOrder.Language.graph.Formula (Fin (k+1)):=
 u116 g Fin.castSucc (pVar (k82 k))
def ltFormula (g:Gadgets k):FirstOrder.Language.graph.Formula (Fin (k+2)):=
 u118 g (fun i=>i.castSucc.castSucc)
  (pVar (k82 k).castSucc) (pVar (k82 (k+1)))
def u134 (g:Gadgets k):FirstOrder.Language.graph.Formula (Fin (k+2)):=
 u114 g (fun i=>i.castSucc.castSucc)
  (pVar (k82 k).castSucc) (pVar (k82 (k+1)))
lemma s189 (g:Gadgets k) {n:ℕ} (G:SGraph (Fin n))
 (a:Fin k→Fin n):
 @Formula.Realize _ _ G.structure _ (s248 g) a↔valid g G a:=by
 exact s188 g id G a default
lemma s175 (g:Gadgets k) {n:ℕ} (G:SGraph (Fin n))
 (a:Fin k→Fin n) (x:Fin n):
 @Formula.Realize _ _ G.structure _ (u132 g) (k83 a x)↔inDom g G a x:=by
 have h:=s176 g Fin.castSucc G (k83 a x) (default:Fin 0→Fin n)
  (pVar (k82 k))
 have v1:k83 a x ∘ Fin.castSucc=a:=by funext i; simp [Fin.snoc_castSucc]
 have v0:@Term.realize _ _ G.structure _ (k50 (k83 a x) (default:Fin 0→Fin n))
  (pVar (k82 k))=x:=by simp [pVar]
 rw [v1,v0] at h
 exact h
lemma s181 (g:Gadgets k) {n:ℕ} (G:SGraph (Fin n))
 (a:Fin k→Fin n) (x y:Fin n):
 @Formula.Realize _ _ G.structure _ (ltFormula g) (k83 (k83 a x) y) ↔
  less g G a x y:=by
 have h:=s179 g (fun i=>i.castSucc.castSucc) G
  (k83 (k83 a x) y) (default:Fin 0→Fin n)
  (pVar (k82 k).castSucc) (pVar (k82 (k+1)))
 have v0:k83 (k83 a x) y ∘ (fun i:Fin k=>i.castSucc.castSucc)=a:=by
  funext i; simp [Fin.snoc_castSucc]
 have hx:@Term.realize _ _ G.structure _
  (k50 (k83 (k83 a x) y) (default:Fin 0→Fin n))
  (pVar (k82 k).castSucc)=x:=by
  simp [pVar]
 have hy:@Term.realize _ _ G.structure _
  (k50 (k83 (k83 a x) y) (default:Fin 0→Fin n))
  (pVar (k82 (k+1)))=y:=by
  simp [pVar]
 rw [v0,hx,hy] at h
 exact h
lemma s183 (g:Gadgets k) {n:ℕ} (G:SGraph (Fin n))
 (a:Fin k→Fin n) (v x:Fin n):
 @Formula.Realize _ _ G.structure _ (u134 g) (k83 (k83 a v) x) ↔
  Rrel g G a v x:=by
 have h:=s187 g (fun i=>i.castSucc.castSucc) G
  (k83 (k83 a v) x) (default:Fin 0→Fin n)
  (pVar (k82 k).castSucc) (pVar (k82 (k+1)))
 have v0:k83 (k83 a v) x ∘ (fun i:Fin k=>i.castSucc.castSucc)=a:=by
  funext i; simp [Fin.snoc_castSucc]
 have hv:@Term.realize _ _ G.structure _
  (k50 (k83 (k83 a v) x) (default:Fin 0→Fin n))
  (pVar (k82 k).castSucc)=v:=by
  simp [pVar]
 have hx:@Term.realize _ _ G.structure _
  (k50 (k83 (k83 a v) x) (default:Fin 0→Fin n))
  (pVar (k82 (k+1)))=x:=by
  simp [pVar]
 rw [v0,hv,hx] at h
 exact h
end Tower
end
section
namespace Tower
open Finset MeasureTheory FirstOrder Language
variable {k n:ℕ}
noncomputable def levelSet (g:Gadgets k) (G:SGraph (Fin n)) (a:Fin k→Fin n)
 (x:Fin n):=univ.filter (Ax g G a x)
noncomputable def u140 (g:Gadgets k) (G:SGraph (Fin n)) (a:Fin k→Fin n):=
 univ.filter (inDom g G a)
private theorem s117 (g:Gadgets k) (G:SGraph (Fin n))
 (a:Fin k→Fin n) (x y:Fin n):
 u92 g G a x y↔s216 (Rrel g G a) (levelSet g G a x) (levelSet g G a y):=by
 simp only [u92,s216,levelSet,k0,k2,true_and]
 constructor
 · rintro ⟨hs,ht⟩
   exact ⟨fun u hu v hv=>hs u v hu hv,ht⟩
 · rintro ⟨hs,ht⟩
   exact ⟨fun u v hu hv=>hs u hu v hv,ht⟩
structure s2 (g:Gadgets k) (m:ℕ) (G:SGraph (Fin n)):Prop where
 universal:∀ a,valid g G a→∀ x∈u140 g G a,(levelSet g G a x).card≤zd (m-1) →
  s195 (Rrel g G a) (levelSet g G a x)
 domainUniversal:∀ a,valid g G a→(u140 g G a).card≤zd (m-1) →
  s195 (Rrel g G a) (u140 g G a)
 extend:∀ a,valid g G a→∀ x∈u140 g G a,(levelSet g G a x).card≤zd (m-2) →
  ∃ y,¬ named a y∧u92 g G a x y
 existsValid:∃ a,valid g G a
structure Events (g:Gadgets k) (m:ℕ) (G:SGraph (Fin n)):Prop
 extends s2 g m G where
 cap:∀ a,valid g G a→∀ x∈u140 g G a,(levelSet g G a x).card<zd m
theorem u144 {g:Gadgets k} {m:ℕ} (hm:2≤ m) {G:SGraph (Fin n)}
 (ev:Events g m G) {a} (hv:valid g G a):
 (u140 g G a).card=m∧s195 (Rrel g G a) (u140 g G a):=by
 classical
 have hD (x):x∈u140 g G a↔inDom g G a x:=by simp [u140]
 obtain ⟨_,⟨x₀,h₀⟩,htri,hbase,hstep,hstop⟩:=And.intro hv.1 hv.2
 apply s25 hm (u140 g G a) (levelSet g G a) (less g G a) (Rrel g G a) (fun y=>¬ named a y) ⟨x₀,(hD _).mpr h₀⟩
  (fun x _=> s110 g G a x) (fun _ _ _ _ _ _=>u96 g G a)
  (fun x hx y hy=>htri x y ((hD _).mp hx) ((hD _).mp hy))
 · intro x hx hmin
   obtain ⟨z,hz,huniq⟩:=hbase x ((hD _).mp hx) (fun y hy=>hmin y ((hD _).mpr hy))
   have h:levelSet g G a x = {z}:=by
    ext v
    simp only [levelSet,k0,k2,true_and,k128]
    exact ⟨huniq v,fun he=>he ▸ hz⟩
   simp [h]
 · intro x hx y hy hxy hmid
   exact (s117 _ _ _ _ _).mp (hstep x y ⟨(hD _).mp hx,(hD _).mp hy,hxy,
    fun z hz=>hmid z ((hD _).mpr hz)⟩)
 · intro x hx hmax ⟨y,hy,hs⟩
   exact hstop x ((hD _).mp hx) (fun z hz=>hmax z ((hD _).mpr hz))
    ⟨y,hy,(s117 _ _ _ _ _).mpr hs⟩
 · exact ev.cap _ hv
 · exact ev.universal _ hv
 · exact ev.domainUniversal _ hv
 · intro x hx h
   obtain ⟨y,hy,hs⟩:=ev.extend _ hv x hx h
   exact ⟨y,hy,(s117 _ _ _ _ _).mp hs⟩
theorem s164
 (est:∀ (p q:ℕ),2≤p→p<q→p.Coprime q→∀ hα:0<(p:ℝ)/q,
  ∃ (k:ℕ) (g:Gadgets k) (scale:ℕ→ℕ) (M:ℕ),∀ m≥M,m≤ scale m ∧
   (3:ENNReal)/4≤ sparseRG (scale m) ((p:ℝ)/q) hα
    {G | Events g m G}):
 OMA.R_ShelahSpencerZeroOneLaw_zeroOne_rational_R1.H2:=by
 classical
 intro p q hp hpq cop hα
 obtain ⟨k,g,scale,M,he⟩:=est p q hp hpq cop hα
 refine ⟨k,s248 g,u132 g,ltFormula g,u134 g,?_,?_⟩
 · rw [Filter.frequently_atTop]
   intro N
   let m:=100*(max M N)+26
   have hm:M≤ m:=by dsimp [m]; omega
   obtain ⟨hscale,hprob⟩:=he m hm
   refine ⟨scale m,(show N≤ m by dsimp [m]; omega).trans hscale,hprob.trans (measure_mono ?_)⟩
   intro G ev
   obtain ⟨a,hv⟩:=ev.existsValid
   obtain ⟨hd,hu⟩:=u144 (by dsimp [m]; omega) ev hv
   refine ⟨a,u140 g G a,?_,?_,?_,?_⟩
   · simp only [s189,s175,s181]
     refine ⟨hv,fun x=>by simp [u140],?_,fun x _=> s110 _ _ _ x,
      fun _ _ _ _ _ _=>u96 _ _ _,?_⟩
     · obtain ⟨x,hx⟩:=hv.2.1
       exact ⟨x,by simpa [u140] using hx⟩
     · intro x hx y hy
       exact hv.2.2.1 x y (by simpa [u140] using hx) (by simpa [u140] using hy)
   · simpa only [s183,s195] using hu
   · rw [hd]; dsimp [m]; omega
   · rw [hd]; dsimp [m]; omega
 · rw [Filter.frequently_atTop]
   intro N
   let m:=100*(max M N)+76
   have hm:M≤ m:=by dsimp [m]; omega
   obtain ⟨hscale,hprob⟩:=he m hm
   refine ⟨scale m,(show N≤ m by dsimp [m]; omega).trans hscale,hprob.trans (measure_mono ?_)⟩
   intro G ev a D hok
   have hv:=(s189 g G a).mp hok.1
   have hd:D=u140 g G a:=by
    ext x
    rw [hok.2.1 x,s175]
    simp [u140]
   rw [hd,(u144 (by dsimp [m]; omega) ev hv).1]
   dsimp [m]
   omega
end Tower
end
section
open FirstOrder Language Finset
noncomputable def s54 {p q:ℕ} (r:Root p q) (ι:Type) [Finite ι]:
 Language.graph.Formula ((s4 r ⊕ Unit) ⊕ ι):=
 Formula.iExs (Fin p) <|
  (Term.equal (.var (.inr r.1)) (.var (.inl (.inl (.inr ()))))) ⊓
  (s47 (Fin p)).relabel k52 ⊓
  (Formula.iInf fun i:Fin p=>Formula.iInf fun s:s4 r =>
   (Term.equal (.var (.inr i)) (.var (.inl (.inl (.inl s))))).not) ⊓
  (Formula.iInf fun i:Fin p=>Formula.iInf fun j:ι =>
   (Term.equal (.var (.inr i)) (.var (.inl (.inr j)))).not) ⊓
  (Formula.iInf fun s:s4 r=>u32 (.inr s.val.1) (.inl (.inl (.inl s)))) ⊓
  (Formula.iInf fun i:Fin (p-1) =>
   u32 (.inr (⟨i.val,by have:=i.isLt; omega⟩:Fin p))
    (.inr (⟨i.val+1,by have:=i.isLt; omega⟩:Fin p)))
theorem s177 {p q:ℕ} {V ι:Type} [Finite ι] (G:SGraph V)
 (r:Root p q) (a:s4 r→V) (z:V) (banned:ι→V):
 @Formula.Realize _ _ G.structure _ (s54 r ι)
  (k50 (k50 a (fun _=>z)) banned) ↔
   z∈endpointSet G (k46 banned)ᶜ r a:=by
 let _:=G.structure
 simp only [s54,endpointSet,Formula.realize_iExs,Formula.realize_inf,
  Formula.realize_iInf,Formula.realize_relabel,s174,s168,
  Formula.realize_not,Formula.realize_equal,Term.realize_var,Function.comp_def,
  Sum.elim_inl,Sum.elim_inr,Set.mem_ofPred_eq,Set.mem_compl_iff,Set.mem_range,not_exists]
 apply exists_congr
 intro w
 grind
noncomputable def s133 (p q:ℕ) (ι:Type) [Finite ι]:
 Language.graph.Formula (Root p q ⊕ ι):=
 Formula.iExs (Fin p) <|
  (s47 (Root p q ⊕ Fin p)).relabel (Sum.map k51 id) ⊓
  (Formula.iInf fun i:Fin p=>Formula.iInf fun j:ι =>
   (Term.equal (.var (.inr i)) (.var (.inl (.inr j)))).not) ⊓
  (Formula.iInf fun a:Root p q=>u32 (.inr a.1) (.inl (.inl a))) ⊓
  (Formula.iInf fun i:Fin (p-1) =>
   u32 (.inr (⟨i.val,by have:=i.isLt; omega⟩:Fin p))
    (.inr (⟨i.val+1,by have:=i.isLt; omega⟩:Fin p)))
theorem s186 {p q:ℕ} {V ι:Type} [Finite ι] (G:SGraph V)
 (a:Root p q→V) (banned:ι→V):
 @Formula.Realize _ _ G.structure _ (s133 p q ι) (k50 a banned) ↔
  ∃ w:Fin p→V,k53 (k50 a w) ∧
   (∀ i j,w i≠banned j)∧(∀ s:Root p q,G.Adj (w s.1) (a s)) ∧
   ∀ i:Fin (p-1),G.Adj (w ⟨i.val,by have:=i.isLt; omega⟩)
    (w ⟨i.val+1,by have:=i.isLt; omega⟩):=by
 let _:=G.structure
 simp only [s133,Formula.realize_iExs,Formula.realize_inf,Formula.realize_iInf,
  Formula.realize_relabel,s174,s168,Formula.realize_not,
  Formula.realize_equal,Term.realize_var,Sum.elim_inl,Sum.elim_inr,and_assoc]
 apply exists_congr
 intro w
 have h:k50 (k50 a banned) w ∘ Sum.map k51 id=k50 a w:=by
  funext i
  cases i <;> rfl
 rw [h]
namespace Tower
abbrev Parameters {p q:ℕ} (first last:Root p q):=
 s4 last ⊕ s4 last ⊕ {s:Root p q // s≠first∧s≠last} ⊕ Bool
private noncomputable def s14 {p q:ℕ} (last:Root p q) {α:Type}
 (ι:Type) [Finite ι] (root:s4 last→α) (avoid:ι→α) (x z:α):
 Language.graph.Formula α:=
 (s54 last (Unit ⊕ ι)).relabel
  (k50 (k50 root (fun _=>z)) (k50 (fun _=>x) avoid)) ⊓
  u32 z x ⊓ (Formula.iInf fun j=>(Term.equal (.var z) (.var (avoid j))).not)
noncomputable def pathGadgets {p q:ℕ} (first last:Root p q):
 Gadgets (fcard (Parameters first last)):=by
 classical
 let g:=k55 (Parameters first last)
 let f:=fun s:s4 last=>g (.inl s)
 let f':=fun s:s4 last=>g (.inr (.inl s))
 let d:=fun b=>g (.inr (.inr (.inr b)))
 let b:=fun s:{s:Root p q // s≠first∧s≠last}=>g (.inr (.inr (.inl s)))
 let c (arity:ℕ):=(k51:Fin (fcard (Parameters first last)) →
  Fin (fcard (Parameters first last)) ⊕ Fin arity)
 let a:=fun flag=> s14 last _ (c 1 ∘ f') (c 1)
  (c 1 (d flag)) (k52 0)
 let e (s:Root p q):Fin (fcard (Parameters first last)) ⊕ Fin 2:=
  if hf:s=first then .inr 0 else if hl:s=last then .inr 1 else c 2 (b ⟨s,hf,hl⟩)
 exact ⟨s14 last _ (c 2 ∘ f) (c 2) (.inr 0) (.inr 1),
  a false,a true,(s133 p q _).relabel (k50 e (c 2))⟩
end Tower
end
section
open Finset
theorem s38 {p q R:ℕ} (hR:1≤R) (U:FSet (Fin (R^q)))
 (A:FSet (Fin p→Fin (R^q))) (unpaid:(Fin p→Fin (R^q))→ℕ)
 (density:∀ f∈A,(univ.filter (fun j=>f j∉U)).card*q≤unpaid f*p):
 ∑ f∈A,((R:ℝ)^p)⁻¹^(unpaid f)≤((U.card:ℝ)+1)^p:=by
 classical
 let a (v:Fin (R^q)):ℝ:=if v∉U then ((R:ℝ)^q)⁻¹ else 1
 have b v:0≤ a v:=by dsimp [a]; split <;> positivity
 have e:0<(R:ℝ):=by exact_mod_cast hR
 have d (f) (hf:f∈A):((R:ℝ)^p)⁻¹^(unpaid f)≤ ∏ j,a (f j):=by
  simp only [a,prod_ite,prod_const,one_pow,k141,k145,← k59]
  apply inv_anti₀ (by positivity)
  apply pow_le_pow_right₀ (by exact_mod_cast hR)
  simpa only [k28 q,k28 p] using density f hf
 have c:∑ v,a v≤U.card+(1:ℝ):=by
  simp only [a,sum_ite,sum_const,nsmul_eq_mul,k141,not_not,filter_mem_eq_inter,univ_inter]
  rw [k135]
  apply add_le_add_right
  rw [← div_eq_mul_inv,div_le_one (by positivity)]
  exact_mod_cast (show (univ.filter (fun v:Fin (R^q)=>v∉U)).card≤R^q by
   simpa using (card_le_univ (univ.filter (fun v:Fin (R^q)=>v∉U))))
 calc
  _≤ ∑ f∈A,∏ j,a (f j):=k4 d
  _≤ ∑ f:Fin p→Fin (R^q),∏ j,a (f j):=
   k24 (subset_univ _) (fun _ _ _=>prod_nonneg (fun _ _=>b _))
  _=(∑ v,a v)^p:=by rw [← Fintype.prod_sum]; simp
  _≤_:=powLeft (k20 (fun v _=>b v)) c p
end
section
namespace Tower
def u154 (p q:ℕ) (hp:2≤p) (hpq:p<q):Root p q:=
 ⟨⟨0,by omega⟩,⟨0,by simpa [roots] using u2 (by omega:0<p) hpq.le 0⟩⟩
def u155 (p q:ℕ) (hp:2≤p) (hpq:p<q):Root p q:=
 ⟨⟨p-1,by omega⟩,⟨0,s106 hp hpq⟩⟩
def scale (q m:ℕ):=(2 ^ (8*zd (m - 1)^10))^q
theorem le_scale {q m:ℕ} (hq:0<q) (hm:2≤ m):m≤ scale q m:=by
 have h:=u78 m hm
 have ht:=lePow (by decide:10≠0) (zd (m-1))
 have he:m≤8*zd (m-1)^10:=by omega
 exact he.trans ((ltTwoPow.le).trans (lePow hq.ne' _))
theorem s166
 (estimate:∀ (p q:ℕ) (hp:2≤p) (hpq:p<q),p.Coprime q→∀ hα:0<(p:ℝ)/q,
  ∃ M:ℕ,∀ m≥M,(3:ENNReal)/4 ≤
   sparseRG (scale q m) ((p:ℝ)/q) hα
    {G | Events (pathGadgets (u154 p q hp hpq) (u155 p q hp hpq)) m G}):
 OMA.R_ShelahSpencerZeroOneLaw_zeroOne_rational_R1.H2:=by
 apply s164
 intro p q hp hpq hc hα
 obtain ⟨M,hM⟩:=estimate p q hp hpq hc hα
 refine ⟨_,_,scale q,max M 2,fun m hm=>⟨le_scale (by omega) (by omega),hM m (by omega)⟩⟩
end Tower
end
section
open Finset MeasureTheory
theorem s36 {p q R:ℕ} (hp:0<p) (hpq:p≤q) (hR:1≤R)
 (A:FSet (Fin p→Fin (R^q))) (label:(Fin p→Fin (R^q))→u16→Fin (R^q))
 (hslot:∀ f∈A,∀ j:Fin p,label f (.inl j.val)=f j)
 (old:FSet (Sym2 (Fin (R^q)))):
 let E:=fun f=>(u25 p q (range p)).image (Sym2.map (label f))
 (∀ f∈A,(E f).card=q) →
 ∑ f∈A,((R:ℝ)^p)⁻¹^((E f \ old).card)≤(2*old.card+(1:ℝ))^p:=by
 classical
 intro E hcard
 let U:=old.biUnion Sym2.toFinset
 have g (x y) (h:s(x,y)∈old):x∈U∧y∈U:=by
  constructor <;> refine k8.mpr ⟨_,h,?_⟩ <;> simp [Sym2.toFinset_mk_eq]
 have k:U.card≤2*old.card:=calc
  _≤ ∑ d∈old,d.toFinset.card:=k7
  _≤ ∑ _∈old,2:=k4 (fun d _=>by rw [Sym2.card_toFinset]; split <;> decide)
  _=_:=by simp [k28]
 refine (s38 hR U A (fun f=>(E f \ old).card) ?_).trans ?_
 · intro f hf
   let T:=(range p).filter (fun j=>label f (.inl j)∈U)
   let O:=univ.filter (fun j:Fin p=>f j∈U)
   have b:O.map Fin.valEmbedding=T:=by
    ext j
    constructor
    · rintro hj
      obtain ⟨i,hi,rfl⟩:=k124.mp hj
      exact k0.mpr ⟨k9.mpr i.isLt,(hslot f hf i).symm ▸ (k0.mp hi).2⟩
    · intro hj
      obtain ⟨hin,hu⟩:=k0.mp hj
      let i:Fin p:=⟨j,k9.mp hin⟩
      exact k124.mpr ⟨i,k0.mpr ⟨k2 _,(hslot f hf i) ▸ hu⟩,rfl⟩
   have hc:O.card=T.card:=by rw [← b,card_map]
   have e:=s52 hp hpq T p
   rw [u8 (filter_subset _ _:T⊆range p)] at e
   have hs:=s12 p q (label f) old U g
   change (E f∩old).card≤edges p q T p at hs
   have c:=card_sdiff_add_card_inter (E f) old
   rw [hcard _ hf] at c
   have a:=card_filter_add_card_filter_not (s:=(univ:FSet (Fin p)))
    (fun j=>f j∈U)
   change O.card+(univ.filter (fun j=>f j∉U)).card=_ at a
   simp only [k10,k92] at a
   have hd:(E f∩old).card*p≤O.card*q:=
    (natMulR p hs).trans (by rw [hc]; exact (Nat.le_add_right _ _).trans e)
   have hv:=k56 (·*q) a
   have he:=k56 (·*p) c
   simp only [k30] at hv he
   rw [k28 q p] at he
   omega
 · apply powLeft (by positivity)
   exact_mod_cast Nat.succ_le_succ k
set_option maxHeartbeats 1200000 in
theorem s37 {p q R:ℕ} (hp:0<p) (hpq:p≤q) (hR:1≤R)
 (hα:0<(p:ℝ)/q) (A:FSet (Fin p→Fin (R^q)))
 (label:(Fin p→Fin (R^q))→u16→Fin (R^q))
 (hslot:∀ f∈A,∀ j:Fin p,label f (.inl j.val)=f j) (r K:ℕ):
 let E:=fun f=>(u25 p q (range p)).image (Sym2.map (label f))
 (∀ f∈A,(E f).card=q)→(∀ f∈A,∀ e∈E f,¬ e.IsDiag) →
 (K:ℝ)^r*(sparseRG (R^q) ((p:ℝ)/q) hα).real
  {G | K≤(univ.filter (fun i:A=>(E i.val:Set _)⊆G.edgeSet)).card} ≤
  ((2*(r:ℝ)*q+1)^p)^r:=by
 classical
 intro E hcard hloop
 let t:=sparseP (R^q) ((p:ℝ)/q) hα
 apply s202 t (fun i:A=>E i.val) (fun i=>hloop i.val i.property) r K (by positivity)
 intro j hj h
 let a:=univ.biUnion (fun k=>E (h k).val)
 have b:a.card≤ r*q:=calc
  _≤ ∑ k:Fin j,(E (h k).val).card:=k7
  _=j*q:=by simp [hcard _ (h _).property]
  _≤_:=natMulR _ hj.le
 dsimp only [t]
 rw [s212 _ _ _ (hp.trans_le hpq)]
 change ∑ i:A,((R:ℝ)^p)⁻¹^((E i.val \ a).card)≤_
 rw [sum_coe_sort A (fun f=>((R:ℝ)^p)⁻¹^((E f \ a).card))]
 refine (s36 hp hpq hR A label hslot a hcard).trans ?_
 apply powLeft (by positivity)
 have hs:(a.card:ℝ)≤(r:ℝ)*q:=by exact_mod_cast b
 linarith
private def u161 {p q n:ℕ} (d:Fin n) (a:Root p q→Fin n) (w:Fin p→Fin n):
 u16→Fin n
 | .inl i=>if h:i<p then w ⟨i,h⟩ else d
 | .inr (i,j)=>if h:i<p∧j< roots p q i then a ⟨⟨i,h.1⟩,⟨j,h.2⟩⟩ else d
private theorem s209 {p q n:ℕ} (hp:0<p) (hpq:p≤q) (d:Fin n)
 (a:Root p q→Fin n) (w:Fin p→Fin n) (hi:k53 (k50 a w)):
 u52 (s208 a w hi) (fun _=>0) =
  (u25 p q (range p)).image (Sym2.map (u161 d a w)):=by
 let P:=s208 a w hi
 apply eq_of_subset_of_card_le
 · intro e he
   obtain ⟨edge,h,rfl⟩:=k124.mp he
   rcases (s112 _ _).mp h with ⟨r,rfl⟩ | ⟨i,j,hij,rfl⟩
   · refine k1.mpr ⟨u17 (r.1.val,some r.2.val),
       k124.mpr ⟨(r.1.val,some r.2.val),(u38 (some r.2.val)).mpr ⟨r.1.isLt,k9.mpr r.1.isLt,r.2.isLt⟩,rfl⟩,?_⟩
     simp [u17,u161,r.1.isLt,r.2.isLt,s208]
     exact k80 ⟨rfl,rfl⟩
   · have b:j.val-1=i.val:=by omega
     refine k1.mpr ⟨u17 (j.val,none),k124.mpr ⟨(j.val,none),
      (u38 none).mpr ⟨j.isLt,k9.mpr j.isLt,by omega,k9.mpr (by omega)⟩,rfl⟩,?_⟩
     simp [u17,u161,b,j.isLt,i.isLt,s208]
     exact k80 ⟨rfl,rfl⟩
 · rw [u53 hp hpq]
   exact k11.trans_eq ((s26 _ _ _).trans (edges_all hp hpq))
theorem s97 {p q R:ℕ} (hp:0<p) (hpq:p≤q) (hR:1≤R)
 (hα:0<(p:ℝ)/q) (a:Root p q→Fin (R^q)) (r K:ℕ):
 let A:=univ.filter (fun w:Fin p→Fin (R^q)=>k53 (k50 a w))
 (K:ℝ)^r*(sparseRG (R^q) ((p:ℝ)/q) hα).real
  {G | K≤(univ.filter (fun w:A =>
   (∀ s:Root p q,G.Adj (w.val s.1) (a s)) ∧
   ∀ i j:Fin p,j.val=i.val+1→G.Adj (w.val i) (w.val j))).card} ≤
  ((2*(r:ℝ)*q+1)^p)^r:=by
 classical
 intro A
 let d:Fin (R^q):=⟨0,k66 (by omega) _⟩
 let b:=u161 d a
 have c (w:A):k53 (k50 a w.val):=(k0.mp w.property).2
 have h:=s37 hp hpq hR hα A b
  (fun f _ i=>by simp [b,u161,i.isLt]) r K
  (fun f hf=>by dsimp only [b]; rw [← s209 hp hpq d a f ((k0.mp hf).2),u53 hp hpq])
  (fun f hf=>by
   dsimp only [b]
   rw [← s209 hp hpq d a f ((k0.mp hf).2)]
   exact fun e he=> s145 _ _ he)
 have g (G:SGraph (Fin (R^q))) (w:A):
  (((u25 p q (range p)).image (Sym2.map (b w.val)):FSet _):Set _)⊆G.edgeSet ↔
  (∀ s:Root p q,G.Adj (w.val s.1) (a s)) ∧
  ∀ i j:Fin p,j.val=i.val+1→G.Adj (w.val i) (w.val j):=by
  dsimp only [b]
  rw [← s209 hp hpq d a w.val (c w)]
  exact s146 _ _ _
 simpa only [g] using h
noncomputable def s30 {p q n:ℕ} (G:SGraph (Fin n)) (s:Root p q)
 (a:Root p q→Fin n):FSet (Fin n):=
 (endpointSet G ({a s}ᶜ) s (fun j=>a j.val)).toFinset.filter (G.Adj (a s))
theorem s32 {p q R:ℕ} (hp:0<p) (hpq:p≤q) (hR:1≤R)
 (hα:0<(p:ℝ)/q) (s:Root p q) (a:Root p q→Fin (R^q)) (ha:k53 a)
 (r K:ℕ):
 (K:ℝ)^r*(sparseRG (R^q) ((p:ℝ)/q) hα).real
  {G | K≤(s30 G s a).card}≤((2*(r:ℝ)*q+1)^p)^r:=by
 classical
 let A:=univ.filter (fun w:Fin p→Fin (R^q)=>k53 (k50 a w))
 apply k68 _ (s97 hp hpq hR hα a r K)
 apply mulLeft _ (by positivity)
 have:ProbMeas (sparseRG (R^q) ((p:ℝ)/q) hα):=by
  unfold sparseRG
  infer_instance
 apply probMono _ (measFinite _ _)
 intro G hG
 let E:=univ.filter (fun w:A =>
  (∀ t:Root p q,G.Adj (w.val t.1) (a t)) ∧
  ∀ i j:Fin p,j.val=i.val+1→G.Adj (w.val i) (w.val j))
 have c:s30 G s a⊆E.image (fun w=>w.val s.1):=by
  intro z hz
  obtain ⟨he,hadj⟩:=k0.mp hz
  obtain ⟨w,ho,hclean,hi,hs,hr,hpath⟩:=k47.mp he
  have b (i) (t:Root p q):w i≠a t:=by
   by_cases ht:t=s
   · subst t
     exact hclean i
   · exact hs i ⟨t,ht⟩
  have d:k53 (k50 a w):=by
   rintro (i | i) (j | j) h
   · exact k56 k51 (ha h)
   · exact k115 (b j i h.symm)
   · exact k115 (b i j h)
   · exact k56 k52 (hi h)
  let f:A:=⟨w,k0.mpr ⟨k2 _,d⟩⟩
  refine k1.mpr ⟨f,k0.mpr ⟨k2 _,?_,?_⟩,ho⟩
  · intro t
    by_cases ht:t=s
    · subst t
      change G.Adj (w s.1) (a s)
      rw [ho]
      exact hadj.symm
    · exact hr ⟨t,ht⟩
  · intro i j hij
    have h:=hpath ⟨i.val,by have:=j.isLt; omega⟩
    have eq:(⟨i.val+1,by have:=j.isLt; omega⟩:Fin p)=j:=k84 hij.symm
    simpa only [eq] using h
 exact hG.trans ((k3 c).trans k11)
theorem s240 {p q R:ℕ} (hp:0<p) (hpq:p≤q) (hR:1≤R)
 (hα:0<(p:ℝ)/q) (s:Root p q) (r:ℕ):
 let n:=R^q
 let K:=2*(2*r*q+1)^p
 (sparseRG n ((p:ℝ)/q) hα).real
  {G | ∃ a:Root p q→Fin n,k53 a∧K≤(s30 G s a).card} ≤
  (n:ℝ)^(fcard (Root p q))*(2:ℝ)⁻¹^r:=by
 classical
 intro n K
 let μ:=sparseRG n ((p:ℝ)/q) hα
 have:ProbMeas μ:=by dsimp only [μ,sparseRG]; infer_instance
 let b:=fun a:Root p q→Fin n=>{G:SGraph (Fin n) |
  k53 a∧K≤(s30 G s a).card}
 have c (a):μ.real (b a)≤(2:ℝ)⁻¹^r:=by
  by_cases ha:k53 a
  · have he:b a = {G | K≤(s30 G s a).card}:=by ext; simp [b,ha]
    rw [he]
    have h:=s32 hp hpq hR hα s a ha r K
    let C:=(2*(r:ℝ)*q+1)^p
    have hK:(K:ℝ)=2*C:=by simp [K,C]
    have hC:0<C:=by dsimp [C]; positivity
    change (K:ℝ)^r*μ.real _≤C^r at h
    rw [hK,k137,k63 ((2:ℝ)^r),k77] at h
    have:=(mul_le_mul_iff_right₀ (k66 hC r)).mp (show C^r*_≤C^r*1 by simpa using h)
    rw [k145,← k138,k147 (by positivity),k63]
    exact this
  · have he:b a = ∅:=by ext; simp [b,ha]
    simp [he]
 have he:{G | ∃ a:Root p q→Fin n,k53 a∧K≤(s30 G s a).card} =
  ⋃ a∈(univ:FSet (Root p q→Fin n)),b a:=by ext; simp [b]
 rw [he]
 exact (probUnionFin _ _).trans
  ((k4 (fun a _=>c a)).trans_eq (by simp))
theorem s252 {ι:Type*} {n:ℕ} (t:UnitI)
 (A:FSet ι) (E:ι→FSet (Sym2 (Fin n)))
 (hE:∀ i∈A,∀ e∈E i,¬ e.IsDiag) (δ:ℝ) (hδ:0≤δ):
 let mean:=∑ i∈A,(t:ℝ)^(E i).card
 δ^2*(k78 (Fin n) t).real
  {G | ((A.filter (fun i=>(E i:Set _)⊆G.edgeSet)).card:ℝ)≤ mean - δ} ≤
  (∑ i∈A,∑ j∈A,(t:ℝ)^((E i∪E j).card)) - mean^2:=by
 classical
 intro mean
 let μ:=k78 (Fin n) t
 let N:=fun G:SGraph (Fin n) =>
  ∑ i∈A,if (E i:Set _)⊆G.edgeSet then (1:ℝ) else 0
 have hw:(∑ G:SGraph (Fin n),μ.real {G})=1:=by
  simpa using (atoms μ (fun _=>True))
 obtain ⟨hm,hs⟩:=s251 t A E hE
 change (∑ G,μ.real {G}*N G)=mean at hm
 change (∑ G,μ.real {G}*N G^2)=_ at hs
 have b (G):((A.filter (fun i=>(E i:Set _)⊆G.edgeSet)).card:ℝ)=N G:=by
  simp [N]
 simp_rw [b]
 rw [← atoms μ (fun G=>N G≤ mean - δ),mul_sum,← hs]
 calc
  _≤ ∑ G,μ.real {G}*(mean-N G)^2:=by
   apply k4
   intro G _
   split_ifs with h
   · rw [k63]
     exact mulLeft (powLeft hδ (by linarith) _) probNonneg
   · simp [k67,probNonneg,sq_nonneg]
  _=_:=by
   have a (G):μ.real {G}*(mean-N G)^2 =
    μ.real {G}*N G^2 - (μ.real {G}*N G)*(2*mean)+μ.real {G}*mean^2:=by ring
   simp_rw [a]
   rw [sum_add_distrib,sum_sub_distrib,← sum_mul,← sum_mul,hm,hw]
   ring
end
section
namespace Tower
open FirstOrder Language Finset
theorem s172 {p q:ℕ} {V α ι:Type} [Finite ι]
 (G:SGraph V) (last:Root p q) (root:s4 last→α)
 (avoid:ι→α) (x z:α) (v:α→V):
 @Formula.Realize _ _ G.structure _ (s14 last ι root avoid x z) v ↔
 v z∈endpointSet G (k46 (k50 (fun _:Unit=>v x) (v ∘ avoid)))ᶜ last (v ∘ root) ∧
  G.Adj (v z) (v x)∧∀ j,v z≠v (avoid j):=by
 let _:=G.structure
 simp only [s14,Formula.realize_inf,Formula.realize_relabel,s168,
  Formula.realize_iInf,Formula.realize_not,Formula.realize_equal,Term.realize_var,and_assoc]
 have hv:v ∘ k50 (k50 root (fun _:Unit=>z)) (k50 (fun _:Unit=>x) avoid) =
  k50 (k50 (v ∘ root) (fun _:Unit=>v z)) (k50 (fun _:Unit=>v x) (v ∘ avoid)):=by
  funext i
  rcases i with ((i|i)|(i|i)) <;> rfl
 rw [hv,s177]
end Tower
end
section
open Finset Filter MeasureTheory
private theorem s76 (c d:ℕ):
 ∃ N:ℕ,∀ n≥N,c*n^d≤2^n:=by
 have ht:=tendsto_pow_const_div_const_pow_of_one_lt d (by norm_num:(1:ℝ)<2)
 have hb:=ht.eventually (gt_mem_nhds (show (0:ℝ)<((c:ℝ)+1)⁻¹ by positivity))
 obtain ⟨N,hN⟩:=eventually_atTop.mp hb
 refine ⟨N,fun n hn=>?_⟩
 have h:(n:ℝ)^d/2^n<((c:ℝ)+1)⁻¹:=hN n hn
 rw [← k138,div_lt_div_iff₀ (by positivity) (by positivity)] at h
 have h':(c:ℝ)*(n:ℝ)^d≤2^n:=by nlinarith [k64 (castPos (α:=ℝ) n) d]
 exact_mod_cast h'
theorem s31 {p q:ℕ} (hp:0<p) (hpq:p≤q) (hα:0<(p:ℝ)/q)
 (s:Root p q):∃ M:ℕ,∀ m≥M,
  let n:=Tower.scale q m
  (sparseRG n ((p:ℝ)/q) hα).real
   {G | ∃ a:Root p q→Fin n,k53 a∧zd m≤(s30 G s a).card} ≤
  (n:ℝ)⁻¹:=by
 classical
 let k:=fcard (Root p q)
 let b:=8*q*(k+1)
 let c:=2*(2*b*q+1)^p
 obtain ⟨M,hM⟩:=s76 c (10*p)
 refine ⟨max M 2,fun m hm=>?_⟩
 let T:=zd (m-1)
 let R:=2^(8*T^10)
 let r:=b*T^10
 let n:=R^q
 have f:m≤T:=u78 m (by omega)
 have hT:1≤T^10:=onePow _ _ (zd_pos _)
 have d:zd m=2^T:=by
  have e:m=(m-1)+1:=by omega
  conv_lhs=>rw [e]
  rfl
 have hK:2*(2*r*q+1)^p≤zd m:=calc
  _≤2*((2*b*q+1)*T^10)^p:=by
   apply natMulL
   apply Nat.pow_le_pow_left
   dsimp [r]
   nlinarith
  _=c*T^(10*p):=by rw [k137,k59]; dsimp [c]; ring
  _≤2^T:=hM T (by omega)
  _=_:=d.symm
 have hR:1≤R:=onePow _ _ (by decide)
 have h:=s240 hp hpq hR hα s r
 change _≤(n:ℝ)^k*(2:ℝ)⁻¹^r at h
 change (sparseRG n ((p:ℝ)/q) hα).real
  {G | ∃ a:Root p q→Fin n,k53 a∧zd m≤(s30 G s a).card}≤(n:ℝ)⁻¹
 have:ProbMeas (sparseRG n ((p:ℝ)/q) hα):=by
  unfold sparseRG
  infer_instance
 refine k68 ?_ (h.trans ?_)
 · apply probMono _ (measFinite (sparseRG n ((p:ℝ)/q) hα) _)
   rintro G ⟨a,ha,hG⟩
   exact ⟨a,ha,hK.trans hG⟩
 · have hn:(n:ℝ)=2^(8*T^10*q):=by simp [n,R,← k59]
   have hr:r=(8*T^10*q)*k+8*T^10*q:=by dsimp [r,b]; ring
   rw [hn,hr,k145,← k59,k60]
   field_simp
   exact k72
end
section
namespace Tower
open Finset FirstOrder Language MeasureTheory
theorem s109 {p q n:ℕ} (first last:Root p q) (G:SGraph (Fin n))
 (a:Fin (fcard (Parameters first last))→Fin n) (ha:k53 a)
 (x:Fin n) (hx:inDom (pathGadgets first last) G a x):
 ∃ c:Root p q→Fin n,k53 c ∧
  levelSet (pathGadgets first last) G a x⊆s30 G last c:=by
 classical
 let e:=k55 (Parameters first last)
 let b (s:s4 last):=e (.inl s)
 let c (s:Root p q):=if h:s=last then x else a (b ⟨s,h⟩)
 have g:=(s172 G _ _ _ _ _ _).mp hx
 have f (i):x≠a i:=g.2.2 i
 have hc:c last=x:=by simp [c]
 have d (s:s4 last):c s.val=a (b s):=by simp [c,s.property]
 refine ⟨c,?_,?_⟩
 · intro i j he
   by_cases hi:i=last <;> by_cases hj:j=last
   · exact hi.trans hj.symm
   · subst i
     exact k115 (f _ (by simpa [c,hj] using he))
   · subst j
     exact k115 (f _ (by simpa [c,hi] using he.symm))
   · have h:=ha (show a (b ⟨i,hi⟩)=a (b ⟨j,hj⟩) by simpa [c,hi,hj] using he)
     exact k56 k117 (k51.inj (e.injective h))
 · intro z hz
   obtain ⟨hbase,hadj,_⟩:=(s172 G _ _ _ _ _ _).mp (k0.mp hz).2
   change G.Adj z x at hadj
   rw [s30,k0,hc]
   refine ⟨k47.mpr ?_,hadj.symm⟩
   obtain ⟨w,ho,hU,hinj,hs,hr,hpath⟩:=hbase
   refine ⟨w,ho,fun i he=>hU i ⟨k51 (),?_⟩,hinj,?_,?_,hpath⟩
   · exact he.symm
   · intro i s
     change w i≠c s.val
     rw [d]
     exact hs i s
   · intro s
     change G.Adj (w s.val.1) (c s.val)
     rw [d]
     exact hr s
theorem s70 {p q:ℕ} (hp:0<p) (hpq:p≤q) (hα:0<(p:ℝ)/q)
 (first last:Root p q):
 ∃ M:ℕ,∀ m≥M,
  let n:=scale q m
  let g:=pathGadgets first last
  (sparseRG n ((p:ℝ)/q) hα).real
   {G | ∃ a,valid g G a∧∃ x∈u140 g G a,zd m≤(levelSet g G a x).card} ≤
  (n:ℝ)⁻¹:=by
 obtain ⟨M,hM⟩:=s31 hp hpq hα last
 refine ⟨M,fun m hm=>?_⟩
 have:ProbMeas (sparseRG (scale q m) ((p:ℝ)/q) hα):=by
  unfold sparseRG
  infer_instance
 apply k68 _ (hM m hm)
 apply probMono _ (measFinite _ _)
 rintro G ⟨a,hv,x,hx,hcount⟩
 obtain ⟨c,hi,hs⟩:=s109 first last G a hv.1 x (k0.mp hx).2
 exact ⟨c,hi,hcount.trans (k3 hs)⟩
end Tower
end
section
open Finset MeasureTheory
private theorem s35 {ι V:Type*} [k58 ι] [k58 V]
 (A:FSet ι) (v:ι→V):
 A.card≤(A.image v).card+((A ×ˢ A).filter (fun ij=>ij.1≠ij.2∧v ij.1=v ij.2)).card:=by
 classical
 let c (x:A.image v):=(k1.mp x.property).choose
 have a (x:A.image v):=(k1.mp x.property).choose_spec
 let P:=(univ:FSet (A.image v)).image c
 have d:P⊆A:=by
  intro i hi
  obtain ⟨x,_,rfl⟩:=k1.mp hi
  exact (a x).1
 let b:=A \ P
 have e:b.card≤((A ×ˢ A).filter (fun ij=>ij.1≠ij.2∧v ij.1=v ij.2)).card:=by
  apply card_le_card_of_injective (f:=fun i:b =>
   let x:A.image v:=⟨v i.val,k6 _ (k5.mp i.property).1⟩
   ⟨(i.val,c x),k0.mpr ⟨k13.mpr ⟨(k5.mp i.property).1,(a x).1⟩,
    fun he=>(k5.mp i.property).2 (k1.mpr ⟨x,k2 _,he.symm⟩),(a x).2.symm⟩⟩)
  intro i j hij
  exact k116 (k56 (fun z=>z.val.1) hij)
 have hc:P.card≤(A.image v).card:=(k11).trans_eq (by simp)
 have hh:=card_sdiff_add_card_eq_card d
 change b.card+P.card=A.card at hh
 omega
theorem s64 {ι V:Type*} [k58 ι] [k58 V] {n:ℕ}
 (t:UnitI) (A:FSet ι) (v:ι→V) (E:ι→FSet (Sym2 (Fin n)))
 (K L:ℕ):
 let μ:=k78 (Fin n) t
 let J:=fun (G:SGraph (Fin n))=>A.filter (fun i=>(E i:Set _)⊆G.edgeSet)
 let pairs:=(A ×ˢ A).filter (fun ij=>ij.1≠ij.2∧v ij.1=v ij.2)
 μ.real {G | ((J G).image v).card<K}≤μ.real {G | (J G).card<K+L} +
  μ.real {G | L<(pairs.filter (fun ij=>((E ij.1∪E ij.2:FSet _):Set _)⊆G.edgeSet)).card}:=by
 classical
 intro μ J pairs
 refine (probMono (s₂:=_∪_) ?_ (measFinite μ _)).trans (probUnion _ _)
 intro G hG
 by_cases h:(J G).card<K+L
 · exact k80 h
 · apply k81
   have he:(((J G) ×ˢ (J G)).filter (fun ij=>ij.1≠ij.2∧v ij.1=v ij.2)) =
    pairs.filter (fun ij=>((E ij.1∪E ij.2:FSet _):Set _)⊆G.edgeSet):=by
    ext ij
    simp only [pairs,J,k0,k13,coe_union,Set.union_subset_iff]
    tauto
   have hb:=s35 (J G) v
   rw [he] at hb
   change ((J G).image v).card<K at hG
   change L<_
   omega
end
section
namespace Tower
open Finset MeasureTheory
theorem s165
 (estimate:∀ (p q:ℕ) (hp:2≤p) (hpq:p<q),p.Coprime q→∀ hα:0<(p:ℝ)/q,
  ∃ M:ℕ,∀ m≥M,
   (7/8:ℝ)≤(sparseRG (scale q m) ((p:ℝ)/q) hα).real
    {G | s2 (pathGadgets (u154 p q hp hpq) (u155 p q hp hpq)) m G}):
 OMA.R_ShelahSpencerZeroOneLaw_zeroOne_rational_R1.H2:=by
 apply s166
 intro p q hp hpq hc hα
 let b:=u154 p q hp hpq
 let d:=u155 p q hp hpq
 let g:=pathGadgets b d
 obtain ⟨M₀,h₀⟩:=s70 (by omega:0<p) hpq.le hα b d
 obtain ⟨M₁,h₁⟩:=estimate p q hp hpq hc hα
 refine ⟨max 8 (max M₀ M₁),fun m hm=>?_⟩
 let n:=scale q m
 let μ:=sparseRG n ((p:ℝ)/q) hα
 have:ProbMeas μ:=by dsimp only [μ,sparseRG]; infer_instance
 let c:={G:SGraph (Fin n) | ∃ a,valid g G a∧∃ x∈u140 g G a,
  zd m≤(levelSet g G a x).card}
 have f:{G:SGraph (Fin n) | s2 g m G}⊆{G | Events g m G}∪c:=by
  intro G he
  by_cases hb:G∈c
  · exact k81 hb
  · exact k80 ⟨he,fun a hv x hx=>lt_of_not_ge (fun h=>hb ⟨a,hv,x,hx,h⟩)⟩
 have j:μ.real c≤(n:ℝ)⁻¹:=h₀ m (by omega)
 have i:(7/8:ℝ)≤μ.real {G | s2 g m G}:=h₁ m (by omega)
 have k:=(probMono (μ:=μ) f).trans (probUnion _ _)
 have hn:8≤n:=(show 8≤ m by omega).trans (le_scale (by omega) (by omega))
 have o:(n:ℝ)⁻¹≤1/8:=by
  rw [k138]
  exact inv_anti₀ (by norm_num) (by exact_mod_cast hn)
 have e:(3/4:ℝ)≤μ.real {G | Events g m G}:=by linarith
 have h:=ENNReal.ofReal_le_ofReal e
 simpa [measureReal_def,ENNReal.ofReal_div_of_pos,measFinite] using h
end Tower
end
section
namespace Tower
open Finset FirstOrder Language MeasureTheory
theorem s246 {p q n:ℕ} (first last:Root p q) (G:SGraph (Fin n))
 (a:Fin (fcard (Parameters first last))→Fin n) (ha:k53 a)
 (x:Fin n) (hx:¬ named a x):
 ∃ c:Root p q→Fin n,k53 c ∧
  levelSet (pathGadgets first last) G a x⊆s30 G last c:=by
 classical
 let e:=k55 (Parameters first last)
 let b (s:s4 last):=e (.inl s)
 let c (s:Root p q):=if h:s=last then x else a (b ⟨s,h⟩)
 have f (i):x≠a i:=fun h=>hx ⟨i,h⟩
 have hc:c last=x:=by simp [c]
 have d (s:s4 last):c s.val=a (b s):=by simp [c,s.property]
 refine ⟨c,?_,?_⟩
 · intro i j he
   by_cases hi:i=last <;> by_cases hj:j=last
   · exact hi.trans hj.symm
   · subst i
     exact k115 (f _ (by simpa [c,hj] using he))
   · subst j
     exact k115 (f _ (by simpa [c,hi] using he.symm))
   · have h:=ha (show a (b ⟨i,hi⟩)=a (b ⟨j,hj⟩) by simpa [c,hi,hj] using he)
     exact k56 k117 (k51.inj (e.injective h))
 · intro z hz
   obtain ⟨hbase,hadj,_⟩:=(s172 G _ _ _ _ _ _).mp (k0.mp hz).2
   change G.Adj z x at hadj
   rw [s30,k0,hc]
   refine ⟨k47.mpr ?_,hadj.symm⟩
   obtain ⟨w,ho,hU,hinj,hs,hr,hpath⟩:=hbase
   refine ⟨w,ho,fun i he=>hU i ⟨k51 (),?_⟩,hinj,?_,?_,hpath⟩
   · exact he.symm
   · intro i s
     change w i≠c s.val
     rw [d]
     exact hs i s
   · intro s
     change G.Adj (w s.val.1) (c s.val)
     rw [d]
     exact hr s
def u177 {k n:ℕ} (g:Gadgets k) (m:ℕ) (G:SGraph (Fin n)):Prop:=
 ∀ a,k53 a→∀ y,¬ named a y→(levelSet g G a y).card<zd m
theorem s245 {p q:ℕ} (hp:0<p) (hpq:p≤q) (hα:0<(p:ℝ)/q)
 (first last:Root p q):
 ∃ M:ℕ,∀ m≥M,
  let n:=scale q m
  (sparseRG n ((p:ℝ)/q) hα).real
   {G | ¬ u177 (pathGadgets first last) m G}≤(n:ℝ)⁻¹:=by
 classical
 obtain ⟨M,hM⟩:=s31 hp hpq hα last
 refine ⟨M,fun m hm=>?_⟩
 let μ:=sparseRG (scale q m) ((p:ℝ)/q) hα
 have:ProbMeas μ:=by dsimp [μ,sparseRG]; infer_instance
 refine (probMono (μ:=μ) ?_).trans (hM m hm)
 intro G hb
 change ¬ ∀ a,k53 a→∀ y,¬ named a y →
  (levelSet (pathGadgets first last) G a y).card<zd m at hb
 push Not at hb
 obtain ⟨a,ha,y,hy,hsize⟩:=hb
 obtain ⟨c,hc,hsub⟩:=s246 first last G a ha y hy
 exact ⟨c,hc,hsize.trans (k3 hsub)⟩
theorem s119 {k n m:ℕ} {g:Gadgets k} {G:SGraph (Fin n)}
 (hm:0< m) (hcap:u177 g m G) {a:Fin k→Fin n} (ha:k53 a)
 {x:Fin n} (htop:(levelSet g G a x).card=zd (m-1))
 (hrep:s195 (Rrel g G a) (levelSet g G a x)):
 ¬ ∃ y,¬ named a y∧u92 g G a x y:=by
 rintro ⟨y,hy,hstep⟩
 have b:=s28 ((s117 _ _ _ _ _).mp hstep) hrep
 rw [htop] at b
 have he:2 ^ zd (m-1)=zd m:=by
  conv_rhs=>rw [show m=(m-1)+1 by omega]
  rfl
 exact (hcap a ha y hy).ne (b.trans he)
end Tower
end
section
namespace Tower
open Finset MeasureTheory
theorem s249 {k n m:ℕ} {g:Gadgets k} {G:SGraph (Fin n)}
 {a:Fin k→Fin n} (ha:k53 a) (hm:0< m)
 (hcap:u177 g m G) (x:Fin m→Fin n)
 (hdom:∀ y,inDom g G a y↔∃ i,y=x i)
 (horder:∀ i j,less g G a (x i) (x j)↔i< j)
 (hbase:(levelSet g G a (x ⟨0,hm⟩)).card=1)
 (hstep:∀ (i j:Fin m),j.val=i.val+1→u92 g G a (x i) (x j))
 (hrep:∀ i,(levelSet g G a (x i)).card≤zd (m-1) →
  s195 (Rrel g G a) (levelSet g G a (x i))):valid g G a:=by
 classical
 let b:Fin m:=⟨0,hm⟩
 have c (i:Fin m):=(hdom _).mpr ⟨i,rfl⟩
 have e (i:ℕ) (hi:i< m):(levelSet g G a (x ⟨i,hi⟩)).card=zd i:=by
  induction i with
  | zero=>exact hbase
  | succ i ih =>
    let u:Fin m:=⟨i,by omega⟩
    let v:Fin m:=⟨i+1,hi⟩
    have hu:(levelSet g G a (x u)).card=zd i:=ih u.isLt
    have hs:=(s117 _ _ _ _ _).mp (hstep u v rfl)
    exact (s28 hs (hrep u (hu.le.trans (u77 (by omega))))).trans
     (by rw [hu]; rfl)
 refine ⟨ha,⟨x b,c b⟩,?_,?_,?_,?_⟩
 · intro u v hu hv
   obtain ⟨i,rfl⟩:=(hdom _).mp hu
   obtain ⟨j,rfl⟩:=(hdom _).mp hv
   rcases lt_trichotomy i j with h | rfl | h
   · exact k80 ((horder _ _).mpr h)
   · exact k81 (k80 rfl)
   · exact k81 (k81 ((horder _ _).mpr h))
 · intro u hu hmin
   obtain ⟨i,rfl⟩:=(hdom _).mp hu
   have hi:i=b:=by
    apply k84
    by_contra h
    exact hmin _ (c b) ((horder _ _).mpr (show b.val< i.val by dsimp [b] at *; omega))
   subst i
   obtain ⟨z,hz⟩:=card_eq_one.mp hbase
   have d (t):Ax g G a (x b) t↔t=z:=by
    have ht:t∈levelSet g G a (x b)↔Ax g G a (x b) t:=by simp [levelSet]
    rw [← ht,show levelSet g G a (x b) = {z} from hz,k128]
   exact ⟨z,(d _).mpr rfl,fun t=>(d t).mp⟩
 · rintro u v ⟨hu,hv,huv,hn⟩
   obtain ⟨i,rfl⟩:=(hdom _).mp hu
   obtain ⟨j,rfl⟩:=(hdom _).mp hv
   have f:i.val< j.val:=(horder _ _).mp huv
   apply hstep
   by_contra h
   let t:Fin m:=⟨i.val+1,by omega⟩
   exact hn _ (c t) ⟨(horder _ _).mpr (show i.val<t.val by dsimp [t]; omega),
    (horder _ _).mpr (show t.val< j.val by dsimp [t]; omega)⟩
 · intro u hu hmax
   obtain ⟨i,rfl⟩:=(hdom _).mp hu
   have hi:i.val=m-1:=by
    by_contra h
    let t:Fin m:=⟨m-1,by omega⟩
    exact hmax _ (c t) ((horder _ _).mpr (show i.val<t.val by dsimp [t]; have:=i.isLt; omega))
   have ht:=(e i.val i.isLt).trans (k56 zd hi)
   exact s119 hm hcap ha ht (hrep i ht.le)
end Tower
end
section
open Finset
theorem s57 {p q:ℕ} {V:Type} [Fintype V]
 (G:SGraph V) (U:Set V) (r:Root p q) (a:s4 r→V):
 ∃ F:FSet V,F.card≤p*(endpointSet G U r a).toFinset.card ∧
  ∀ P:FSet V,k57 P F→endpointSet G (U \ (P:Set V)) r a=endpointSet G U r a:=by
 classical
 let B:=(endpointSet G U r a).toFinset
 have c (z:B):z.val∈endpointSet G U r a:=k47.mp z.property
 let w (z:B):=(c z).choose
 let F:=(univ:FSet B).biUnion (fun z=>univ.image (w z))
 refine ⟨F,?_,?_⟩
 · calc
     F.card≤ ∑ z:B,(univ.image (w z)).card:=k7
     _≤ ∑ _:B,p:=k4 (fun z _=>by simpa using (k11 (f:=w z) (s:=univ)))
     _=_:=by simp [B,k28]
 · intro P hP
   ext z
   constructor
   · rintro ⟨v,ho,hU,hs⟩
     exact ⟨v,ho,fun j=>(hU j).1,hs⟩
   · intro hz
     let b:B:=⟨z,k47.mpr hz⟩
     obtain ⟨ho,hU,hs⟩:=(c b).choose_spec
     refine ⟨w b,ho,fun j=>⟨hU j,?_⟩,hs⟩
     exact fun hj=>k25.mp hP hj (k8.mpr ⟨b,k2 _,k6 _ (k2 j)⟩)
theorem s77 {p q:ℕ} {V ι κ:Type} [Fintype V] [Fintype ι]
 (G:SGraph V) (r:ι→Root p q) (a:∀ i,s4 (r i)→V)
 (U:ι→Set V) (reserved:FSet V) (I:FSet κ) (P:κ→FSet V)
 (hd:(I:Set κ).PairwiseDisjoint P)
 (hs:reserved.card + ∑ i,p*(endpointSet G (U i) (r i) (a i)).toFinset.card<I.card):
 ∃ t∈I,k57 (P t) reserved∧∀ i,
  endpointSet G (U i \ (P t:Set V)) (r i) (a i)=endpointSet G (U i) (r i) (a i):=by
 classical
 choose F hsize hdel using fun i=> s57 G (U i) (r i) (a i)
 let T:=reserved∪univ.biUnion F
 have ht:T.card<I.card:=
  (k22 _ _).trans_lt ((Nat.add_le_add_left
   (k7.trans (k4 (fun i _=>hsize i))) _).trans_lt hs)
 have b:∃ t∈I,k57 (P t) T:=by
  by_contra! h
  have f (t:I):∃ z,z∈P t∧z∈T:=
   not_disjoint_iff.mp (h t t.property)
  choose v hv hT using f
  have d:k53 v:=by
   intro s t he
   by_contra hne
   have e:=hd s.property t.property (fun heq=>hne (k116 heq))
   exact k25.mp e (hv s) (he ▸ hv t)
  have c:=Fintype.card_le_of_injective (fun t:I=>(⟨v t,hT t⟩:T))
   (fun s t he=>d (k56 k117 he))
  have hi:I.card≤T.card:=by simpa using c
  omega
 obtain ⟨t,ht,hfree⟩:=b
 exact ⟨t,ht,hfree.mono_right subset_union_left,fun i=>hdel i _ (hfree.mono_right
  ((subset_biUnion_of_mem F (k2 i)).trans subset_union_right))⟩
end
section
open FirstOrder Language Finset
theorem s134 {p q:ℕ} {V ι:Type} [Finite ι] (G:SGraph V)
 (r:Root p q) (a:Root p q→V) (ha:k53 a) (banned:ι→V)
 (P:FSet V) (hv:a r∈P)
 (hkeep:endpointSet G ((k46 banned)ᶜ \ (P:Set V)) r (fun j=>a j.val) =
  endpointSet G (k46 banned)ᶜ r (fun j=>a j.val)):
 @Formula.Realize _ _ G.structure _ (s133 p q ι) (k50 a banned) ↔
  ∃ u∈endpointSet G ((k46 banned)ᶜ \ (P:Set V)) r (fun j=>a j.val),
   G.Adj (a r) u:=by
 rw [s186]
 constructor
 · rintro ⟨w,hi,hban,he,hpath⟩
   rw [hkeep]
   refine ⟨w r.1,⟨w,rfl,?_,?_,?_,fun s=>he s.val,hpath⟩,(he r).symm⟩
   · rintro i ⟨j,hj⟩
     exact hban i j hj.symm
   · intro i j hij
     exact k52.inj (hi (show k50 a w (.inr i)=_ from hij))
   · intro i s his
     cases hi (show k50 a w (.inr i)=k50 a w (.inl s.val) from his)
 · rintro ⟨_,⟨w,rfl,hU,hi,hdis,he,hpath⟩,hhit⟩
   have b (i s):w i≠a s:=by
    by_cases hs:s=r
    · subst s
      exact fun h=>(hU i).2 (h ▸ hv)
    · exact hdis i ⟨s,hs⟩
   refine ⟨w,?_,fun i j h=>(hU i).1 ⟨j,h.symm⟩,?_,hpath⟩
   · rintro (i | i) (j | j) hij
     · exact k56 k51 (ha hij)
     · exact k115 (b j i hij.symm)
     · exact k115 (b i j hij)
     · exact k56 k52 (hi hij)
   · intro s
     by_cases hs:s=r
     · subst s; exact hhit.symm
     · exact he ⟨s,hs⟩
end
section
open Finset MeasureTheory
private theorem s219 {p q R:ℕ} (hR:1≤R) (U:FSet (Fin (R^q)))
 (A:FSet (Fin p→Fin (R^q))):
 ∑ f∈A,((R:ℝ)^q)⁻¹ ^ (univ.filter (fun j=>f j∉U)).card≤((U.card:ℝ)+1)^p:=by
 classical
 let a (v:Fin (R^q)):ℝ:=if v∉U then ((R:ℝ)^q)⁻¹ else 1
 have b v:0≤ a v:=by dsimp [a]; split <;> positivity
 have d:0<(R:ℝ):=by exact_mod_cast hR
 have c:∑ v,a v≤U.card+(1:ℝ):=by
  simp only [a,sum_ite,sum_const,nsmul_eq_mul,k141,not_not,filter_mem_eq_inter,univ_inter]
  rw [k135]
  apply add_le_add_right
  rw [← div_eq_mul_inv,div_le_one (by positivity)]
  exact_mod_cast (show (univ.filter (fun v:Fin (R^q)=>v∉U)).card≤R^q by
   simpa using (card_le_univ (univ.filter (fun v:Fin (R^q)=>v∉U))))
 calc
  _ = ∑ f∈A,∏ j,a (f j):=by simp [a,prod_ite]
  _≤ ∑ f:Fin p→Fin (R^q),∏ j,a (f j):=
   k24 (subset_univ _) (fun _ _ _=>prod_nonneg (fun _ _=>b _))
  _=(∑ v,a v)^p:=by rw [← Fintype.prod_sum]; simp
  _≤_:=powLeft (k20 (fun v _=>b v)) c p
theorem s131 {p q R:ℕ} (hp:0<p) (hpq:p≤q) (cop:p.Coprime q)
 (hR:1≤R) (A:FSet (Fin p→Fin (R^q)))
 (label:(Fin p→Fin (R^q))→u16→Fin (R^q))
 (hslot:∀ f∈A,∀ j:Fin p,label f (.inl j.val)=f j)
 (E:(Fin p→Fin (R^q))→FSet (Sym2 (Fin (R^q))))
 (hsub:∀ f∈A,E f⊆(u25 p q (range p)).image (Sym2.map (label f)))
 (hcard:∀ f∈A,(E f).card=q-1)
 (old:FSet (Sym2 (Fin (R^q)))):
 ∑ f∈A,((R:ℝ)^p)⁻¹ ^ (E f \ old).card ≤
  A.card*((R:ℝ)^p)⁻¹^(q-1)+((R:ℝ)^p/R)*(2*(old.card:ℝ)+1)^p:=by
 classical
 let U:=old.biUnion Sym2.toFinset
 have hr:0<(R:ℝ):=by exact_mod_cast hR
 have v:1≤(R:ℝ):=by exact_mod_cast hR
 have n (x y) (h:s(x,y)∈old):x∈U∧y∈U:=by
  constructor <;> refine k8.mpr ⟨_,h,?_⟩ <;> simp [Sym2.toFinset_mk_eq]
 have u:U.card≤2*old.card:=calc
  _≤ ∑ d∈old,d.toFinset.card:=k7
  _≤ ∑ _∈old,2:=k4 (fun d _=>by rw [Sym2.card_toFinset]; split <;> decide)
  _=_:=by simp [k28]
 let a (f:Fin p→Fin (R^q)):=((R:ℝ)^q)⁻¹ ^ (univ.filter (fun j=>f j∉U)).card
 have o (f) (hf:f∈A):
  ((R:ℝ)^p)⁻¹ ^ (E f \ old).card≤((R:ℝ)^p)⁻¹^(q-1)+((R:ℝ)^p/R)*a f:=by
  let T:=(range p).filter (fun j=>label f (.inl j)∈U)
  let O:=univ.filter (fun j:Fin p=>f j∈U)
  have e:O.map Fin.valEmbedding=T:=by
   ext j
   constructor
   · rintro hj
     obtain ⟨i,hi,rfl⟩:=k124.mp hj
     exact k0.mpr ⟨k9.mpr i.isLt,(hslot f hf i).symm ▸ (k0.mp hi).2⟩
   · intro hj
     obtain ⟨hin,hu⟩:=k0.mp hj
     let i:Fin p:=⟨j,k9.mp hin⟩
     exact k124.mpr ⟨i,k0.mpr ⟨k2 _,(hslot f hf i) ▸ hu⟩,rfl⟩
  have hc:O.card=T.card:=by rw [← e,card_map]
  have hs:=(k3 (inter_subset_inter_right (hsub f hf))).trans
   (s12 p q (label f) old U n)
  change (E f∩old).card≤edges p q T p at hs
  have he:=card_sdiff_add_card_inter (E f) old
  rw [hcard f hf] at he
  by_cases hz:(E f∩old).card=0
  · have hw:(E f \ old).card=q-1:=by omega
    rw [hw]
    exact le_add_of_nonneg_right (by dsimp [a]; positivity)
  · have b:=card_filter_add_card_filter_not (s:=(univ:FSet (Fin p))) (fun j=>f j∈U)
    change O.card+(univ.filter (fun j=>f j∉U)).card=_ at b
    simp only [k10,k92] at b
    have w:(E f∩old).card*p<O.card*q:=by
     rw [hc]
     by_cases ht:T=range p
     · rw [ht,card_range,k28 p q]
       exact Nat.mul_lt_mul_of_pos_right (by omega) hp
     · have ht':=Finset.ssubset_iff_subset_ne.mpr ⟨show T⊆range p from filter_subset _ _,ht⟩
       have hn:T.Nonempty:=by
        by_contra! h
        have r:T = ∅:=h
        rw [r] at hs
        have g (l:ℕ):edges p q ∅ l=0:=by
         induction l with
         | zero=>rfl
         | succ l ih=> simp [edges,ih]
        rw [g] at hs
        omega
       exact (natMulR p hs).trans_lt (s215 hp hpq cop T ht' hn)
    have hv:=k56 (·*q) b
    have t:=k56 (·*p) (show (E f \ old).card+(E f∩old).card+1=q by omega)
    simp only [k30,Nat.one_mul] at hv t
    rw [k28 q p] at t
    have hx:q*(univ.filter (fun j=>f j∉U)).card+1≤p*(E f \ old).card+p:=by
     rw [k28 q,k28 p (E f \ old).card]
     omega
    refine k68 ?_ (le_add_of_nonneg_left (by positivity))
    dsimp [a]
    rw [k145,k145,← k59,← k59]
    rw [← div_eq_mul_inv,div_div,← k138,div_le_div_iff₀ (by positivity) (by positivity),k150]
    simpa only [k61,k60,k63] using pow_le_pow_right₀ v hx
 have k:=k4 o
 rw [sum_add_distrib,sum_const,nsmul_eq_mul,← mul_sum] at k
 have c:=s219 hR U A
 have hb:((U.card:ℝ)+1)^p≤(2*(old.card:ℝ)+1)^p:=
  powLeft (by positivity) (by exact_mod_cast Nat.succ_le_succ u) _
 exact k.trans (k62 (le_refl _) (mulLeft (c.trans hb) (by positivity)))
theorem s129 {p q R:ℕ} (hp:0<p) (hpq:p≤q) (cop:p.Coprime q)
 (hR:1≤R) (hα:0<(p:ℝ)/q) (A:FSet (Fin p→Fin (R^q)))
 (label:(Fin p→Fin (R^q))→u16→Fin (R^q))
 (hslot:∀ f∈A,∀ j:Fin p,label f (.inl j.val)=f j)
 (E:(Fin p→Fin (R^q))→FSet (Sym2 (Fin (R^q))))
 (hsub:∀ f∈A,E f⊆(u25 p q (range p)).image (Sym2.map (label f)))
 (hcard:∀ f∈A,(E f).card=q-1)
 (hloop:∀ f∈A,∀ e∈E f,¬ e.IsDiag) (r:ℕ) (hr:(2*r*q+1)^p≤R):
 (sparseRG (R^q) ((p:ℝ)/q) hα).real
  {G | 4*R^p≤(univ.filter (fun f:A=>(E f.val:Set _)⊆G.edgeSet)).card} ≤
  (2:ℝ)⁻¹^r:=by
 classical
 let t:=sparseP (R^q) ((p:ℝ)/q) hα
 have d:0<(R:ℝ):=by exact_mod_cast hR
 have c:(A.card:ℝ)≤((R:ℝ)^q)^p:=by
  exact_mod_cast (show A.card≤(R^q)^p by simpa using card_le_univ A)
 have n:(A.card:ℝ)*((R:ℝ)^p)⁻¹^(q-1)≤(R:ℝ)^p:=by
  refine (mulRight c (by positivity)).trans_eq ?_
  rw [k145,← div_eq_mul_inv,div_eq_iff (by positivity),← pow_succ',← k59,← k59,
   show q-1+1=q by omega,k28 q p]
 have a (j:ℕ) (hj:j< r) (h:Fin j→A):
  ∑ f:A,(t:ℝ) ^ (E f.val \ univ.biUnion (fun k=>E (h k).val)).card≤2*(R:ℝ)^p:=by
  let b:=univ.biUnion (fun k=>E (h k).val)
  have u:b.card≤ r*q:=calc
   _≤ ∑ k:Fin j,(E (h k).val).card:=k7
   _=j*(q-1):=by simp [hcard _ (h _).property]
   _≤_:=natMul hj.le (Nat.sub_le _ _)
  dsimp only [t]
  rw [s212 _ _ _ (hp.trans_le hpq)]
  change ∑ f:A,((R:ℝ)^p)⁻¹ ^ (E f.val \ b).card≤_
  rw [sum_coe_sort A (fun f=>((R:ℝ)^p)⁻¹ ^ (E f \ b).card)]
  refine (s131 hp hpq cop hR A label hslot E hsub hcard b).trans ?_
  have hb:(2*(b.card:ℝ)+1)^p≤(R:ℝ):=by
   have i:(2*b.card+1)^p≤R:=(Nat.pow_le_pow_left
    (show 2*b.card+1≤2*r*q+1 by nlinarith) p).trans hr
   exact_mod_cast i
  have hh:=mulLeft hb (by positivity:0≤(R:ℝ)^p/R)
  have o:(R:ℝ)^p/R*R=R^p:=div_mul_cancel₀ _ d.ne'
  rw [o] at hh
  linarith
 have h:=s202 t (fun f:A=>E f.val) (fun f=>hloop f.val f.property)
  r (4*R^p) (by positivity:0≤2*(R:ℝ)^p) a
 change _*(sparseRG (R^q) ((p:ℝ)/q) hα).real _≤_ at h
 push_cast at h
 rw [k145,← k138,k147 (by positivity)]
 have g:(4*(R:ℝ)^p)^r=(2*(R:ℝ)^p)^r*(2:ℝ)^r:=by rw [← k137]; ring
 rw [g,k77] at h
 rw [k63]
 apply le_of_mul_le_mul_left _ (by positivity:0<(2*(R:ℝ)^p)^r)
 simpa only [k141] using h
theorem s130 {p q R:ℕ} (hp:0<p) (hpq:p≤q) (cop:p.Coprime q)
 (hR:1≤R) (hα:0<(p:ℝ)/q) (A:FSet (Fin p→Fin (R^q)))
 (label:(Fin p→Fin (R^q))→u16→Fin (R^q))
 (hslot:∀ f∈A,∀ j:Fin p,label f (.inl j.val)=f j)
 (E:(Fin p→Fin (R^q))→FSet (Sym2 (Fin (R^q))))
 (hsub:∀ f∈A,E f⊆(u25 p q (range p)).image (Sym2.map (label f)))
 (hcard:∀ f∈A,(E f).card=q-1)
 (hloop:∀ f∈A,∀ e∈E f,¬ e.IsDiag):
 let mean:=A.card*((R:ℝ)^p)⁻¹^(q-1)
 (mean/2)^2*(sparseRG (R^q) ((p:ℝ)/q) hα).real
  {G | ((A.filter (fun f=>(E f:Set _)⊆G.edgeSet)).card:ℝ)≤ mean/2} ≤
  mean*((R:ℝ)^p/R)*(2*((q-1:ℕ):ℝ)+1)^p:=by
 classical
 intro mean
 let t:=sparseP (R^q) ((p:ℝ)/q) hα
 have ht:(t:ℝ)=((R:ℝ)^p)⁻¹:=s212 R p q (hp.trans_le hpq) hα
 have hm:∑ i∈A,(t:ℝ)^(E i).card=mean:=by simp +contextual [mean,hcard,ht]
 have h:=s252 t A E hloop (mean/2) (by dsimp [mean]; positivity)
 dsimp only at h
 rw [hm,show mean - mean/2=mean/2 by ring] at h
 refine h.trans ?_
 let a:=((R:ℝ)^p/R)*(2*((q-1:ℕ):ℝ)+1)^p
 have b (i) (hi:i∈A):∑ j∈A,(t:ℝ)^((E i∪E j).card) ≤
  (t:ℝ)^(E i).card*(mean+a):=by
  have he (j):(E i∪E j).card=(E i).card+(E j \ E i).card:=by
   rw [union_comm,← card_sdiff_add_card,k135]
  simp_rw [he,k60]
  rw [← mul_sum]
  apply mulLeft _ (k64 t.property.1 _)
  rw [ht]
  simpa only [mean,a,hcard i hi] using s131 hp hpq cop hR A label hslot E hsub hcard (E i)
 have hb:=k4 b
 rw [← sum_mul,hm] at hb
 change _≤ mean*_*_
 dsimp only [a] at hb
 nlinarith
theorem s68 {p q R:ℕ} (hp:0<p) (hpq:p≤q) (cop:p.Coprime q)
 (hR:1≤R) (hα:0<(p:ℝ)/q) (s:Root p q) (a:Root p q→Fin (R^q))
 (ha:k53 a) (r:ℕ) (hr:(2*r*q+1)^p≤R):
 (sparseRG (R^q) ((p:ℝ)/q) hα).real
  {G | 4*R^p≤(endpointSet G ({a s}ᶜ) s (fun j=>a j.val)).toFinset.card}≤(2:ℝ)⁻¹^r:=by
 classical
 let n:=R^q
 let A:=univ.filter (fun w:Fin p→Fin n=>k53 (k50 a w))
 let c:=u161 (a s) a
 let b (w:Fin p→Fin n):=(u25 p q (range p)).image (Sym2.map (c w))
 let E (w:Fin p→Fin n):=(b w).erase s(w s.1,a s)
 have g (w:Fin p→Fin n) (hw:w∈A):k53 (k50 a w):=(k0.mp hw).2
 have d (w:Fin p→Fin n) (hw:w∈A):
  b w=u52 (s208 a w (g w hw)) (fun _=>0):=
  (s209 hp hpq (a s) a w (g w hw)).symm
 have o (w:Fin p→Fin n) (hw:w∈A):(E w).card=q-1:=by
  have y:s(w s.1,a s)∈b w:=by
   rw [d w hw]
   exact k124.mpr ⟨_,(s112 _ _).mpr (k80 ⟨s,rfl⟩),rfl⟩
  change ((b w).erase _).card=_
  rw [card_erase_of_mem y,d w hw,u53 hp hpq]
 have v (w:Fin p→Fin n) (hw:w∈A) (e) (he:e∈E w):¬ e.IsDiag:=
  s145 _ _ ((d w hw) ▸ (k17.mp he).2)
 have ht:=s129 hp hpq cop hR hα A c
  (fun w _ i=>by simp [c,u161,i.isLt]) E (fun _ _=>erase_subset _ _) o v r hr
 let μ:=sparseRG n ((p:ℝ)/q) hα
 have:ProbMeas μ:=by dsimp [μ,sparseRG]; infer_instance
 refine (probMono (μ:=μ) ?_).trans ht
 intro G hG
 let W:=univ.filter (fun f:A=>(E f.val:Set _)⊆G.edgeSet)
 have u:(endpointSet G ({a s}ᶜ) s (fun j=>a j.val)).toFinset⊆W.image (fun f=>f.val s.1):=by
  intro z hz
  obtain ⟨w,ho,hclean,hi,hs,hedges,hpath⟩:=k47.mp hz
  have k (i) (t:Root p q):w i≠a t:=by
   by_cases ht:t=s
   · subst t
     exact hclean i
   · exact hs i ⟨t,ht⟩
  have x:k53 (k50 a w):=by
   rintro (i | i) (j | j) h
   · exact k56 k51 (ha h)
   · exact k115 (k j i h.symm)
   · exact k115 (k i j h)
   · exact k56 k52 (hi h)
  let f:A:=⟨w,k0.mpr ⟨k2 _,x⟩⟩
  refine k1.mpr ⟨f,k0.mpr ⟨k2 _,?_⟩,ho⟩
  intro e he
  obtain ⟨hne,he'⟩:=k17.mp (show e∈(b w).erase s(w s.1,a s) from he)
  rw [d w f.property] at he'
  obtain ⟨edge,hm,rfl⟩:=k124.mp he'
  rcases (s112 _ _).mp hm with ⟨t,rfl⟩ | ⟨i,j,hij,rfl⟩
  · exact hedges ⟨t,fun ht=>hne (ht ▸ rfl)⟩
  · have h:=hpath ⟨i.val,by have:=j.isLt; omega⟩
    have eq:(⟨i.val+1,by have:=j.isLt; omega⟩:Fin p)=j:=k84 hij.symm
    change G.Adj (w j) (w i)
    simpa only [eq] using h.symm
 exact hG.trans ((k3 u).trans k11)
theorem s67 {p q:ℕ} (hp:0<p) (hpq:p≤q) (cop:p.Coprime q)
 (hα:0<(p:ℝ)/q) (s:Root p q):∃ M:ℕ,∀ m≥M,
 let R:=2^(8*zd (m-1)^10)
 let n:=R^q
 (sparseRG n ((p:ℝ)/q) hα).real
  {G | ∃ a:Root p q→Fin n,k53 a ∧
   4*R^p≤(endpointSet G ({a s}ᶜ) s (fun j=>a j.val)).toFinset.card}≤(n:ℝ)⁻¹:=by
 classical
 let k:=fcard (Root p q)
 let b:=q*(k+1)
 obtain ⟨M,hM⟩:=s76 ((2*b*q+1)^p) p
 refine ⟨max M 2,fun m hm=>?_⟩
 let T:=zd (m-1)
 let N:=8*T^10
 let r:=b*N
 let R:=2^N
 let n:=R^q
 have e:m≤T:=u78 m (by omega)
 have f:T≤N:=by
  have hT:T≤T^10:=lePow (by decide) T
  dsimp [N]
  omega
 have hN:1≤N:=by omega
 have hr:(2*r*q+1)^p≤R:=calc
  _≤((2*b*q+1)*N)^p:=Nat.pow_le_pow_left (by dsimp [r]; nlinarith) _
  _=(2*b*q+1)^p*N^p:=k137 _ _ _
  _≤R:=hM _ (by omega)
 let μ:=sparseRG n ((p:ℝ)/q) hα
 have:ProbMeas μ:=by dsimp [μ,sparseRG]; infer_instance
 let c (a:Root p q→Fin n):={G:SGraph (Fin n) | k53 a ∧
  4*R^p≤(endpointSet G ({a s}ᶜ) s (fun j=>a j.val)).toFinset.card}
 have d (a):μ.real (c a)≤(2:ℝ)⁻¹^r:=by
  by_cases ha:k53 a
  · have ht:=s68 hp hpq cop (onePow _ _ (by decide):1≤R) hα s a ha r hr
    simpa [c,ha,μ] using ht
  · simp [c,ha]
 have he:{G | ∃ a:Root p q→Fin n,k53 a ∧
  4*R^p≤(endpointSet G ({a s}ᶜ) s (fun j=>a j.val)).toFinset.card} =
  ⋃ a∈(univ:FSet (Root p q→Fin n)),c a:=by ext; simp [c]
 change μ.real _≤(n:ℝ)⁻¹
 rw [he]
 calc
  _≤ ∑ a:Root p q→Fin n,μ.real (c a):=probUnionFin _ _
  _≤ ∑ _:Root p q→Fin n,(2:ℝ)⁻¹ ^ r:=k4 (fun a _=>d a)
  _=(n:ℝ)^k*(2:ℝ)⁻¹^r:=by simp [k]
  _=_:=by
   have hn:(n:ℝ)=2^(N*q):=by simp [n,R,← k59]
   have hr':r=(N*q)*k+N*q:=by dsimp [r,b]; ring
   rw [hn,hr',k145,← k59,k60]
   field_simp
set_option maxHeartbeats 1200000 in
theorem s128 {p q R:ℕ} (hp:0<p) (hpq:p≤q)
 (cop:p.Coprime q) (hR:1≤R) (s:Root p q)
 (A:FSet (Fin p→Fin (R^q))) (label:(Fin p→Fin (R^q))→u16→Fin (R^q))
 (hslot:∀ f∈A,∀ j:Fin p,label f (.inl j.val)=f j)
 (E:(Fin p→Fin (R^q))→FSet (Sym2 (Fin (R^q))))
 (hsub:∀ f∈A,E f⊆((u25 p q (range p)).erase
  (u17 (s.1.val,some s.2.val))).image (Sym2.map (label f)))
 (hcard:∀ f∈A,(E f).card=q-1)
 (old:FSet (Sym2 (Fin (R^q)))) (U:FSet (Fin (R^q)))
 (hsupp:∀ x y,s(x,y)∈old→x∈U∧y∈U)
 (hout:∀ f∈A,f s.1∈U) (hfresh:∀ f∈A,∃ j,f j∉U):
 ∑ f∈A,((R:ℝ)^p)⁻¹ ^ (E f \ old).card≤((U.card:ℝ)+1)^p/R:=by
 classical
 have hr:0<(R:ℝ):=by exact_mod_cast hR
 have o:1≤(R:ℝ):=by exact_mod_cast hR
 let b:=u17 (s.1.val,some s.2.val)
 rw [k147 hr,sum_mul]
 refine (k4 (g:=fun f=>((R:ℝ)^q)⁻¹ ^ (univ.filter (fun j=>f j∉U)).card) ?_).trans
  (s219 hR U A)
 intro f hf
 let T:=(range p).filter (fun i=>label f (.inl i)∈U)
 let O:=univ.filter (fun j:Fin p=>f j∈U)
 have t:O.map Fin.valEmbedding=T:=by
  ext j
  constructor
  · rintro hj
    obtain ⟨i,hi,rfl⟩:=k124.mp hj
    exact k0.mpr ⟨k9.mpr i.isLt,(hslot f hf i).symm ▸ (k0.mp hi).2⟩
  · intro hj
    obtain ⟨hi,hu⟩:=k0.mp hj
    let i:Fin p:=⟨j,k9.mp hi⟩
    exact k124.mpr ⟨i,k0.mpr ⟨k2 _,(hslot f hf i) ▸ hu⟩,rfl⟩
 have hc:O.card=T.card:=by rw [← t,card_map]
 have e:s.1.val∈T:=k0.mpr ⟨k9.mpr s.1.isLt,(hslot f hf s.1).symm ▸ hout f hf⟩
 have hT:T⊂range p:=by
  refine Finset.ssubset_iff_subset_ne.mpr ⟨filter_subset _ _,?_⟩
  obtain ⟨j,hj⟩:=hfresh f hf
  intro h
  have hz:j.val∈T:=h.symm ▸ k9.mpr j.isLt
  exact hj ((hslot f hf j) ▸ (k0.mp hz).2)
 have r:=s86 hp hpq cop T hT ⟨_,e⟩
 have hd:b∈u25 p q T:=k124.mpr ⟨_,(u38 (some s.2.val)).mpr
  ⟨s.1.isLt,e,s.2.isLt⟩,rfl⟩
 have hs:=s13 p q (label f) old U {b} hsupp
 simp only [sdiff_singleton_eq_erase] at hs
 have d:=(k3 ((inter_subset_inter_right (hsub f hf)).trans hs)).trans k11
 change (E f∩old).card≤((u25 p q T).erase b).card at d
 rw [card_erase_of_mem hd,s26] at d
 have u:0<edges p q T p:=by rw [← s26]; exact k21.mpr ⟨_,hd⟩
 have n:=card_sdiff_add_card_inter (E f) old
 rw [hcard _ hf] at n
 have k:q-edges p q T p≤(E f \ old).card:=by omega
 have a:=card_filter_add_card_filter_not (s:=(univ:FSet (Fin p))) (fun j=>f j∈U)
 change O.card+(univ.filter (fun j=>f j∉U)).card=_ at a
 simp only [k10,k92] at a
 have c:(univ.filter (fun j=>f j∉U)).card=p-T.card:=by omega
 have hx:=r.trans (natMulR p k)
 rw [c,k145,k145,← k59,← k59,← div_eq_inv_mul,← k138,
  div_le_div_iff₀ (by positivity) (by positivity),k150]
 simpa only [k61,k28,k63] using pow_le_pow_right₀ o hx
theorem s59 {n:ℕ} {ι V:Type*} [k58 ι] [k58 V]
 (t:UnitI) (A:FSet ι) (v:ι→V) (E:ι→FSet (Sym2 (Fin n)))
 (hloop:∀ i∈A,∀ e∈E i,¬ e.IsDiag) (L:ℕ) {C:ℝ}
 (hrow:∀ i∈A,∑ j∈A.filter (fun j=>i≠j∧v i=v j),
  (t:ℝ)^((E j \ E i).card)≤C):
 let pairs:=(A ×ˢ A).filter (fun ij=>ij.1≠ij.2∧v ij.1=v ij.2)
 (L:ℝ)*(k78 (Fin n) t).real
  {G | L<(pairs.filter (fun ij=>((E ij.1∪E ij.2:FSet _):Set _)⊆G.edgeSet)).card} ≤
  (∑ i∈A,(t:ℝ)^(E i).card)*C:=by
 classical
 intro pairs
 let μ:=k78 (Fin n) t
 let a (ij:ι × ι):=E ij.1∪E ij.2
 let N (G:SGraph (Fin n)):=(pairs.filter (fun ij=>(a ij:Set _)⊆G.edgeSet)).card
 have hn (ij) (h:ij∈pairs) (e) (he:e∈a ij):¬ e.IsDiag:=by
  obtain ⟨hi,hj⟩:=k13.mp (k0.mp h).1
  exact (k16.mp he).elim (hloop _ hi _) (hloop _ hj _)
 have hm:=(s251 t pairs a hn).1
 change (L:ℝ)*μ.real {G | L<N G}≤_
 rw [← atoms μ (fun G=>L<N G),mul_sum]
 calc
  _≤ ∑ G,μ.real {G}*(N G:ℝ):=by
   apply k4
   intro G _
   split_ifs with h
   · rw [k63]
     exact mulLeft (by exact_mod_cast h.le) probNonneg
   · rw [mul_zero]
     exact k67 probNonneg (castPos _)
  _ = ∑ ij∈pairs,(t:ℝ)^(a ij).card:=by simpa [N,μ] using hm
  _≤_:=by
   rw [sum_mul]
   dsimp only [pairs]
   rw [sum_filter,sum_product]
   apply k4
   intro i hi
   have eq (j:ι):(a (i,j)).card=(E i).card+(E j \ E i).card:=by
    dsimp [a]
    rw [union_comm,← card_sdiff_add_card,k135]
   simp only [eq,k60]
   rw [← sum_filter,← mul_sum]
   exact mulLeft (hrow i hi) (k64 t.property.1 _)
theorem s48 {p q R:ℕ} (hp:0<p) (hpq:p≤q) (cop:p.Coprime q)
 (hR:1≤R) (hα:0<(p:ℝ)/q) (s:Root p q) (A:FSet (Fin p→Fin (R^q)))
 (label:(Fin p→Fin (R^q))→u16→Fin (R^q))
 (hslot:∀ f∈A,∀ j:Fin p,label f (.inl j.val)=f j)
 (E:(Fin p→Fin (R^q))→FSet (Sym2 (Fin (R^q))))
 (hsub:∀ f∈A,E f⊆((u25 p q (range p)).erase
  (u17 (s.1.val,some s.2.val))).image (Sym2.map (label f)))
 (hcard:∀ f∈A,(E f).card=q-1)
 (hloop:∀ f∈A,∀ e∈E f,¬ e.IsDiag)
 (U:(Fin p→Fin (R^q))→FSet (Fin (R^q))) (C:ℕ)
 (hsize:∀ f∈A,(U f).card≤C)
 (hsupp:∀ f∈A,∀ x y,s(x,y)∈E f→x∈U f∧y∈U f)
 (hout:∀ f∈A,f s.1∈U f)
 (hfresh:∀ i∈A,∀ j∈A,i≠j→i s.1=j s.1→∃ k,j k∉U i)
 (K L:ℕ) (hL:0<L):
 let mean:=A.card*((R:ℝ)^p)⁻¹^(q-1)
 (K+L:ℝ)≤ mean/2 →
 (sparseRG (R^q) ((p:ℝ)/q) hα).real
  {G | ((A.filter (fun f=>(E f:Set _)⊆G.edgeSet)).image (fun f=>f s.1)).card<K} ≤
  (mean*((R:ℝ)^p/R)*(2*((q-1:ℕ):ℝ)+1)^p)/(mean/2)^2 +
   mean*(((C:ℝ)+1)^p/R)/L:=by
 classical
 intro mean hm
 let t:=sparseP (R^q) ((p:ℝ)/q) hα
 let μ:=k78 (Fin (R^q)) t
 have:ProbMeas μ:=by dsimp [μ]; infer_instance
 have ht:(t:ℝ)=((R:ℝ)^p)⁻¹:=s212 R p q (hp.trans_le hpq) hα
 have hr:0<(R:ℝ):=by exact_mod_cast hR
 have hL':0<(L:ℝ):=by exact_mod_cast hL
 have hK':0≤(K:ℝ):=castPos K
 have a:0< mean/2:=by linarith
 have b (f) (hf:f∈A):=(hsub f hf).trans (image_mono _ (erase_subset _ _))
 have hl:=s130 hp hpq cop hR hα A label hslot E b hcard hloop
 have d (i) (hi:i∈A):
  ∑ j∈A.filter (fun j=>i≠j∧i s.1=j s.1),(t:ℝ)^((E j \ E i).card) ≤
  ((C:ℝ)+1)^p/R:=by
  rw [ht]
  let B:=A.filter (fun j=>i≠j∧i s.1=j s.1)
  have sub:B⊆A:=filter_subset _ _
  have hc:=s128 hp hpq cop hR s B label
   (fun f h=>hslot f (sub h)) E (fun f h=>hsub f (sub h)) (fun f h=>hcard f (sub h))
   (E i) (U i) (hsupp i hi) (fun f h=>(k0.mp h).2.2 ▸ hout i hi)
   (fun f h=>hfresh i hi f (sub h) (k0.mp h).2.1 (k0.mp h).2.2)
  exact hc.trans (div_le_div_of_nonneg_right (powLeft (by positivity)
   (by exact_mod_cast Nat.succ_le_succ (hsize i hi)) _) hr.le)
 have hc:=s59 t A (fun f=>f s.1) E hloop L d
 have c:∑ i∈A,(t:ℝ)^(E i).card=mean:=by simp +contextual [mean,ht,hcard]
 rw [c] at hc
 refine (s64 t A (fun f=>f s.1) E K L).trans (k62 ?_ ?_)
 · refine (probMono (μ:=μ) (s₂:={G | ((A.filter (fun f=>(E f:Set _)⊆G.edgeSet)).card:ℝ)≤ mean/2}) ?_).trans ((k147 (sq_pos_of_pos a)).mpr ?_)
   · intro G hg
     change ((A.filter (fun f=>(E f:Set _)⊆G.edgeSet)).card:ℝ)≤ mean/2
     exact (show ((A.filter (fun f=>(E f:Set _)⊆G.edgeSet)).card:ℝ)≤K+L by
      exact_mod_cast (show _≤K+L from Nat.le_of_lt hg)).trans hm
   · rw [k63]
     exact hl
 · apply (k147 hL').mpr
   rw [k63]
   exact hc
theorem s58 {p q R:ℕ} (hp:0<p) (hpq:p≤q)
 (cop:p.Coprime q) (hR:1≤R) (hα:0<(p:ℝ)/q) (s:Root p q)
 (a:Root p q→Fin (R^q)) (D:Set (Fin (R^q))) (A:FSet (Fin p→Fin (R^q)))
 (legal:∀ w∈A,k53 (k50 a w))
 (inside:∀ w∈A,∀ i,w i∈D)
 (colored:∀ w∈A,∀ v∈A,∀ i j,w i=v j→i=j)
 (K L:ℕ) (hL:0<L):
 let mean:=A.card*((R:ℝ)^p)⁻¹^(q-1)
 (K+L:ℝ)≤ mean/2 →
 (sparseRG (R^q) ((p:ℝ)/q) hα).real
  {G | (endpointSet G D s (fun j=>a j.val)).toFinset.card<K} ≤
  (mean*((R:ℝ)^p/R)*(2*((q-1:ℕ):ℝ)+1)^p)/(mean/2)^2 +
  mean*((((p+fcard (Root p q):ℕ):ℝ)+1)^p/R)/L:=by
 classical
 intro mean hm
 let n:=R^q
 let b:=u161 (a s) a
 let c (w:Fin p→Fin n):=(u25 p q (range p)).image (Sym2.map (b w))
 let E (w:Fin p→Fin n):=(c w).erase s(w s.1,a s)
 let U (w:Fin p→Fin n):=univ.image w∪univ.image a
 have f (w) (hw:w∈A):c w=u52 (s208 a w (legal w hw)) (fun _=>0):=
  (s209 hp hpq (a s) a w (legal w hw)).symm
 have u (w) (hw:w∈A):(E w).card=q-1:=by
  have I:s(w s.1,a s)∈c w:=by
   rw [f w hw]
   exact k124.mpr ⟨_,(s112 _ _).mpr (k80 ⟨s,rfl⟩),rfl⟩
  change ((c w).erase _).card=_
  rw [card_erase_of_mem I,f w hw,u53 hp hpq]
 have r (w) (hw:w∈A) (e) (he:e∈E w):¬ e.IsDiag:=
  s145 _ _ ((f w hw) ▸ (k17.mp he).2)
 have H (w) (_:w∈A):E w⊆((u25 p q (range p)).erase
  (u17 (s.1.val,some s.2.val))).image (Sym2.map (b w)):=by
  intro e he
  obtain ⟨hne,hmem⟩:=k17.mp (show e∈(c w).erase _ from he)
  obtain ⟨d,hd,rfl⟩:=k1.mp hmem
  refine k1.mpr ⟨d,k17.mpr ⟨?_,hd⟩,rfl⟩
  rintro rfl
  exact hne (by simp [b,u17,u161,s.1.isLt,s.2.isLt])
 have g (w:Fin p→Fin n) (i):w i∈U w:=
  k14 _ (k6 _ (k2 i))
 have ar (w:Fin p→Fin n) (i):a i∈U w:=
  k15 _ (k6 _ (k2 i))
 have hu (w:Fin p→Fin n):(U w).card≤p+fcard (Root p q):=by
  refine (k22 _ _).trans (k94 ?_ ?_) <;> exact k11.trans (by simp)
 have C (w) (hw:w∈A) (x y) (he:s(x,y)∈E w):x∈U w∧y∈U w:=by
  obtain ⟨edge,hmem,heq⟩:=k124.mp ((f w hw) ▸ (k17.mp he).2)
  rcases (s112 _ _).mp hmem with ⟨t,rfl⟩ | ⟨i,j,hij,rfl⟩
  · change s(w t.1,a t)=s(x,y) at heq
    rcases Sym2.eq_iff.mp heq with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · exact ⟨g _ _,ar _ _⟩
    · exact ⟨ar _ _,g _ _⟩
  · change s(w j,w i)=s(x,y) at heq
    rcases Sym2.eq_iff.mp heq with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> exact ⟨g _ _,g _ _⟩
 have B (w) (hw:w∈A) (v) (hv:v∈A) (hne:w≠v):∃ j,v j∉U w:=by
  by_contra! hall
  apply hne
  funext j
  rcases k16.mp (hall j) with h | h
  · obtain ⟨i,_,hi⟩:=k1.mp h
    exact (colored w hw v hv i j hi) ▸ hi
  · obtain ⟨t,_,ht⟩:=k1.mp h
    cases legal v hv (show k50 a v (.inl t)=k50 a v (.inr j) from ht)
 have h:=s48 hp hpq cop hR hα s A b
  (fun w _ i=>by simp [b,u161,i.isLt]) E H u r U _ (fun w _=>hu w)
  C (fun w _=>g w _) (fun w hw v hv hne _=>B w hw v hv hne) K L hL hm
 let μ:=sparseRG n ((p:ℝ)/q) hα
 have:ProbMeas μ:=by dsimp [μ,sparseRG]; infer_instance
 refine (probMono (μ:=μ) ?_).trans h
 intro G hG
 refine lt_of_le_of_lt (k3 ?_) hG
 intro z hz
 obtain ⟨w,hW,rfl⟩:=k1.mp hz
 obtain ⟨hw,hE⟩:=k0.mp hW
 let P:=s208 a w (legal w hw)
 have o (edge:Sym2 (Slots p q 1)) (hr:required (fun _=>0) edge)
  (hne:P.sym2Map edge≠s(w s.1,a s)):P.sym2Map edge∈G.edgeSet:=
  hE (k17.mpr ⟨hne,(f w hw).symm ▸ k124.mpr ⟨_,(s112 _ _).mpr hr,rfl⟩⟩)
 have k:=P.sym2Map.injective
 have F:P.sym2Map s(k51 (s.1,0),k52 s)=s(w s.1,a s):=rfl
 apply k47.mpr
 refine ⟨w,rfl,inside w hw,?_,?_,?_,?_⟩
 · exact fun i j hij=>k52.inj (legal w hw (show k50 a w (.inr i)=_ from hij))
 · intro i t he
   cases legal w hw (show k50 a w (.inr i)=k50 a w (.inl t.val) from he)
 · intro t
   apply o _ (k80 ⟨t.val,rfl⟩)
   intro he
   have hx:=Sym2.eq_iff.mp (k (he.trans F.symm))
   rcases hx with h | h
   · exact t.property (k52.inj h.2)
   · cases h.1
 · intro i
   apply G.adj_symm
   apply o _ (k81 ⟨_,_,rfl,rfl⟩)
   intro he
   rcases Sym2.eq_iff.mp (k (he.trans F.symm)) with h | h
   · cases h.2
   · cases h.1
theorem s60 {p q R b:ℕ} (hp:0<p) (hpq:p≤q)
 (cop:p.Coprime q) (hR:1≤R) (hα:0<(p:ℝ)/q) (s:Root p q)
 (place:Slots p q b ↪ Fin (R^q)) (D:Set (Fin (R^q)))
 (hD:∀ i j,place (.inl (i,j))∈D) (K L:ℕ) (hL:0<L):
 let mean:=(b:ℝ)^p*((R:ℝ)^p)⁻¹^(q-1)
 (K+L:ℝ)≤ mean/2 →
 (sparseRG (R^q) ((p:ℝ)/q) hα).real
  {G | (endpointSet G D s (fun j=>place (.inr j.val))).toFinset.card<K} ≤
  (mean*((R:ℝ)^p/R)*(2*((q-1:ℕ):ℝ)+1)^p)/(mean/2)^2 +
  mean*((((p+fcard (Root p q):ℕ):ℝ)+1)^p/R)/L:=by
 classical
 intro mean hm
 let w (f:Fin p→Fin b) (i:Fin p):=place (.inl (i,f i))
 let A:=univ.image w
 have hw:k53 w:=by
  intro f g h
  funext i
  exact k56 k119 (k51.inj (place.injective (congrFun h i)))
 have hc:(A.card:ℝ)=(b:ℝ)^p:=by simp [A,k18 _ hw]
 let a (t:Root p q):=place (.inr t)
 have e (v) (hv:v∈A):k53 (k50 a v):=by
  obtain ⟨f,_,rfl⟩:=k1.mp hv
  rintro (i|i) (j|j) h <;> have he:=place.injective h
  · exact k56 k51 (k52.inj he)
  · cases he
  · cases he
  · exact k56 k52 (k56 k118 (k51.inj he))
 have d (v) (hv:v∈A) (i):v i∈D:=by
  obtain ⟨f,_,rfl⟩:=k1.mp hv
  exact hD _ _
 have c (v) (hv:v∈A) (u) (hu:u∈A) (i j) (he:v i=u j):i=j:=by
  obtain ⟨f,_,rfl⟩:=k1.mp hv
  obtain ⟨g,_,rfl⟩:=k1.mp hu
  exact k56 k118 (k51.inj (place.injective he))
 have h:=s58 hp hpq cop hR hα s a D A e d c K L hL
 rw [hc] at h
 exact h hm
end
end ShelahSpencerH2
namespace ShelahSpencerH2.EdgeBlocks
open scoped BigOperators
open Finset Real Nat MeasureTheory ProbabilityTheory unitInterval
abbrev Edge (n:ℕ):={e:Sym2 (Fin n) // ¬ e.IsDiag}
def edge {n:ℕ} (u v:Fin n) (h:u≠v):Edge n:=
 ⟨s(u,v),by simpa [Sym2.mk_isDiag_iff] using h⟩
lemma edge_swap {n:ℕ} {u v:Fin n} (h:u≠v):
 edge u v h=edge v u h.symm:=
 k116 Sym2.eq_swap
lemma card_edge (n:ℕ):fcard (Edge n)=n.choose 2:=by
 have a:fcard (Edge n)=fcard ↑(Sym2.diagSet (α:=Fin n))ᶜ:=
  Fintype.card_congr (Equiv.subtypeEquivRight fun _=>Iff.rfl)
 rw [a,Sym2.card_diagSet_compl,k92]
noncomputable def u199 {n:ℕ} (G:SGraph (Fin n)):Edge n→Bool:=
 fun e=>by classical exact decide (e.1∈G.edgeSet)
def u200 {n:ℕ} (f:Edge n→Bool):SGraph (Fin n) where
 Adj u v:=∃ h:u≠v,f (edge u v h)=true
 symm:=⟨fun _ _ ⟨h,hf⟩=>⟨h.symm,by rw [← edge_swap h]; exact hf⟩⟩
 loopless:=⟨fun _ ⟨h,_⟩=>h rfl⟩
lemma u201 {n:ℕ} (f:Edge n→Bool) {u v:Fin n} (h:u≠v):
 (u200 f).Adj u v↔f (edge u v h)=true:=by
 constructor
 · rintro ⟨_,hf⟩; exact hf
 · intro hf; exact ⟨h,hf⟩
lemma s53 {n:ℕ} (f:Edge n→Bool):
 u199 (u200 f)=f:=by
 classical
 funext ⟨e,he⟩
 induction e using Sym2.ind with
 | _ u v =>
   have a:u≠v:=by simpa [Sym2.mk_isDiag_iff] using he
   simp only [u199,SimpleGraph.mem_edgeSet,u201 f a,Bool.decide_eq_true]
   rfl
lemma s45 {n:ℕ} (G:SGraph (Fin n)):
 u200 (u199 G)=G:=by
 classical
 ext u v
 by_cases huv:u=v
 · subst huv; simp [u200]
 · simp [u201 _ huv,u199,edge]
noncomputable def u204 (n:ℕ):SGraph (Fin n) ≃ (Edge n→Bool) where
 toFun:=u199
 invFun:=u200
 left_inv:=s45
 right_inv:=s53
noncomputable def u205 (p:ℝ) (b:Bool):ℝ:=
 if b then p else 1 - p
lemma s17 {p:ℝ} (hp0:0≤p) (hp1:p≤1) (b:Bool):
 0≤u205 p b:=by
 cases b <;> simp [u205] <;> linarith
lemma s218 (p:ℝ):∑ b:Bool,u205 p b=1:=by
 simp [u205]
lemma u208 {ι:Type*} [Fintype ι] [k58 ι] (p:ℝ):
 (∑ f:ι→Bool,∏ i:ι,u205 p (f i))=1:=by
 have h:=Fintype.prod_sum (fun (_:ι) (b:Bool)=>u205 p b)
 rw [← h]
 simp only [s218,prod_const_one]
noncomputable def mass {ι:Type*} [Fintype ι] [k58 ι] (p:ℝ)
 (P:(ι→Bool)→Prop):ℝ:=by
 classical
 exact ∑ f:ι→Bool,if P f then ∏ i:ι,u205 p (f i) else 0
lemma mass_nonneg {ι:Type*} [Fintype ι] [k58 ι] {p:ℝ} (hp0:0≤p) (hp1:p≤1)
 (P:(ι→Bool)→Prop):0≤ mass p P:=by
 classical
 unfold mass
 refine k20 fun f _=>?_
 split_ifs
 · exact prod_nonneg fun _ _=> s17 hp0 hp1 _
 · exact k72
lemma mass_true {ι:Type*} [Fintype ι] [k58 ι] (p:ℝ):
 mass p (fun _:ι→Bool=>True)=1:=by
 classical
 unfold mass
 simp only [↓reduceIte]
 exact u208 p
noncomputable def u212 (n:ℕ) (p:ℝ) (E:Set (SGraph (Fin n))):ℝ:=
 mass p (fun f:Edge n→Bool=>u200 f∈E)
lemma s16 (n:ℕ) (p:UnitI)
 (E:Set (SGraph (Fin n))):
 k78 (Fin n) p E=ENNReal.ofReal (u212 n (p:ℝ) E):=by
 classical
 let μ:=k78 (Fin n) p
 have v0:∀ G:SGraph (Fin n),MeasurableSet ({G}:Set (SGraph (Fin n))):=
  fun G=>k123 {G}
 have v6:μ E = ∑ G:SGraph (Fin n),if G∈E then μ {G} else 0:=by
  have v9:E = ⋃ G∈(univ.filter (fun G:SGraph (Fin n)=>G∈E)),({G}:Set _):=by
   ext G; simp
  conv_lhs=>rw [v9]
  rw [MeasureTheory.measure_biUnion_finset
   (fun G₁ _ G₂ _ hne=>Set.disjoint_singleton.mpr hne)
   (fun G _=>v0 G),sum_filter]
 have v1:∀ f:Edge n→Bool,
  μ {u200 f}=ENNReal.ofReal (∏ i:Edge n,u205 (p:ℝ) (f i)):=by
  intro f
  rw [SimpleGraph.binomialRandom_singleton]
  set G:=u200 f
  let T:=univ.filter (fun e:Edge n=>f e=true)
  have v4:G.edgeSet.ncard=T.card:=by
   have c:G.edgeSet=k117 '' (T:Set (Edge n)):=by
    ext e
    simp only [Set.mem_image,mem_coe,T,k0,k2,true_and]
    constructor
    · intro he
      have a:¬ e.IsDiag:=SimpleGraph.not_isDiag_of_mem_edgeSet G he
      refine ⟨⟨e,a⟩,?_,rfl⟩
      induction e using Sym2.ind with
      | _ u v =>
        have b:u≠v:=by simpa [Sym2.mk_isDiag_iff] using a
        exact (u201 f b).mp he
    · rintro ⟨⟨e',a⟩,hf,rfl⟩
      induction e' using Sym2.ind with
      | _ u v =>
        have b:u≠v:=by simpa [Sym2.mk_isDiag_iff] using a
        exact (u201 f b).mpr hf
   rw [c,Set.ncard_image_of_injective _ Subtype.val_injective,Set.ncard_coe_finset]
  have v8:(Nat.card (Fin n)).choose 2 - G.edgeSet.ncard=(univ \ T).card:=by
   rw [v4,Nat.card_eq_fintype_card,k92,← card_edge n,
    ← Finset.card_univ,card_sdiff,inter_univ]
  have v3:(∏ i:Edge n,u205 (p:ℝ) (f i)) =
   (p:ℝ) ^ T.card*(1 - (p:ℝ)) ^ (univ \ T).card:=by
   have v5:(univ:FSet (Edge n))=T∪(univ \ T):=
    (union_sdiff_of_subset (subset_univ T)).symm
   conv_lhs=>rw [v5]
   rw [prod_union disjoint_sdiff]
   congr 1
   · rw [prod_congr rfl (g:=fun _=>(p:ℝ)) (fun e he=>by
       have:=(k0.mp he).2; simp [u205,this]),prod_const]
   · rw [prod_congr rfl (g:=fun _=>1 - (p:ℝ)) (fun e he=>by
       have d:f e≠true:=by
        intro h; exact (k5.mp he).2 (k0.mpr ⟨k2 _,h⟩)
       have v7:f e=false:=Bool.eq_false_iff.mpr d
       simp [u205,v7]),prod_const]
  rw [v8,v4,v3,ENNReal.ofReal_mul (k64 p.2.1 _),
   ENNReal.ofReal_pow p.2.1,ENNReal.ofReal_pow (k134.mpr p.2.2)]
  congr 1
  · congr 1; exact (ENNReal.ofReal_eq_coe_nnreal p.2.1).symm
  · congr 1
    have hσ:((σ p:UnitI):ℝ)=1 - (p:ℝ):=rfl
    rw [← hσ]
    exact (ENNReal.ofReal_eq_coe_nnreal (σ p).2.1).symm
 rw [v6]
 have v2:(∑ G:SGraph (Fin n),if G∈E then μ {G} else 0) =
  ∑ f:Edge n→Bool,if u200 f∈E then μ {u200 f} else 0:=
  Fintype.sum_equiv (u204 n) _ _ (fun G=>by
   simp [u204,s45])
 rw [v2]
 simp_rw [v1]
 rw [u212,mass,ENNReal.ofReal_sum_of_nonneg (fun f _=>by
  split_ifs
  · exact prod_nonneg fun _ _=> s17 p.2.1 p.2.2 _
  · exact k72)]
 refine k132 rfl fun f _=>?_
 split_ifs <;> simp
def glue {ι:Type*} [k58 ι] (S:FSet ι)
 (f₁:{i // i∈S}→Bool) (f₂:{i // i∉S}→Bool):ι→Bool:=
 fun i=>if h:i∈S then f₁ ⟨i,h⟩ else f₂ ⟨i,h⟩
def u215 {ι:Type*} [k58 ι] (S:FSet ι):
 (ι→Bool) ≃ ({i // i∈S}→Bool) × ({i // i∉S}→Bool) where
 toFun f:=(fun x=>f x.1,fun x=>f x.1)
 invFun p:=glue S p.1 p.2
 left_inv f:=by funext i; simp only [glue]; split_ifs <;> rfl
 right_inv:=by
  rintro ⟨f₁,f₂⟩
  ext ⟨i,hi⟩ <;> simp [glue,hi]
lemma u216 {ι:Type*} [Fintype ι] [k58 ι] (S:FSet ι) (p:ℝ)
 (f₁:{i // i∈S}→Bool) (f₂:{i // i∉S}→Bool):
 (∏ i:ι,u205 p (glue S f₁ f₂ i)) =
  (∏ x:{i // i∈S},u205 p (f₁ x))*(∏ x:{i // i∉S},u205 p (f₂ x)):=by
 have v0:(univ:FSet ι)=S∪Sᶜ:=(union_compl S).symm
 conv_lhs=>rw [v0]
 rw [prod_union disjoint_compl_right]
 congr 1
 · rw [← prod_coe_sort S]
   refine prod_congr rfl fun x _=>by simp [glue,x.2]
 · rw [← prod_coe_sort Sᶜ]
   refine prod_bij (fun x _=>⟨x.1,mem_compl.mp x.2⟩)
    (fun _ _=>k2 _)
    (fun a _ b _ h=>k116 (by simpa using k56 k117 h))
    (fun y _=>⟨⟨y.1,mem_compl.mpr y.2⟩,k2 _,rfl⟩)
    (fun x _=>by
     have hx:x.1∉S:=mem_compl.mp x.2
     simp [glue,hx])
lemma s111 {ι:Type*} [Fintype ι] [k58 ι] (T:FSet ι) (p:ℝ)
 (P:(ι→Bool)→Prop)
 (hdep:∀ f g:ι→Bool,(∀ i∈T,f i=g i)→(P f↔P g)):
 mass p P =
  mass p (fun f₁:{i // i∈T}→Bool=>P (glue T f₁ (fun _=>false))):=by
 classical
 unfold mass
 rw [← Equiv.sum_comp (u215 T).symm]
 simp only [u215,Equiv.coe_fn_symm_mk,Fintype.sum_prod_type]
 refine k132 rfl fun f₁ _=>?_
 have hP:∀ f₂:{i // i∉T}→Bool,
  P (glue T f₁ f₂)↔P (glue T f₁ (fun _=>false)):=fun f₂ =>
  hdep _ _ (fun i hi=>by simp [glue,hi])
 have a:∀ f₂:{i // i∉T}→Bool,
  (if P (glue T f₁ f₂) then ∏ i:ι,u205 p (glue T f₁ f₂ i) else 0) =
  (if P (glue T f₁ (fun _=>false)) then ∏ x:{i // i∈T},u205 p (f₁ x) else 0) *
   ∏ x:{i // i∉T},u205 p (f₂ x):=by
  intro f₂
  rw [u216]
  by_cases h0:P (glue T f₁ (fun _=>false))
  · rw [if_pos ((hP f₂).mpr h0),if_pos h0]
  · rw [if_neg (fun h=>h0 ((hP f₂).mp h)),if_neg h0,zero_mul]
 simp_rw [a,← mul_sum]
 rw [u208,k141]
lemma u218 {ι κ:Type*} [Fintype ι] [k58 ι] [k58 κ]
 (idx:FSet κ) (T:κ→FSet ι)
 (hdisj:k87 (idx:Set κ) T) (p:ℝ)
 (P:κ→(ι→Bool)→Prop)
 (hdep:∀ k∈idx,∀ f g:ι→Bool,(∀ i∈T k,f i=g i)→(P k f↔P k g)):
 mass p (fun f=>∀ k∈idx,P k f) = ∏ k∈idx,mass p (P k):=by
 classical
 induction idx using Finset.induction_on with
 | empty =>
   simp only [notMem_empty,IsEmpty.forall_iff,implies_true,prod_empty]
   exact mass_true p
 | insert a s has ih =>
   have v2:k87 (s:Set κ) T:=
    hdisj.subset (subset_insert a s)
   have v0:k57 (T a) (s.biUnion T):=by
    rw [disjoint_biUnion_right]
    intro k hk
    exact hdisj (mem_insert_self a s) (mem_insert_of_mem hk) (fun h=>has (h ▸ hk))
   have v1:∀ k∈s,∀ f g:ι→Bool,(∀ i∈T k,f i=g i)→(P k f↔P k g):=
    fun k hk=>hdep k (mem_insert_of_mem hk)
   rw [prod_insert has,← ih v2 v1]
   unfold mass
   rw [← Equiv.sum_comp (u215 (T a)).symm]
   simp only [u215,Equiv.coe_fn_symm_mk,Fintype.sum_prod_type]
   have q:∀ f₁ f₂,P a (glue (T a) f₁ f₂)↔P a (glue (T a) f₁ (fun _=>false)):=
    fun f₁ f₂=>hdep a (mem_insert_self a s) _ _ (fun i hi=>by simp [glue,hi])
   have r:∀ f₁ f₂,(∀ k∈s,P k (glue (T a) f₁ f₂)) ↔
    (∀ k∈s,P k (glue (T a) (fun _=>false) f₂)):=fun f₁ f₂=>by
    refine forall₂_congr fun k hk=>v1 k hk _ _ fun i hi=>?_
    have c:i∉T a:=disjoint_right.mp v0 (k8.mpr ⟨k,hk,hi⟩)
    simp [glue,c]
   have n:∀ f₁ f₂,
    (if ∀ k∈insert a s,P k (glue (T a) f₁ f₂) then
     ∏ i:ι,u205 p (glue (T a) f₁ f₂ i) else 0) =
    (if P a (glue (T a) f₁ (fun _=>false)) then
     ∏ x:{i // i∈T a},u205 p (f₁ x) else 0) *
    (if ∀ k∈s,P k (glue (T a) (fun _=>false) f₂) then
     ∏ x:{i // i∉T a},u205 p (f₂ x) else 0):=by
    intro f₁ f₂
    rw [u216]
    have b:(∀ k∈insert a s,P k (glue (T a) f₁ f₂)) ↔
     P a (glue (T a) f₁ (fun _=>false)) ∧
     ∀ k∈s,P k (glue (T a) (fun _=>false) f₂):=by
     simp only [k12,forall_eq_or_imp,q,r]
    by_cases h1:P a (glue (T a) f₁ (fun _=>false)) <;>
     by_cases h2:∀ k∈s,P k (glue (T a) (fun _=>false) f₂)
    · rw [if_pos (b.mpr ⟨h1,h2⟩),if_pos h1,if_pos h2]
    · rw [if_neg (fun h=>h2 (b.mp h).2),if_pos h1,if_neg h2,mul_zero]
    · rw [if_neg (fun h=>h1 (b.mp h).1),if_neg h1,zero_mul]
    · rw [if_neg (fun h=>h1 (b.mp h).1),if_neg h1,zero_mul]
   simp_rw [n,← mul_sum,← sum_mul]
   congr 1
   · have h1:=s111 (T a) p (P a) (hdep a (mem_insert_self a s))
     unfold mass at h1
     convert h1.symm
   · have d:=s111 (T a)ᶜ p (fun f=>∀ k∈s,P k f) (fun f g hfg=>by
       refine forall₂_congr fun k hk=>v1 k hk _ _ fun i hi=>?_
       exact hfg i (mem_compl.mpr (disjoint_right.mp v0
        (k8.mpr ⟨k,hk,hi⟩))))
     unfold mass at d
     have j:(∑ f₂:{i // i∉T a}→Bool,
      if ∀ k∈s,P k (glue (T a) (fun _=>false) f₂) then
       ∏ x:{i // i∉T a},u205 p (f₂ x) else 0) =
      ∑ f₁:{i // i∈(T a)ᶜ}→Bool,
       if ∀ k∈s,P k (glue (T a)ᶜ f₁ (fun _=>false)) then
        ∏ x:{i // i∈(T a)ᶜ},u205 p (f₁ x) else 0:=by
      refine sum_bij (fun f₂ _=>fun x=>f₂ ⟨x.1,mem_compl.mp x.2⟩)
       (fun _ _=>k2 _)
       (fun f₂ g₂ _ _ heq=>by
        funext ⟨i,hi⟩
        exact congrFun heq ⟨i,mem_compl.mpr hi⟩)
       (fun g _=>⟨fun x=>g ⟨x.1,mem_compl.mpr x.2⟩,k2 _,by
        funext ⟨i,hi⟩; rfl⟩)
       (fun f₂ _=>?_)
      have e:(∀ k∈s,P k (glue (T a) (fun _=>false) f₂)) ↔
       (∀ k∈s,P k (glue (T a)ᶜ (fun x=>f₂ ⟨x.1,mem_compl.mp x.2⟩) (fun _=>false))):=by
       refine forall₂_congr fun k hk=>v1 k hk _ _ fun i hi=>?_
       have c:i∉T a:=disjoint_right.mp v0 (k8.mpr ⟨k,hk,hi⟩)
       simp [glue,c]
      have o:(∏ x:{i // i∉T a},u205 p (f₂ x)) =
       ∏ x:{i // i∈(T a)ᶜ},u205 p (f₂ ⟨x.1,mem_compl.mp x.2⟩):=by
       refine prod_bij (fun x _=>⟨x.1,mem_compl.mpr x.2⟩)
        (fun _ _=>k2 _)
        (fun x _ y _ h=>k116 (by simpa using k56 k117 h))
        (fun y _=>⟨⟨y.1,mem_compl.mp y.2⟩,k2 _,rfl⟩)
        (fun _ _=>rfl)
      by_cases h0:∀ k∈s,P k (glue (T a) (fun _=>false) f₂)
      · rw [if_pos h0,if_pos (e.mp h0),o]
      · rw [if_neg h0,if_neg (fun h=>h0 (e.mpr h))]
     exact j.trans (by convert d.symm)
lemma s167 {n:ℕ} (t:UnitI) (E:Set (SGraph (Fin n))):
 (k78 (Fin n) t).real E=u212 n t E:=by
 rw [Measure.real,s16,ENNReal.toReal_ofReal]
 exact mass_nonneg t.2.1 t.2.2 _
end ShelahSpencerH2.EdgeBlocks
namespace ShelahSpencerH2
section
open Finset MeasureTheory EdgeBlocks
private def u220 {n:ℕ} (D A:Set (Fin n)) (e:Edge n):Prop:=
 ∃ x∈D,∃ y∈D∪A,e.val=s(x,y)
private lemma s18 {n:ℕ} {D F A:Set (Fin n)}
 (hDF:k57 D F) (hFA:k57 F A):
 k57 {e:Edge n | u220 D A e} {e | u220 F A e}:=by
 apply k49.mpr
 rintro e ⟨x,hx,y,hy,he⟩ ⟨u,hu,v,hv,hf⟩
 rcases Sym2.eq_iff.mp (he.symm.trans hf) with ⟨rfl,_⟩ | ⟨rfl,rfl⟩
 · exact k49.mp hDF hx hu
 · rcases hy with h | h
   · exact k49.mp hDF h hu
   · exact k49.mp hFA hu h
theorem s61 {n p q J K:ℕ} (t:UnitI) (r:Root p q)
 (a:s4 r→Fin n) (D:Fin J→Set (Fin n)) (V:Set (Fin n))
 (hV:∀ j,D j⊆V) (hd:Pairwise (fun i j=>k57 (D i) (D j)))
 (ha:∀ i,k57 (D i) (k46 a)) (δ:ℝ)
 (hδ:∀ i,(k78 (Fin n) t).real
  {G | (endpointSet G (D i) r a).toFinset.card<K}≤δ):
 (k78 (Fin n) t).real
  {G | (endpointSet G V r a).toFinset.card<K}≤δ^J:=by
 classical
 let B (i:Fin J):={G:SGraph (Fin n) | (endpointSet G (D i) r a).toFinset.card<K}
 let E (i:Fin J):=univ.filter (u220 (D i) (k46 a))
 have k:((univ:FSet (Fin J)):Set (Fin J)).PairwiseDisjoint E:=by
  intro i _ j _ hij
  exact k25.mpr fun _ he hf=>k49.mp
   (s18 (hd hij) (ha j)) (k0.mp he).2 (k0.mp hf).2
 have u (i:Fin J) (f g:Edge n→Bool) (h:∀ e∈E i,f e=g e):
  u200 f∈B i↔u200 g∈B i:=by
  have b (f g:Edge n→Bool) (hh:∀ e∈E i,f e=g e):
   endpointSet (u200 f) (D i) r a⊆endpointSet (u200 g) (D i) r a:=by
   have d (x y:Fin n) (hx:x∈D i) (hy:y∈D i∪k46 a)
    (he:(u200 f).Adj x y):(u200 g).Adj x y:=by
    obtain ⟨hne,hbit⟩:=he
    exact ⟨hne,(hh (edge x y hne) (k0.mpr
     ⟨k2 _,x,hx,y,hy,rfl⟩)).symm.trans hbit⟩
   rintro z ⟨w,hw,hD,hinj,haway,hroot,hpath⟩
   exact ⟨w,hw,hD,hinj,haway,fun s=>d _ _ (hD _) (k81 ⟨s,rfl⟩) (hroot s),
    fun j=>d _ _ (hD _) (k80 (hD _)) (hpath j)⟩
  have o:=Set.Subset.antisymm (b f g h) (b g f fun e he=>(h e he).symm)
  change (endpointSet (u200 f) _ _ _).toFinset.card<K↔_
  exact Iff.of_eq (k56 (fun T:Set (Fin n)=>T.toFinset.card<K) o)
 let μ:=k78 (Fin n) t
 have c:μ.real {G | ∀ i∈(univ:FSet (Fin J)),G∈B i} =
  ∏ i,μ.real (B i):=by
  simp only [μ,s167,u212]
  exact u218 univ E k t (fun i f=>u200 f∈B i) (fun i _=>u i)
 refine (probMono (μ:=μ) (s₂:={G | ∀ i∈(univ:FSet (Fin J)),G∈B i}) ?_).trans ?_
 · intro G hG i _
   refine lt_of_le_of_lt (Finset.card_le_card ?_) hG
   intro z hz
   obtain ⟨w,hw,hD,hs⟩:=k47.mp hz
   exact k47.mpr ⟨w,hw,fun j=>hV i (hD j),hs⟩
 · rw [c]
   simpa using prod_le_prod (s:=(univ:FSet (Fin J))) (fun i _=>probNonneg (μ:=μ) (s:=B i))
    (fun i _=>hδ i)
end
section
open Finset MeasureTheory
theorem s65 {p q R b J:ℕ} (hp:0<p) (hpq:p≤q)
 (cop:p.Coprime q) (hR:1≤R) (hα:0<(p:ℝ)/q) (s:Root p q)
 (a:Root p q ↪ Fin (R^q)) (V:FSet (Fin (R^q)))
 (room:J*(p*b)+fcard (Root p q)≤V.card) (K L:ℕ) (hL:0<L):
 let mean:=(b:ℝ)^p*((R:ℝ)^p)⁻¹^(q-1)
 (K+L:ℝ)≤ mean/2 →
 (sparseRG (R^q) ((p:ℝ)/q) hα).real
  {G | (endpointSet G V s (fun j=>a j.val)).toFinset.card<K} ≤
  ((mean*((R:ℝ)^p/R)*(2*((q-1:ℕ):ℝ)+1)^p)/(mean/2)^2 +
  mean*((((p+fcard (Root p q):ℕ):ℝ)+1)^p/R)/L)^J:=by
 classical
 intro mean hm
 let g:=V \ univ.map a
 have o:J*(p*b)≤g.card:=by
  have hc:=card_sdiff_add_card_inter V (univ.map a)
  have hi:=k3 (inter_subset_right (s₁:=V) (s₂:=univ.map a))
  simp only [card_map,k10] at hi
  dsimp [g]
  omega
 obtain ⟨f⟩:=Function.Embedding.nonempty_of_card_le
  (α:=Fin J × (Fin p × Fin b)) (β:=↥g) (by simpa using o)
 let v (i:Fin J) (c:Fin p × Fin b):=(f (i,c)).val
 have k {i j:Fin J} {c d:Fin p × Fin b} (h:v i c=v j d):
  (i,c)=(j,d):=f.injective (k116 h)
 have e (i c u):v i c≠a u:=fun he =>
  (k5.mp (f (i,c)).property).2 (k124.mpr ⟨u,k2 _,he.symm⟩)
 let n (i:Fin J):Slots p q b ↪ Fin (R^q):=
  ⟨k50 (v i) a,by
   rintro (c|u) (d|w) h
   · exact k56 k51 (k56 k119 (k h))
   · exact (e i c w h).elim
   · exact (e i d u h.symm).elim
   · exact k56 k52 (a.injective h)⟩
 let D (i:Fin J):=k46 (v i)
 apply s61 _ s (fun j=>a j.val) D (V:Set _)
 · rintro i _ ⟨c,rfl⟩
   exact (k5.mp (f (i,c)).property).1
 · intro i j hij
   exact k49.mpr fun _ ⟨c,hc⟩ ⟨d,hd⟩ =>
    hij (k56 k118 (k (hc.trans hd.symm)))
 · intro i
   exact k49.mpr fun _ ⟨c,hc⟩ ⟨u,hu⟩=>e i c u.val (hc.trans hu.symm)
 · intro i
   exact s60 hp hpq cop hR hα s (n i) (D i)
    (fun j l=>⟨(j,l),rfl⟩) K L hL hm
theorem s241 {p q C x J:ℕ} (hp:0<p) (hpq:p≤q)
 (cop:p.Coprime q) (hx:0<x) (hC:0<C)
 (hα:0<(p:ℝ)/q) (s:Root p q)
 (V:(Root p q→Fin ((4*C*x)^q))→FSet (Fin ((4*C*x)^q)))
 (room:∀ a,k53 a →
  J*(p*(4*x*(4*C*x)^(q-1)))+fcard (Root p q)≤(V a).card):
 let R:=4*C*x
 let n:=R^q
 let k:=fcard (Root p q)
 let c:ℝ:=4*(C:ℝ)^p*(2*((q-1:ℕ):ℝ)+1)^p+4^p*((p+k:ℕ)+1:ℝ)^p
 (sparseRG n ((p:ℝ)/q) hα).real
  {G | ∃ a:Root p q→Fin n,k53 a ∧
   (endpointSet G (V a) s (fun j=>a j.val)).toFinset.card<x^p} ≤
  (n:ℝ)^k*(c/R)^J:=by
 classical
 intro R n k c
 let b:=4*x*R^(q-1)
 let μ:=sparseRG n ((p:ℝ)/q) hα
 have:ProbMeas μ:=by dsimp [μ,sparseRG]; infer_instance
 have hR:0<R:=by dsimp [R]; positivity
 have hR':(0:ℝ)<R:=by exact_mod_cast hR
 have hx':(0:ℝ)<x:=by exact_mod_cast hx
 have hm:(b:ℝ)^p*((R:ℝ)^p)⁻¹^(q-1)=(4*(x:ℝ))^p:=by
  simp only [b,k36,k33,k27,k137,k145,← k59]
  rw [k28 (q-1) p]
  field_simp
 have hK:((x^p:ℕ):ℝ)+(x^p:ℕ)≤(4*(x:ℝ))^p/2:=by
  have hh:(4:ℝ)≤4^p:=by
   simpa using pow_le_pow_right₀ (by norm_num:(1:ℝ)≤4) hp
  rw [k137,k27]
  nlinarith [mulRight hh (k64 hx'.le p)]
 let d (a:Root p q→Fin n):={G:SGraph (Fin n) | k53 a ∧
  (endpointSet G (V a) s (fun j=>a j.val)).toFinset.card<x^p}
 have e (a):μ.real (d a)≤(c/R)^J:=by
  by_cases ha:k53 a
  · have h:=s65 (b:=b) (J:=J) hp hpq cop hR hα s
      ⟨a,ha⟩ (V a) (room a ha) (x^p) (x^p) (k66 hx _) (by rw [hm]; exact hK)
    rw [hm] at h
    have f:(R:ℝ)^p=(4*(x:ℝ))^p*(C:ℝ)^p:=by
     rw [← k137]
     congr 1
     dsimp [R]
     push_cast
     ring
    have i:((4*(x:ℝ))^p*((R:ℝ)^p/R)*(2*((q-1:ℕ):ℝ)+1)^p) /
     ((4*(x:ℝ))^p/2)^2+(4*(x:ℝ))^p*((((p+k:ℕ):ℝ)+1)^p/R)/(x^p:ℕ)=c/R:=by
     dsimp [c]
     rw [f,k27,k137]
     field_simp
     ring
    rw [i] at h
    simp only [d,ha,true_and]
    exact h
  · have hc:0≤ c:=by dsimp [c]; positivity
    simpa [d,ha] using k64 (div_nonneg hc hR'.le) J
 have g:{G | ∃ a:Root p q→Fin n,k53 a ∧
  (endpointSet G (V a) s (fun j=>a j.val)).toFinset.card<x^p} =
  ⋃ a∈(univ:FSet (Root p q→Fin n)),d a:=by ext; simp [d]
 rw [g]
 calc
  _≤ ∑ a:Root p q→Fin n,μ.real (d a):=probUnionFin _ _
  _≤ ∑ _:Root p q→Fin n,(c/R)^J:=k4 (fun a _=>e a)
  _=_:=by simp [k]
theorem s63 {p q:ℕ} (hp:0<p) (hpq:p≤q)
 (cop:p.Coprime q) (hα:0<(p:ℝ)/q) (s:Root p q) (power:ℕ):
 ∃ d M:ℕ,∀ m≥M,
 let R:=2^(8*zd (m-1)^10)
 let n:=R^q
 ∀ V:(Root p q→Fin n)→FSet (Fin n),(∀ a,n≤2*(V a).card) →
 (sparseRG n ((p:ℝ)/q) hα).real
  {G | ∃ a:Root p q→Fin n,k53 a ∧
   (endpointSet G (V a) s (fun j=>a j.val)).toFinset.card<(R/2^d)^p} ≤
  ((n:ℝ)^power)⁻¹:=by
 classical
 let k:=fcard (Root p q)
 let J:=q*k+q*power+1
 let e:=4*J*p+k
 let C:=2^e
 let c:=4*C^p*(2*(q-1)+1)^p+4^p*(p+k+1)^p
 refine ⟨e+2,max 2 (max (e+2) (c^J)),fun m hm=>?_⟩
 let D:=zd (m-1)
 let N:=8*D^10
 let R:=2^N
 let n:=R^q
 let x:=2^(N-(e+2))
 have hD:=u78 m (by omega)
 have hN:m≤N:=calc
  m≤D:=hD
  _≤D^10:=lePow (by decide) _
  _≤N:=by dsimp [N]; omega
 have F:e+2≤N:=by omega
 have hC:0<C:=by dsimp [C]; positivity
 have hx:0<x:=by dsimp [x]; positivity
 have he:e≤C:=e.lt_two_pow_self.le
 have hR:0<R:=by dsimp [R]; positivity
 have f:4*C*x=R:=by
  have y:N=(e+2)+(N-(e+2)):=by omega
  change 4*2^e*2^(N-(e+2))=2^N
  conv_rhs=>rw [y,k60,k60]
  ring
 have v:R/2^(e+2)=x:=by
  rw [← f,k60]
  change 4*C*x/(C*4)=x
  rw [k28 4 C,k28 (C*4) x]
  exact Nat.mul_div_cancel _ (by positivity)
 intro _ _ V hV
 have h (u:ℕ) (hu:4*C*x=u)
  (W:(Root p q→Fin (u^q))→FSet (Fin (u^q))) (half:∀ a,u^q≤2*(W a).card):
  (sparseRG (u^q) ((p:ℝ)/q) hα).real
   {G | ∃ a:Root p q→Fin (u^q),k53 a ∧
    (endpointSet G (W a) s (fun j=>a j.val)).toFinset.card<x^p} ≤
   ((u^q:ℕ):ℝ)^k*((c:ℝ)/u)^J:=by
  subst u
  have o:∀ a,k53 a →
   J*(p*(4*x*(4*C*x)^(q-1)))+k≤(W a).card:=by
   intro a _
   have hq:1≤q:=hp.trans_le hpq
   let b:=4*x*(4*C*x)^(q-1)
   have hb:0<b:=by dsimp [b]; positivity
   have hn:(4*C*x)^q=C*b:=by
    calc
     _=(4*C*x)^(q-1)*(4*C*x):=by rw [← k61,subAdd hq]
     _=_:=by dsimp [b]; ring
   have z:4*J*p≤C:=by dsimp [e] at he; omega
   have E:k≤C:=by dsimp [e] at he; omega
   have r:4*k≤C*b:=by
    have w:4≤b:=by
     have A:0<(4*C*x)^(q-1):=by positivity
     dsimp [b]
     nlinarith
    nlinarith [natMulL C w]
   have B:=natMulR b z
   have hh:=hn.ge.trans (half a)
   change J*(p*b)+k≤_
   nlinarith
  have g:=s241 (C:=C) (x:=x) (J:=J) hp hpq cop hx hC hα s W o
  have i:(c:ℝ)=4*(C:ℝ)^p*(2*((q-1:ℕ):ℝ)+1)^p+4^p*((p+k:ℕ)+1:ℝ)^p:=by
   dsimp [c]
   push_cast
   ring
  rw [i]
  exact g
 have g':=h R f V hV
 change (sparseRG n ((p:ℝ)/q) hα).real
  {G | ∃ a:Root p q→Fin n,k53 a ∧
   (endpointSet G (V a) s (fun j=>a j.val)).toFinset.card<(R/2^(e+2))^p}≤((n:ℝ)^power)⁻¹
 rw [v]
 refine g'.trans ?_
 have t:c^J≤R:=(show c^J≤N by omega).trans N.lt_two_pow_self.le
 have hc':(c:ℝ)^J≤R:=by exact_mod_cast t
 have hR':0<(R:ℝ):=by exact_mod_cast hR
 have hn':(n:ℝ)=(R:ℝ)^q:=by simp [n]
 change (n:ℝ)^k*((c:ℝ)/R)^J≤((n:ℝ)^power)⁻¹
 rw [hn',div_pow,← k59,inv_eq_one_div]
 rw [← k59]
 apply (k147 (k66 hR' (q*power))).2
 rw [← mul_div_assoc]
 rw [div_mul_eq_mul_div,div_le_one (k66 hR' J)]
 calc
  _≤(R:ℝ)^(q*k)*R*(R:ℝ)^(q*power):=by gcongr
  _=_:=by rw [show J=q*k+q*power+1 from rfl,k61,k60]; ring
theorem s148 {n:ℕ} {ι:Type*} [k58 ι] (t:UnitI)
 (P N:FSet (Fin n)) (J:FSet ι) (W:ι→FSet (Fin n))
 (onEdges off:FSet (Sym2 (Fin n))) (hd:k57 off onEdges)
 (h0:∀ e∈off,¬ e.IsDiag) (h1:∀ e∈onEdges,¬ e.IsDiag)
 (hPN:k57 P N) (hPW:∀ j∈J,k57 P (W j))
 (hWN:∀ j∈J,k57 (W j) N) (hWW:k87 (J:Set ι) W)
 (hfree:∀ v∈P,∀ w∈N∪J.biUnion W,s(v,w)∉off∧s(v,w)∉onEdges):
 let u:=((1-(t:ℝ))^N.card) * ∏ j∈J,(1-(1-(t:ℝ))^(W j).card)
 (k78 (Fin n) t).real
  {G | ((onEdges:Set _)⊆G.edgeSet∧∀ e∈off,e∉G.edgeSet) ∧
   ∀ v∈P,¬ ((∀ w∈N,¬ G.Adj v w)∧∀ j∈J,∃ w∈W j,G.Adj v w)} =
 ((t:ℝ)^onEdges.card*(1-(t:ℝ))^off.card)*(1-u)^P.card:=by
 classical
 intro u
 let μ:=k78 (Fin n) t
 let D:={G:SGraph (Fin n) | (onEdges:Set _)⊆G.edgeSet∧∀ e∈off,e∉G.edgeSet}
 let A:=fun v:Fin n=>{G:SGraph (Fin n) |
  (∀ w∈N,¬ G.Adj v w)∧∀ j∈J,∃ w∈W j,G.Adj v w}
 have a:μ.real D=_:=s153 t off onEdges hd h0 h1
 have d (S:FSet (Fin n)) (hS:S⊆P):
  μ.real (D∩⋂ i∈S,A i)=μ.real D * ∏ _i∈S,u:=by
  rw [a,prod_const]
  have c:D∩⋂ i∈S,A i = {G | G∈D∧∀ i∈S,G∈A i}:=by ext; simp
  rw [c]
  exact s149 t S N J W onEdges off hd h0 h1 (hPN.mono_left hS)
   (fun j hj=>(hPW j hj).mono_left hS) hWN hWW (fun v hv=>hfree v (hS hv))
 have b:=s84 μ D
  (k123 _) A
  (fun _=>k123 _)
  P (fun _=>u) d P ∅ (Subset.rfl) (empty_subset _) (by simp)
 have c:(D∩⋂ i∈(∅:FSet (Fin n)),A i) \ (⋃ i∈P,A i) =
  {G | G∈D∧∀ i∈P,G∉A i}:=by ext; simp
 rw [c,a] at b
 simp only [k141,prod_const,card_empty,pow_zero] at b
 exact b
theorem s79 {n:ℕ} (t:UnitI) (revealed:FSet (Sym2 (Fin n)))
 (event:Set (SGraph (Fin n))) (ε:ℝ)
 (bound:∀ onEdges⊆revealed,
  let atom:={G:SGraph (Fin n) |
   (onEdges:Set _)⊆G.edgeSet∧∀ e∈revealed \ onEdges,e∉G.edgeSet}
  (k78 (Fin n) t).real (atom∩event) ≤
   (k78 (Fin n) t).real atom*ε):
 (k78 (Fin n) t).real event≤ε:=by
 classical
 let μ:=k78 (Fin n) t
 let atom (A:FSet (Sym2 (Fin n))):=
  {G:SGraph (Fin n) | (A:Set _)⊆G.edgeSet∧∀ e∈revealed \ A,e∉G.edgeSet}
 have a (G:SGraph (Fin n)):
  G∈atom (revealed.filter (·∈G.edgeSet)):=by
  refine ⟨fun _ he=>(k0.mp he).2,fun e he hg=>?_⟩
  exact (k5.mp he).2 (k0.mpr ⟨(k5.mp he).1,hg⟩)
 have f {A B} (hA:A⊆revealed) (hB:B⊆revealed) {G}
  (ha:G∈atom A) (hb:G∈atom B):A=B:=by
  ext e
  constructor
  · exact fun h=>by_contra fun hn=>hb.2 e (k5.mpr ⟨hA h,hn⟩) (ha.1 h)
  · exact fun h=>by_contra fun hn=>ha.2 e (k5.mpr ⟨hB h,hn⟩) (hb.1 h)
 have b:⋃ A∈revealed.powerset,atom A=Set.univ:=by
  apply Set.eq_univ_of_forall
  intro G
  exact k48.mpr ⟨_,k133.mpr (filter_subset _ _),a G⟩
 have c:∑ A∈revealed.powerset,μ.real (atom A)=1:=by
  rw [← measureReal_biUnion_finset (μ:=μ) (fun A hA B hB hne =>
   k49.mpr fun _ ha hb=>hne (f (k133.mp hA) (k133.mp hB) ha hb))
   (fun _ _=>k123 _),
   b,probReal_univ]
 have d:event⊆⋃ A∈revealed.powerset,atom A∩event:=by
  intro G hG
  exact k48.mpr ⟨_,k133.mpr (filter_subset _ _),a G,hG⟩
 calc
  μ.real event≤_:=probMono d (measFinite _ _)
  _≤ ∑ A∈revealed.powerset,μ.real (atom A∩event):=probUnionFin _ _
  _≤ ∑ A∈revealed.powerset,μ.real (atom A)*ε:=
   k4 fun A hA=>bound A (k133.mp hA)
  _=ε:=by rw [← sum_mul,c,k150]
end
section
open Finset
theorem s204 {p q R:ℕ} (hp:0<p) (hpq:p≤q)
 (cop:p.Coprime q) (hR:1≤R) (s:Root p q)
 (A:FSet (Fin p→Fin (R^q))) (label:(Fin p→Fin (R^q))→u16→Fin (R^q))
 (hslot:∀ f∈A,∀ j:Fin p,label f (.inl j.val)=f j)
 (E:(Fin p→Fin (R^q))→FSet (Sym2 (Fin (R^q))))
 (hsub:∀ f∈A,E f⊆((u25 p q (range p)).erase
  (u17 (s.1.val,some s.2.val))).image (Sym2.map (label f)))
 (hcard:∀ f∈A,(E f).card=q-1)
 (old:FSet (Sym2 (Fin (R^q)))) (U:FSet (Fin (R^q)))
 (hsupp:∀ x y,s(x,y)∈old→x∈U∧y∈U)
 (hout:∀ f∈A,f s.1∈U)
 (hpay:∀ f∈A,(∀ j,f j∈U)→¬ E f⊆old):
 ∑ f∈A,((R:ℝ)^p)⁻¹ ^ (E f \ old).card ≤
  (((U.card:ℝ)+1)^p+(U.card:ℝ)^p)/R:=by
 classical
 let F:=A.filter (fun f=>∃ j,f j∉U)
 let B:=A \ F
 have c:=s128 hp hpq cop hR s F label
  (fun f hf=>hslot f (k0.mp hf).1) E (fun f hf=>hsub f (k0.mp hf).1)
  (fun f hf=>hcard f (k0.mp hf).1) old U hsupp
  (fun f hf=>hout f (k0.mp hf).1) (fun _ hf=>(k0.mp hf).2)
 have a (f) (hf:f∈B) (j):f j∈U:=by
  obtain ⟨ha,hn⟩:=k5.mp hf
  exact by_contra fun hj=>hn (k0.mpr ⟨ha,j,hj⟩)
 let e (f:B) (j:Fin p):U:=⟨f.val j,a f.val f.property j⟩
 have d:B.card≤U.card^p:=by
  have h:=Fintype.card_le_of_injective e (fun f g he=>k116
   (funext fun j=>k56 k117 (congrFun he j)))
  simpa using h
 have hr:0<(R:ℝ):=by exact_mod_cast hR
 have k:1≤(R:ℝ):=by exact_mod_cast hR
 have i f (hf:f∈B):((R:ℝ)^p)⁻¹ ^ (E f \ old).card≤(R:ℝ)⁻¹:=by
  have hh:0<(E f \ old).card:=
   k21.mpr (sdiff_nonempty.mpr (hpay f (k5.mp hf).1 (a f hf)))
  rw [k145,← k59]
  apply inv_anti₀ hr
  simpa using pow_le_pow_right₀ k (k37 hp hh)
 have b:∑ f∈B,((R:ℝ)^p)⁻¹ ^ (E f \ old).card≤(U.card:ℝ)^p/R:=calc
  _≤ ∑ _f∈B,(R:ℝ)⁻¹:=k4 i
  _=(B.card:ℝ)/R:=by simp [div_eq_mul_inv]
  _≤_:=by gcongr; exact_mod_cast d
 rw [add_div]
 rw [← sum_sdiff (s₁:=F) (s₂:=A) (filter_subset _ _)]
 exact (k62 b c).trans_eq (k135 _ _)
end
section
open Finset MeasureTheory
theorem s132 {p q R:ℕ} (hp:0<p) (hpq:p≤q) (cop:p.Coprime q)
 (hR:1≤R) (A:FSet (Fin p→Fin (R^q)))
 (label:(Fin p→Fin (R^q))→u16→Fin (R^q))
 (hslot:∀ f∈A,∀ j:Fin p,label f (.inl j.val)=f j)
 (E:(Fin p→Fin (R^q))→FSet (Sym2 (Fin (R^q))))
 (hsub:∀ f∈A,E f⊆(u25 p q (range p)).image (Sym2.map (label f)))
 (hcard:∀ f∈A,(E f).card=q-1)
 (old:FSet (Sym2 (Fin (R^q))))
 (U:FSet (Fin (R^q))) (hsupp:∀ x y,s(x,y)∈old→x∈U∧y∈U)
 (htouch:∀ f∈A,∃ j,f j∈U):
 ∑ f∈A,((R:ℝ)^p)⁻¹ ^ (E f \ old).card ≤
  ((R:ℝ)^p/R)*((U.card:ℝ)+1)^p:=by
 classical
 have hr:0<(R:ℝ):=by exact_mod_cast hR
 have g:1≤(R:ℝ):=by exact_mod_cast hR
 let b (f:Fin p→Fin (R^q)):=((R:ℝ)^q)⁻¹ ^ (univ.filter (fun j=>f j∉U)).card
 have d (f) (hf:f∈A):
  ((R:ℝ)^p)⁻¹ ^ (E f \ old).card≤((R:ℝ)^p/R)*b f:=by
  let T:=(range p).filter (fun j=>label f (.inl j)∈U)
  let O:=univ.filter (fun j:Fin p=>f j∈U)
  have c:O.map Fin.valEmbedding=T:=by
   ext j
   constructor
   · rintro hj
     obtain ⟨i,hi,rfl⟩:=k124.mp hj
     exact k0.mpr ⟨k9.mpr i.isLt,(hslot f hf i).symm ▸ (k0.mp hi).2⟩
   · intro hj
     obtain ⟨hin,hu⟩:=k0.mp hj
     let i:Fin p:=⟨j,k9.mp hin⟩
     exact k124.mpr ⟨i,k0.mpr ⟨k2 _,(hslot f hf i) ▸ hu⟩,rfl⟩
  have hc:O.card=T.card:=by rw [← c,card_map]
  have hs:=(k3 (inter_subset_inter_right (hsub f hf))).trans
   (s12 p q (label f) old U hsupp)
  change (E f∩old).card≤edges p q T p at hs
  have he:=card_sdiff_add_card_inter (E f) old
  rw [hcard f hf] at he
  have a:=card_filter_add_card_filter_not (s:=(univ:FSet (Fin p))) (fun j=>f j∈U)
  change O.card+(univ.filter (fun j=>f j∉U)).card=_ at a
  simp only [k10,k92] at a
  have h:(E f∩old).card*p<O.card*q:=by
   rw [hc]
   by_cases ht:T=range p
   · rw [ht,card_range,k28 p q]
     exact Nat.mul_lt_mul_of_pos_right (by omega) hp
   · have ht':=Finset.ssubset_iff_subset_ne.mpr ⟨show T⊆range p from filter_subset _ _,ht⟩
     obtain ⟨i,hi⟩:=htouch f hf
     have hn:T.Nonempty:=⟨i.val,k0.mpr ⟨k9.mpr i.isLt,(hslot f hf i).symm ▸ hi⟩⟩
     exact (natMulR p hs).trans_lt (s215 hp hpq cop T ht' hn)
  have hv:=k56 (·*q) a
  have e:=k56 (·*p) (show (E f \ old).card+(E f∩old).card+1=q by omega)
  simp only [k30,Nat.one_mul] at hv e
  rw [k28 q p] at e
  have hx:q*(univ.filter (fun j=>f j∉U)).card+1≤p*(E f \ old).card+p:=by
   rw [k28 q,k28 p (E f \ old).card]
   omega
  dsimp [b]
  rw [k145,k145,← k59,← k59]
  rw [← div_eq_mul_inv,div_div,← k138,div_le_div_iff₀ (by positivity) (by positivity),k150]
  simpa only [k61,k60,k63] using pow_le_pow_right₀ g hx
 exact (k4 d).trans (by
  rw [← mul_sum]
  exact mulLeft (s219 hR U A) (by positivity))
theorem s203 {p q R:ℕ} (hp:0<p) (hpq:p≤q)
 (cop:p.Coprime q) (hR:1≤R) (s:Root p q)
 (A:FSet (Fin p→Fin (R^q))) (label:(Fin p→Fin (R^q))→u16→Fin (R^q))
 (hslot:∀ f∈A,∀ j:Fin p,label f (.inl j.val)=f j)
 (E:(Fin p→Fin (R^q))→FSet (Sym2 (Fin (R^q))))
 (hsub:∀ f∈A,E f⊆((u25 p q (range p)).erase
  (u17 (s.1.val,some s.2.val))).image (Sym2.map (label f)))
 (hcard:∀ f∈A,(E f).card=q-1)
 (old:FSet (Sym2 (Fin (R^q)))) (U:FSet (Fin (R^q)))
 (hsupp:∀ x y,s(x,y)∈old→x∈U∧y∈U)
 (hout:∀ f∈A,f s.1∈U):
 ∑ f∈A,((R:ℝ)^p)⁻¹ ^ (E f \ old).card ≤
  ((U.card:ℝ)+1)^p+(U.card:ℝ)^p:=by
 classical
 let F:=A.filter (fun f=>∃ j,f j∉U)
 let B:=A \ F
 have c:=s128 hp hpq cop hR s F label
  (fun f hf=>hslot f (k0.mp hf).1) E (fun f hf=>hsub f (k0.mp hf).1)
  (fun f hf=>hcard f (k0.mp hf).1) old U hsupp
  (fun f hf=>hout f (k0.mp hf).1) (fun _ hf=>(k0.mp hf).2)
 have b (f) (hf:f∈B) (j):f j∈U:=by
  obtain ⟨ha,hn⟩:=k5.mp hf
  exact by_contra fun hj=>hn (k0.mpr ⟨ha,j,hj⟩)
 let i (f:B) (j:Fin p):U:=⟨f.val j,b f.val f.property j⟩
 have e:B.card≤U.card^p:=by
  have h:=Fintype.card_le_of_injective i (fun f g he=>k116
   (funext fun j=>k56 k117 (congrFun he j)))
  simpa using h
 have d:1≤(R:ℝ):=by exact_mod_cast hR
 have k f:((R:ℝ)^p)⁻¹ ^ (E f \ old).card≤1:=
  k144 (by positivity) (inv_le_one_of_one_le₀ (one_le_pow₀ d))
 have a:∑ f∈B,((R:ℝ)^p)⁻¹ ^ (E f \ old).card≤(U.card:ℝ)^p:=calc
  _≤ ∑ _f∈B,(1:ℝ):=k4 fun f _=>k f
  _=(B.card:ℝ):=by simp
  _≤_:=by exact_mod_cast e
 rw [← sum_sdiff (s₁:=F) (s₂:=A) (filter_subset _ _)]
 exact (k62 a (c.trans (div_le_self (by positivity) d))).trans_eq (k135 _ _)
private abbrev u231 (p q R:ℕ):=Fin p→Fin (R^q)
private structure s3 (p q R:ℕ) (s:Root p q) where
 paths:FSet (u231 p q R)
 rootsUsed:FSet (Fin (R^q))
 label:u231 p q R→u16→Fin (R^q)
 E:u231 p q R→FSet (Sym2 (Fin (R^q)))
 slot:∀ f∈paths,∀ j:Fin p,label f (.inl j.val)=f j
 sub:∀ f∈paths,E f⊆((u25 p q (range p)).erase
  (u17 (s.1.val,some s.2.val))).image (Sym2.map (label f))
 card:∀ f∈paths,(E f).card=q-1
 supp:∀ f∈paths,∀ x y,s(x,y)∈E f →
  x∈univ.image f∪rootsUsed∧y∈univ.image f∪rootsUsed
private theorem s127 {p q R:ℕ} {s:Root p q} (A:s3 p q R s)
 (hp:0<p) (hpq:p≤q) (cop:p.Coprime q) (hR:1≤R)
 (F:FSet (u231 p q R)) (hF:F⊆A.paths)
 (old:FSet (Sym2 (Fin (R^q)))):
 ∑ f∈F,((R:ℝ)^p)⁻¹ ^ (A.E f \ old).card ≤
  (R:ℝ)^p*(1+(2*(old.card:ℝ)+1)^p):=by
 have c:=s131 hp hpq cop hR F A.label (fun f hf=>A.slot f (hF hf))
  A.E (fun f hf=>(A.sub f (hF hf)).trans (image_mono _ (erase_subset _ _)))
  (fun f hf=>A.card f (hF hf)) old
 have hc:F.card≤(R^q)^p:=by simpa using card_le_univ F
 have hr:1≤(R:ℝ):=by exact_mod_cast hR
 have a:0<(R:ℝ):=by linarith
 have b:=u14 a p q (hp.trans_le hpq)
 rw [mul_add,k141]
 apply c.trans (k62 _ _)
 · refine k68 ?_ b.le
   gcongr
   exact_mod_cast hc
 · exact mulRight (div_le_self (by positivity) hr) (by positivity)
private theorem s126 {p q R:ℕ} {s:Root p q}
 (A B:s3 p q R s) (hp:0<p) (hpq:p≤q) (cop:p.Coprime q) (hR:1≤R)
 (old:FSet (Sym2 (Fin (R^q)))) (U:FSet (Fin (R^q)))
 (hs:∀ x y,s(x,y)∈old→x∈U∧y∈U) (ha:A.rootsUsed⊆U)
 (f:u231 p q R) (hf:f∈A.paths) (F:FSet (u231 p q R))
 (hF:F⊆B.paths) (hout:∀ g∈F,g s.1=f s.1) (save:Bool)
 (hpay:save=true→∀ g∈F,¬ B.E g⊆old∪A.E f):
 ∑ g∈F,((R:ℝ)^p)⁻¹ ^ (B.E g \ (old∪A.E f)).card ≤
  (2*((U.card:ℝ)+p+1)^p)/(if save then (R:ℝ) else 1):=by
 classical
 let V:=univ.image f∪U
 have supp x y (h:s(x,y)∈old∪A.E f):x∈V∧y∈V:=by
  rcases k16.mp h with ho | he
  · exact ⟨k15 _ (hs x y ho).1,k15 _ (hs x y ho).2⟩
  · have sub:univ.image f∪A.rootsUsed⊆V:=union_subset_union_right ha
    exact ⟨sub (A.supp f hf x y he).1,sub (A.supp f hf x y he).2⟩
 have ho g (hg:g∈F):g s.1∈V:=
  (hout g hg) ▸ k14 _ (k6 f (k2 s.1))
 have hv:V.card≤p+U.card:=
  (k22 _ _).trans (Nat.add_le_add_right (k11.trans (by simp)) _)
 have hv':(V.card:ℝ)≤(U.card:ℝ)+p:=by exact_mod_cast (by omega:V.card≤U.card+p)
 have a:((V.card:ℝ)+1)^p+(V.card:ℝ)^p≤2*((U.card:ℝ)+p+1)^p:=by
  rw [two_mul]
  apply k62 <;> apply powLeft (by positivity) _ _ <;> linarith
 cases save
 · simp only [Bool.false_eq_true,↓reduceIte,div_one]
   exact (s203 hp hpq cop hR s F B.label (fun g hg=>B.slot g (hF hg))
    B.E (fun g hg=>B.sub g (hF hg)) (fun g hg=>B.card g (hF hg)) _ V supp ho).trans a
 · simp only [↓reduceIte]
   exact (s204 hp hpq cop hR s F B.label (fun g hg=>B.slot g (hF hg))
    B.E (fun g hg=>B.sub g (hF hg)) (fun g hg=>B.card g (hF hg)) _ V supp ho
    (fun g hg _=>hpay rfl g hg)).trans (div_le_div_of_nonneg_right a (by positivity))
private noncomputable def u235 {p q R:ℕ} {s:Root p q} (A B:s3 p q R s)
 (F H:FSet (u231 p q R)) (old:FSet (Sym2 (Fin (R^q)))):ℝ:=
 ∑ f∈F,∑ g∈H,if f s.1=g s.1 then
  ((R:ℝ)^p)⁻¹ ^ ((A.E f∪B.E g) \ old).card else 0
private theorem s123 {p q R:ℕ} {s:Root p q} (A B:s3 p q R s)
 (F H:FSet (u231 p q R)) (old:FSet (Sym2 (Fin (R^q)))):
 u235 A B F H old=u235 B A H F old:=by
 unfold u235
 rw [sum_comm]
 exact k132 rfl fun g _=>k132 rfl fun f _=>by
  by_cases h:f s.1=g s.1
  · simp [h,union_comm]
  · simp [h,Ne.symm h]
private theorem s125 {p q R:ℕ} {s:Root p q} (A B:s3 p q R s)
 (F H:FSet (u231 p q R)) (old:FSet (Sym2 (Fin (R^q))))
 (cut:FSet (u231 p q R)) (hc:cut⊆F):
 u235 A B F H old=u235 A B cut H old+u235 A B (F \ cut) H old:=by
 unfold u235
 rw [k135,sum_sdiff hc]
private theorem s124 {p q R:ℕ} {s:Root p q} (A B:s3 p q R s)
 (hp:0<p) (hpq:p≤q) (cop:p.Coprime q) (hR:1≤R)
 (old:FSet (Sym2 (Fin (R^q)))) (U:FSet (Fin (R^q)))
 (hs:∀ x y,s(x,y)∈old→x∈U∧y∈U) (ha:A.rootsUsed⊆U)
 (F H:FSet (u231 p q R)) (hF:F⊆A.paths) (hH:H⊆B.paths)
 (save:Bool) (htouch:save=false→∀ f∈F,∃ j,f j∈U)
 (hpay:save=true→∀ f∈F,∀ g∈H,¬ B.E g⊆old∪A.E f):
 u235 A B F H old≤((R:ℝ)^p/R) *
  (1+(2*(old.card:ℝ)+1)^p+((U.card:ℝ)+1)^p)*(2*((U.card:ℝ)+p+1)^p):=by
 classical
 let t:=((R:ℝ)^p)⁻¹
 let C:=2*((U.card:ℝ)+p+1)^p
 have hr:0<(R:ℝ):=by exact_mod_cast hR
 have ht:0≤t:=by dsimp [t]; positivity
 have c (f) (hf:f∈F):
  (∑ g∈H,if f s.1=g s.1 then t^((A.E f∪B.E g) \ old).card else 0) ≤
  t^(A.E f \ old).card*(C/(if save then (R:ℝ) else 1)):=by
  rw [← sum_filter]
  let L:=H.filter (fun g=>f s.1=g s.1)
  have b:=s126 A B hp hpq cop hR old U hs ha f (hF hf) L
   ((filter_subset _ _).trans hH) (fun g hg=>(k0.mp hg).2.symm) save
   (fun hb g hg=>hpay hb f hf g (k0.mp hg).1)
  have hc g:((A.E f∪B.E g) \ old).card =
   (A.E f \ old).card+(B.E g \ (old∪A.E f)).card:=by
   have sub:A.E f \ old⊆(A.E f∪B.E g) \ old:=by grind
   have d:((A.E f∪B.E g) \ old) \ (A.E f \ old)=B.E g \ (old∪A.E f):=by
    ext; simp; tauto
   rw [k135,← d,card_sdiff_add_card_eq_card sub]
  simp_rw [hc,k60]
  rw [← mul_sum]
  exact mulLeft b (k64 ht _)
 refine (k4 c).trans ?_
 rw [← sum_mul]
 cases save
 · simp only [Bool.false_eq_true,↓reduceIte,div_one]
   have a:=s132 hp hpq cop hR F A.label (fun f hf=>A.slot f (hF hf))
    A.E (fun f hf=>(A.sub f (hF hf)).trans (image_mono _ (erase_subset _ _)))
    (fun f hf=>A.card f (hF hf)) old U hs (htouch rfl)
   apply mulRight _ (by dsimp [C]; positivity)
   exact a.trans (mulLeft (le_add_of_nonneg_left (by positivity)) (by positivity))
 · simp only [↓reduceIte]
   have a:=s127 A hp hpq cop hR F hF old
   have h:=mulRight a (by dsimp [C]; positivity:0≤C/(R:ℝ))
   refine h.trans ?_
   dsimp only [C]
   rw [div_eq_mul_inv,div_eq_mul_inv]
   have hn:0≤((R:ℝ)^p*(R:ℝ)⁻¹)*(2*((U.card:ℝ)+p+1)^p)*((U.card:ℝ)+1)^p:=by positivity
   linarith only [show (R:ℝ)^p*(1+(2*(old.card:ℝ)+1)^p) *
    (2*((U.card:ℝ)+p+1)^p*(R:ℝ)⁻¹) +
    ((R:ℝ)^p*(R:ℝ)⁻¹)*(2*((U.card:ℝ)+p+1)^p)*((U.card:ℝ)+1)^p =
    (R:ℝ)^p*(R:ℝ)⁻¹*(1+(2*(old.card:ℝ)+1)^p+((U.card:ℝ)+1)^p) *
    (2*((U.card:ℝ)+p+1)^p) by ring,hn]
private theorem s122 {p q R:ℕ} {s:Root p q} (A B:s3 p q R s)
 (hp:0<p) (hpq:p≤q) (cop:p.Coprime q) (hR:1≤R)
 (old:FSet (Sym2 (Fin (R^q)))) (U:FSet (Fin (R^q)))
 (hs:∀ x y,s(x,y)∈old→x∈U∧y∈U)
 (ha:A.rootsUsed⊆U) (hb:B.rootsUsed⊆U)
 (z:Fin (R^q)) (hz:z∈U) (hzA:z∉A.rootsUsed)
 (hedge:∀ g∈B.paths,∃ j,s(g j,z)∈B.E g):
 u235 A B A.paths B.paths old≤3*(((R:ℝ)^p/R) *
  (1+(2*(old.card:ℝ)+1)^p+((U.card:ℝ)+1)^p)*(2*((U.card:ℝ)+p+1)^p)):=by
 classical
 let P (f:u231 p q R):=∃ j,f j∈U
 let L:=A.paths.filter P
 let T:=B.paths.filter P
 let F:=A.paths \ L
 let H:=B.paths \ T
 have c:=s124 A B hp hpq cop hR old U hs ha (A.paths.filter P) B.paths
  (filter_subset _ _) Subset.rfl false (fun _ f hf=>(k0.mp hf).2) (by simp)
 have b:=s124 B A hp hpq cop hR old U hs hb (B.paths.filter P) F
  (filter_subset _ _) sdiff_subset false (fun _ f hf=>(k0.mp hf).2) (by simp)
 have a:=s124 A B hp hpq cop hR old U hs ha F H
  sdiff_subset sdiff_subset true (by simp) (by
   intro _ f hf g hg hsub
   obtain ⟨j,hj⟩:=hedge g (k5.mp hg).1
   rcases k16.mp (hsub hj) with ho | he
   · exact (k5.mp hg).2 (k0.mpr ⟨(k5.mp hg).1,⟨j,(hs _ _ ho).1⟩⟩)
   · rcases k16.mp (A.supp f (k5.mp hf).1 _ _ he).2 with hi | hi
     · obtain ⟨i,_,eq⟩:=k1.mp hi
       exact (k5.mp hf).2 (k0.mpr ⟨(k5.mp hf).1,⟨i,eq.symm ▸ hz⟩⟩)
     · exact hzA hi)
 rw [s125 A B A.paths B.paths old L (filter_subset _ _)]
 rw [s123 A B F B.paths,s125 B A B.paths F old T (filter_subset _ _)]
 rw [s123 A B F H] at a
 linarith only [c,b,a]
private noncomputable def s102 {p q R:ℕ} (hp:0<p) (hpq:p≤q)
 (s:Root p q) (a:Root p q→Fin (R^q)):s3 p q R s:=by
 classical
 let n:=R^q
 let A:=univ.filter (fun w:Fin p→Fin n=>k53 (k50 a w))
 have h w (hw:w∈A):k53 (k50 a w):=(k0.mp hw).2
 let b:=u161 (a s) a
 let c (w:Fin p→Fin n):=(u25 p q (range p)).image (Sym2.map (b w))
 let E (w:Fin p→Fin n):=(c w).erase s(w s.1,a s)
 let U (w:Fin p→Fin n):=univ.image w∪univ.image a
 have g (w) (hw:w∈A):c w=u52 (s208 a w (h w hw)) (fun _=>0):=
  (s209 hp hpq (a s) a w (h w hw)).symm
 have k (w) (hw:w∈A):(E w).card=q-1:=by
  have u:s(w s.1,a s)∈c w:=by
   rw [g w hw]
   exact k124.mpr ⟨_,(s112 _ _).mpr (k80 ⟨s,rfl⟩),rfl⟩
  change ((c w).erase _).card=_
  rw [card_erase_of_mem u,g w hw,u53 hp hpq]
 have o (w) (_:w∈A):E w⊆((u25 p q (range p)).erase
  (u17 (s.1.val,some s.2.val))).image (Sym2.map (b w)):=by
  intro e he
  obtain ⟨hne,hmem⟩:=k17.mp (show e∈(c w).erase _ from he)
  obtain ⟨d,hd,rfl⟩:=k1.mp hmem
  refine k1.mpr ⟨d,k17.mpr ⟨?_,hd⟩,rfl⟩
  rintro rfl
  exact hne (by simp [b,u17,u161,s.1.isLt,s.2.isLt])
 have f (w:Fin p→Fin n) (i):w i∈U w:=
  k14 _ (k6 _ (k2 i))
 have ar (w:Fin p→Fin n) (i):a i∈U w:=
  k15 _ (k6 _ (k2 i))
 have r (w) (hw:w∈A) (x y) (he:s(x,y)∈E w):x∈U w∧y∈U w:=by
  obtain ⟨edge,hmem,heq⟩:=k124.mp ((g w hw) ▸ (k17.mp he).2)
  rcases (s112 _ _).mp hmem with ⟨t,rfl⟩ | ⟨i,j,hij,rfl⟩
  · change s(w t.1,a t)=s(x,y) at heq
    rcases Sym2.eq_iff.mp heq with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · exact ⟨f _ _,ar _ _⟩
    · exact ⟨ar _ _,f _ _⟩
  · change s(w j,w i)=s(x,y) at heq
    rcases Sym2.eq_iff.mp heq with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> exact ⟨f _ _,f _ _⟩
 exact ⟨A,univ.image a,b,E,fun w _ i=>by simp [b,u161,i.isLt],o,k,r⟩
private theorem s105 {p q R:ℕ} (hp:0<p) (hpq:p≤q)
 (s t:Root p q) (hne:t≠s) (a:Root p q→Fin (R^q)):
 ∀ g∈(s102 hp hpq s a).paths,∃ j,
  s(g j,a t)∈(s102 hp hpq s a).E g:=by
 intro g hg
 have hi:k53 (k50 a g):=(k0.mp hg).2
 let b:=u52 (s208 a g hi) (fun _=>0)
 have c:s(g t.1,a t)∈b:=k124.mpr
  ⟨_,(s112 _ _).mpr (k80 ⟨t,rfl⟩),rfl⟩
 refine ⟨t.1,k17.mpr ⟨?_,?_⟩⟩
 · intro he
   rcases Sym2.eq_iff.mp he with ⟨_,h⟩ | ⟨h,_⟩
   · exact hne (k51.inj (hi (show k50 a g (.inl t)=_ from h)))
   · cases hi (show k50 a g (.inr t.1)=k50 a g (.inl s) from h)
 · change s(g t.1,a t)∈(u25 p q (range p)).image (Sym2.map (u161 (a s) a g))
   rw [← s209 hp hpq (a s) a g hi]
   exact c
private theorem s103 {p q R:ℕ} (hp:0<p) (hpq:p≤q)
 (s:Root p q) (a:Root p q→Fin (R^q)) (g) (hg:g∈(s102 hp hpq s a).paths):
 ∀ e∈(s102 hp hpq s a).E g,¬ e.IsDiag:=by
 intro e he
 have hi:k53 (k50 a g):=(k0.mp hg).2
 have he':=(k17.mp he).2
 change e∈(u25 p q (range p)).image (Sym2.map (u161 (a s) a g)) at he'
 rw [← s209 hp hpq (a s) a g hi] at he'
 exact s145 _ _ he'
private theorem s104 {p q R:ℕ} (hp:0<p) (hpq:p≤q)
 (s:Root p q) (a:Root p q→Fin (R^q)) (ha:k53 a)
 (G:SGraph (Fin (R^q))) (w:Fin p→Fin (R^q)) (hclean:∀ i,w i≠a s)
 (hi:k53 w) (hs:∀ i (j:s4 s),w i≠a j.val)
 (hedges:∀ j:s4 s,G.Adj (w j.val.1) (a j.val))
 (hpath:∀ i:Fin (p-1),G.Adj (w ⟨i.val,by have:=i.isLt; omega⟩)
  (w ⟨i.val+1,by have:=i.isLt; omega⟩)):
 w∈(s102 hp hpq s a).paths∧((s102 hp hpq s a).E w:Set _)⊆G.edgeSet:=by
 have b (i) (t:Root p q):w i≠a t:=by
  by_cases ht:t=s
  · subst t
    exact hclean i
  · exact hs i ⟨t,ht⟩
 have c:k53 (k50 a w):=by
  rintro (i | i) (j | j) h
  · exact k56 k51 (ha h)
  · exact k115 (b j i h.symm)
  · exact k115 (b i j h)
  · exact k56 k52 (hi h)
 refine ⟨k0.mpr ⟨k2 _,c⟩,?_⟩
 intro e he
 obtain ⟨hne,he'⟩:=k17.mp (show e∈((u25 p q (range p)).image (Sym2.map (u161 (a s) a w))).erase s(w s.1,a s) from he)
 rw [← s209 hp hpq (a s) a w c] at he'
 obtain ⟨edge,hm,rfl⟩:=k124.mp he'
 rcases (s112 _ _).mp hm with ⟨t,rfl⟩ | ⟨i,j,hij,rfl⟩
 · exact hedges ⟨t,fun ht=>hne (ht ▸ rfl)⟩
 · have h:=hpath ⟨i.val,by have:=j.isLt; omega⟩
   have eq:(⟨i.val+1,by have:=j.isLt; omega⟩:Fin p)=j:=k84 hij.symm
   change G.Adj (w j) (w i)
   simpa only [eq] using h.symm
private theorem s66 {p q R:ℕ} (hp:0<p) (hpq:p≤q)
 (s:Root p q) (a:Root p q→Fin (R^q)) (ha:k53 a)
 (G:SGraph (Fin (R^q))) {z} (hz:z∈endpointSet G ({a s}ᶜ) s (fun j=>a j.val)):
 ∃ w∈(s102 hp hpq s a).paths,w s.1=z ∧
  ((s102 hp hpq s a).E w:Set _)⊆G.edgeSet:=by
 obtain ⟨w,ho,hclean,hi,hs,hedges,hpath⟩:=hz
 obtain ⟨hw,hE⟩:=s104 hp hpq s a ha G w hclean hi hs hedges hpath
 exact ⟨w,hw,ho,hE⟩
theorem s238 {p q R:ℕ} (hp:0<p) (hpq:p≤q)
 (cop:p.Coprime q) (hR:1≤R) (hα:0<(p:ℝ)/q)
 (s t:Root p q) (hne:t≠s) (a b:Root p q→Fin (R^q))
 (ha:k53 a) (hb:k53 b) (hz:b t∉k46 a)
 (r K:ℕ):
 let M:=4*r*q+2*fcard (Root p q)+p+1
 (K:ℝ)^r*(sparseRG (R^q) ((p:ℝ)/q) hα).real
  {G | K≤((endpointSet G ({a s}ᶜ) s (fun j=>a j.val)).toFinset ∩
   (endpointSet G ({b s}ᶜ) s (fun j=>b j.val)).toFinset).card} ≤
  (18*((R:ℝ)^p/R)*(M:ℝ)^(2*p))^r:=by
 classical
 intro M
 let A:=s102 hp hpq s a
 let B:=s102 hp hpq s b
 let I:=(A.paths ×ˢ B.paths).filter (fun v=>v.1 s.1=v.2 s.1)
 let E (v:I):=A.E v.val.1∪B.E v.val.2
 have w (v:I):=k13.mp (k0.mp v.property).1
 let u:=sparseP (R^q) ((p:ℝ)/q) hα
 have hu:(u:ℝ)=((R:ℝ)^p)⁻¹:=s212 R p q (hp.trans_le hpq) hα
 have nn (v:I) (e) (he:e∈E v):¬ e.IsDiag:=
  (k16.mp he).elim (s103 hp hpq s a _ (w v).1 e)
   (s103 hp hpq s b _ (w v).2 e)
 have n:=s202 u E nn r K (a:=18*((R:ℝ)^p/R)*(M:ℝ)^(2*p)) (by positivity) (by
  intro j hj h
  let c:=univ.biUnion (fun i=>E (h i))
  let W:=c.biUnion Sym2.toFinset
  let U:=W∪A.rootsUsed∪B.rootsUsed
  have H:c.card≤2*r*q:=calc
   _≤ ∑ i,(E (h i)).card:=k7
   _≤ ∑ _i:Fin j,(q+q):=k4 fun i _=>(k22 _ _).trans
    (by rw [A.card _ (w (h i)).1,B.card _ (w (h i)).2]; omega)
   _≤_:=by simp; nlinarith
  have hW:W.card≤2*c.card:=calc
   _≤ ∑ d∈c,d.toFinset.card:=k7
   _≤ ∑ _∈c,2:=k4 (fun d _=>by rw [Sym2.card_toFinset]; split <;> decide)
   _=_:=by simp [k28]
  have ac:A.rootsUsed.card≤fcard (Root p q):=k11.trans (by simp)
  have bc:B.rootsUsed.card≤fcard (Root p q):=k11.trans (by simp)
  have hc:=k22 (W∪A.rootsUsed) B.rootsUsed
  have hc':=k22 W A.rootsUsed
  have J:4*r*q=2*(2*r*q):=by ring
  have us:U.card+p+1≤M:=by dsimp only [U,M]; omega
  have os:2*c.card+1≤M:=by dsimp [M]; omega
  have hs x y (he:s(x,y)∈c):x∈U∧y∈U:=by
   have hw:∀ v∈s(x,y).toFinset,v∈U:=fun v hv =>
    k14 _ (k14 _ (k8.mpr ⟨_,he,hv⟩))
   constructor <;> apply hw <;> simp [Sym2.toFinset_mk_eq]
  have D:A.rootsUsed⊆U:=subset_union_right.trans subset_union_left
  have C:B.rootsUsed⊆U:=subset_union_right
  have n:=s122 A B hp hpq cop hR c U hs D C (b t)
   (C (k6 b (k2 t))) (fun ht=>hz (by obtain ⟨i,_,hi⟩:=k1.mp (show b t∈univ.image a from ht); exact ⟨i,hi⟩))
   (s105 hp hpq s t hne b)
  have F:(∑ v:I,(u:ℝ)^(E v \ c).card)=u235 A B A.paths B.paths c:=by
   rw [hu]
   unfold u235
   change ∑ v:I,((R:ℝ)^p)⁻¹ ^ ((A.E v.val.1∪B.E v.val.2) \ c).card=_
   rw [Finset.sum_coe_sort I (fun v=>((R:ℝ)^p)⁻¹ ^ ((A.E v.1∪B.E v.2) \ c).card)]
   dsimp only [I]
   rw [sum_filter,sum_product]
  change (∑ v:I,(u:ℝ)^(E v \ c).card)≤_
  rw [F]
  refine n.trans ?_
  have u':(U.card:ℝ)+p+1≤(M:ℝ):=by exact_mod_cast us
  have o':2*(c.card:ℝ)+1≤(M:ℝ):=by exact_mod_cast os
  have m1:1≤(M:ℝ)^p:=one_le_pow₀ (by linarith)
  have um:=powLeft (by positivity:0≤(U.card:ℝ)+1) (by linarith:(U.card:ℝ)+1≤(M:ℝ)) p
  have om:=powLeft (by positivity) o' p
  have v:=powLeft (by positivity) u' p
  calc
   _≤3*(((R:ℝ)^p/R)*(3*(M:ℝ)^p)*(2*(M:ℝ)^p)):=by gcongr; linarith
   _=_:=by rw [two_mul p,k60]; ring)
 refine k68 ?_ n
 apply mulLeft _ (by positivity)
 refine probMono (μ:=k78 (Fin (R^q)) u) ?_ (measFinite _ _)
 intro G hG
 let W:=univ.filter (fun i:I=>(E i:Set _)⊆G.edgeSet)
 have k:(endpointSet G ({a s}ᶜ) s (fun j=>a j.val)).toFinset ∩
  (endpointSet G ({b s}ᶜ) s (fun j=>b j.val)).toFinset⊆W.image (fun v=>v.val.1 s.1):=by
  intro z hz'
  obtain ⟨f,hf,hfz,hfe⟩:=s66 hp hpq s a ha G (k47.mp (k125.mp hz').1)
  obtain ⟨g,hg,hgz,hge⟩:=s66 hp hpq s b hb G (k47.mp (k125.mp hz').2)
  let v:I:=⟨(f,g),k0.mpr ⟨k13.mpr ⟨hf,hg⟩,hfz.trans hgz.symm⟩⟩
  exact k1.mpr ⟨v,k0.mpr ⟨k2 _,fun _ he=>(k16.mp he).elim (fun h=>hfe h) (fun h=>hge h)⟩,hfz⟩
 exact hG.trans ((k3 k).trans k11)
theorem s239 {p q:ℕ} (hp:0<p) (hpq:p≤q) (cop:p.Coprime q)
 (hα:0<(p:ℝ)/q) (s t:Root p q) (hne:t≠s):∃ m₀:ℕ,∀ m≥ m₀,
 let S:=2^(4*zd (m-1)^10)
 let R:=2^(8*zd (m-1)^10)
 let n:=R^q
 (sparseRG n ((p:ℝ)/q) hα).real
  {G | ∃ a b:Root p q→Fin n,k53 a∧k53 b ∧
   b t∉k46 a∧S*R^(p-1) ≤
    ((endpointSet G ({a s}ᶜ) s (fun j=>a j.val)).toFinset ∩
     (endpointSet G ({b s}ᶜ) s (fun j=>b j.val)).toFinset).card}≤(n:ℝ)⁻¹:=by
 classical
 let k:=fcard (Root p q)
 let r:=2*q*(2*k+1)+1
 let M:=4*r*q+2*k+p+1
 let C:=18*M^(2*p)
 refine ⟨max 2 (C^r),fun m hm=>?_⟩
 let D:=zd (m-1)
 let S:=2^(4*D^10)
 let R:=2^(8*D^10)
 let n:=R^q
 let K:=S*R^(p-1)
 have ds:=u78 m (by omega)
 have hD:D≤D^10:=lePow (by decide) D
 have hC:C^r≤S:=(show C^r≤4*D^10 by change m≤D at ds; omega).trans (ltTwoPow.le)
 have hS:0<(S:ℝ):=by dsimp [S]; positivity
 have hR:0<R:=by dsimp [R]; positivity
 have hR':0<(R:ℝ):=by exact_mod_cast hR
 have u:R=S^2:=by dsimp [R,S]; rw [← k59]; congr 1; ring
 let μ:=sparseRG n ((p:ℝ)/q) hα
 have:ProbMeas μ:=by dsimp [μ,sparseRG]; infer_instance
 let e (ab:(Root p q→Fin n) × (Root p q→Fin n)):={G:SGraph (Fin n) |
  k53 ab.1∧k53 ab.2∧ab.2 t∉k46 ab.1∧K ≤
   ((endpointSet G ({ab.1 s}ᶜ) s (fun j=>ab.1 j.val)).toFinset ∩
    (endpointSet G ({ab.2 s}ᶜ) s (fun j=>ab.2 j.val)).toFinset).card}
 have i (ab):μ.real (e ab)≤(C:ℝ)^r/(S:ℝ)^r:=by
  by_cases hyp:k53 ab.1∧k53 ab.2∧ab.2 t∉k46 ab.1
  · have d:=s238 hp hpq cop hR hα s t hne ab.1 ab.2 hyp.1 hyp.2.1 hyp.2.2 r K
    have hh:(R:ℝ)^p/R=(R:ℝ)^(p-1):=by
     conv_lhs=>lhs; rw [← subAdd (show 1≤p by omega),k61]
     field_simp
    have cc:(C:ℝ)=18*(M:ℝ)^(2*p):=by simp [C]
    have bk:(K:ℝ)=(S:ℝ)*(R:ℝ)^(p-1):=by simp [K]
    change (K:ℝ)^r*_≤(18*((R:ℝ)^p/R)*(M:ℝ)^(2*p))^r at d
    rw [hh,show 18*(R:ℝ)^(p-1)*(M:ℝ)^(2*p)=(R:ℝ)^(p-1)*C by rw [cc]; ring,bk,k137,k137] at d
    apply (k147 (k66 hS r)).mpr
    have g:=k66 (k66 hR' (p-1)) r
    apply (mul_le_mul_iff_right₀ g).mp
    simp only [e,hyp.1,hyp.2.1,hyp.2.2,not_false_eq_true,true_and]
    have f (x y z c:ℝ) (h:x*y*z≤y*c):y*(z*x)≤y*c:=by linarith only [h]
    exact f _ _ _ _ d
  · have h:e ab = ∅:=Set.eq_empty_iff_forall_notMem.mpr (fun G hG=>hyp ⟨hG.1,hG.2.1,hG.2.2.1⟩)
    rw [h,measureReal_empty]
    positivity
 change μ.real _≤(n:ℝ)⁻¹
 have o:{G | ∃ a b:Root p q→Fin n,k53 a∧k53 b ∧
  b t∉k46 a∧K ≤
   ((endpointSet G ({a s}ᶜ) s (fun j=>a j.val)).toFinset ∩
    (endpointSet G ({b s}ᶜ) s (fun j=>b j.val)).toFinset).card} =
  ⋃ ab∈univ,e ab:=by ext; simp [e]
 rw [o]
 calc
  _≤ ∑ ab,μ.real (e ab):=probUnionFin _ _
  _≤ ∑ _ab:(Root p q→Fin n) × (Root p q→Fin n),(C:ℝ)^r/(S:ℝ)^r:=
   k4 fun ab _=>i ab
  _=(n:ℝ)^(2*k)*((C:ℝ)^r/(S:ℝ)^r):=by simp [two_mul,k60,k]
  _≤(n:ℝ)^(2*k)*((S:ℝ)/(S:ℝ)^r):=by gcongr; exact_mod_cast hC
  _=_:=by
   have hn:(n:ℝ)=(S:ℝ)^(2*q):=by simp [n,u,k59]
   rw [hn,show r=2*q*(2*k)+2*q+1 by dsimp [r]; ring,k61,k60,← k59]
   field_simp
end
section
open Finset
noncomputable def s156 {V ι:Type*} [k58 V] [k58 ι]
 (B:FSet ι) (W:ι→FSet V) (j:ι):=W j \ (B.erase j).biUnion W
theorem s159 {V ι:Type*} [k58 V] [k58 ι]
 (B:FSet ι) (W:ι→FSet V) (j:ι) (K:ℕ)
 (hover:∀ i∈B,i≠j→(W j∩W i).card≤K):
 (W j).card≤(s156 B W j).card+(B.erase j).card*K:=by
 classical
 have a:W j∩(B.erase j).biUnion W =
  (B.erase j).biUnion (fun i=>W j∩W i):=by ext; simp; grind
 have hc:=card_sdiff_add_card_inter (W j) ((B.erase j).biUnion W)
 rw [a] at hc
 have b:((B.erase j).biUnion (fun i=>W j∩W i)).card≤(B.erase j).card*K:=calc
  _≤ ∑ i∈B.erase j,(W j∩W i).card:=k7
  _≤ ∑ _∈B.erase j,K:=k4 fun i hi=>hover i (k17.mp hi).2 (k17.mp hi).1
  _=_:=by simp
 unfold s156
 omega
theorem s157 {V ι:Type*} [k58 V] [k58 ι]
 (B:FSet ι) (W:ι→FSet V) {i j:ι} (hi:i∈B) (hij:i≠j):
 k57 (s156 B W j) (W i):=by
 exact k25.mpr fun v hv hi'=>(k5.mp hv).2
  (k8.mpr ⟨i,k17.mpr ⟨hij,hi⟩,hi'⟩)
theorem s158 {V ι:Type*} [k58 V] [k58 ι]
 (B S:FSet ι) (hS:S⊆B) (W:ι→FSet V):
 k87 (S:Set ι) (s156 B W) ∧
 ∀ j∈S,k57 (s156 B W j) ((B \ S).biUnion W):=by
 classical
 constructor
 · intro i hi j hj hn
   exact (s157 B W (hS hj) hn.symm).mono_right (sdiff_subset)
 · intro j hj
   exact (disjoint_biUnion_right _ _ _).mpr fun i hi =>
    s157 B W (k5.mp hi).1 (fun h=>(k5.mp hi).2 (h ▸ hj))
end
section
open Finset MeasureTheory
def s228 {p q:ℕ} {V:Type*} (G:SGraph V) (s:Root p q)
 (a:Root p q→V) (banned:FSet V):Set V:=
 {z | ∃ w:Fin p→V,w s.1=z∧(∀ i,w i≠a s)∧k53 w ∧
  (∀ i,∀ j:s4 s,w i≠a j.val) ∧
  (∀ j:s4 s,G.Adj (w j.val.1) (a j.val)) ∧
  (∀ i:Fin (p-1),G.Adj (w ⟨i.val,by omega⟩) (w ⟨i.val+1,by omega⟩)) ∧
  ∃ i,w i∈banned}
theorem s230 {p q R:ℕ} (hp:0<p) (hpq:p≤q)
 (cop:p.Coprime q) (hR:1≤R) (hα:0<(p:ℝ)/q) (s:Root p q)
 (a:Root p q→Fin (R^q)) (ha:k53 a) (banned:FSet (Fin (R^q))) (r K:ℕ):
 (K:ℝ)^r*(sparseRG (R^q) ((p:ℝ)/q) hα).real
  {G | K≤(s228 G s a banned).toFinset.card} ≤
  (((R:ℝ)^p/R)*(2*(r:ℝ)*q+banned.card+1)^p)^r:=by
 classical
 let A:=s102 hp hpq s a
 let F:=A.paths.filter (fun f=>∃ j,f j∈banned)
 let E (f:F):=A.E f.val
 let u:=sparseP (R^q) ((p:ℝ)/q) hα
 have hu:(u:ℝ)=((R:ℝ)^p)⁻¹:=s212 R p q (hp.trans_le hpq) hα
 have nn (f:F):=s103 hp hpq s a _ (k0.mp f.property).1
 have c:=s202 u E nn r K (a:=((R:ℝ)^p/R)*(2*(r:ℝ)*q+banned.card+1)^p)
  (by positivity) (by
   intro j hj h
   let b:=univ.biUnion (fun i=>E (h i))
   let U:=banned∪(b.biUnion Sym2.toFinset)
   have hs x y (he:s(x,y)∈b):x∈U∧y∈U:=by
    constructor <;> apply k15 <;> exact k8.mpr ⟨_,he,by simp [Sym2.toFinset_mk_eq]⟩
   have e:b.card≤ r*q:=calc
    _≤ ∑ i,(E (h i)).card:=k7
    _≤ ∑ _i:Fin j,q:=k4 fun i _=>(A.card _ (k0.mp (h i).property).1).le.trans (Nat.sub_le _ _)
    _≤_:=by simp; gcongr
   have g:(b.biUnion Sym2.toFinset).card≤2*b.card:=calc
    _≤ ∑ d∈b,d.toFinset.card:=k7
    _≤ ∑ _∈b,2:=k4 (fun d _=>by rw [Sym2.card_toFinset]; split <;> decide)
    _=_:=by simp [k28]
   have us:U.card≤2*(r*q)+banned.card:=(k22 _ _).trans (by omega)
   change (∑ f:F,(u:ℝ)^(A.E f.val \ b).card)≤_
   rw [hu,sum_coe_sort F (fun f=>((R:ℝ)^p)⁻¹ ^ (A.E f \ b).card)]
   refine (s132 hp hpq cop hR F A.label (fun f hf=>A.slot f (k0.mp hf).1)
    A.E (fun f hf=>(A.sub f (k0.mp hf).1).trans (image_mono _ (erase_subset _ _)))
    (fun f hf=>A.card f (k0.mp hf).1) b U hs ?_).trans ?_
   · intro f hf
     obtain ⟨i,hi⟩:=(k0.mp hf).2
     exact ⟨i,k14 _ hi⟩
   · have k:2*r*q=2*(r*q):=by ring
     gcongr
     exact_mod_cast (by omega:U.card≤2*r*q+banned.card))
 refine k68 ?_ c
 apply mulLeft _ (by positivity)
 refine probMono (μ:=k78 (Fin (R^q)) u) ?_ (measFinite _ _)
 intro G hG
 let W:=univ.filter (fun f:F=>(E f:Set _)⊆G.edgeSet)
 have sub:(s228 G s a banned).toFinset⊆W.image (fun f=>f.val s.1):=by
  intro z hz
  obtain ⟨w,ho,hw,hi,hsep,hed,hpath,touch⟩:=k47.mp hz
  obtain ⟨legal,edges⟩:=s104 hp hpq s a ha G w hw hi hsep hed hpath
  let f:F:=⟨w,k0.mpr ⟨legal,touch⟩⟩
  exact k1.mpr ⟨f,k0.mpr ⟨k2 _,edges⟩,ho⟩
 exact hG.trans ((k3 sub).trans k11)
theorem s120 {n:ℕ} {ι:Type*} [k58 ι]
 (t:UnitI) (P:FSet (Fin n)) (J:FSet ι)
 (N:SGraph (Fin n)→FSet (Fin n))
 (W:SGraph (Fin n)→ι→FSet (Fin n)) (ε:ℝ) (hε:0≤ε)
 (hdep:∀ G H,(∀ x∉P,∀ y∉P,G.Adj x y↔H.Adj x y) →
  N G=N H∧∀ j∈J,W G j=W H j):
 (k78 (Fin n) t).real
  {G | k57 P (N G)∧(∀ j∈J,k57 P (W G j)∧k57 (W G j) (N G)) ∧
   k87 (J:Set ι) (W G) ∧
   (1 - ((1-(t:ℝ))^(N G).card) * ∏ j∈J,(1-(1-(t:ℝ))^(W G j).card))^P.card≤ε ∧
   ∀ v∈P,¬ ((∀ w∈N G,¬ G.Adj v w)∧∀ j∈J,∃ w∈W G j,G.Adj v w)}≤ε:=by
 classical
 let a:=(univ:FSet (Sym2 (Fin n))).filter
  (fun e=>¬ e.IsDiag∧∀ x∈e.toFinset,x∉P)
 let μ:=k78 (Fin n) t
 set event:={G:SGraph (Fin n) | _} with hEvent
 apply s79 t a
 intro on hon atom
 by_cases nh:(atom∩event).Nonempty
 · obtain ⟨G,hG,hgood⟩:=nh
   obtain ⟨hn,hj,hww,hprob,hmiss⟩:=hgood
   let b:=a \ on
   have hd:k57 b on:=sdiff_disjoint
   have h0 e (he:e∈b):=(k0.mp (k5.mp he).1).2.1
   have h1 e (he:e∈on):=(k0.mp (hon he)).2.1
   have c:=s148 t P (N G) J (W G) on b hd h0 h1 hn
    (fun j h=>(hj j h).1) (fun j h=>(hj j h).2) hww (by
     intro v hv w _
     have ne:s(v,w)∉a:=fun he =>
      (k0.mp he).2.2 v (by simp [Sym2.toFinset_mk_eq]) hv
     exact ⟨fun he=>ne (k5.mp he).1,fun he=>ne (hon he)⟩)
   refine (probMono (μ:=μ) ?_ (measFinite _ _)).trans (c.le.trans ?_)
   · rintro H ⟨hH,hbad⟩
     have dep:=hdep G H (by
      intro x hx y hy
      by_cases eq:x=y
      · subst y; simp
      have he:s(x,y)∈a:=k0.mpr ⟨k2 _,by
       simp [Sym2.toFinset_mk_eq,eq,hx,hy]⟩
      by_cases h:s(x,y)∈on
      · exact iff_of_true (hG.1 h) (hH.1 h)
      · exact iff_of_false (hG.2 _ (k5.mpr ⟨he,h⟩)) (hH.2 _ (k5.mpr ⟨he,h⟩)))
     refine ⟨hH,fun v hv h=>hbad.2.2.2.2 v hv ⟨dep.1 ▸ h.1,?_⟩⟩
     intro j hj
     exact dep.2 j hj ▸ h.2 j hj
   · change _≤μ.real atom*ε
     have d:μ.real atom=_:=s153 t b on hd h0 h1
     rw [d]
     exact mulLeft hprob (k67 (k64 t.property.1 _) (k64 (k134.mpr t.property.2) _))
 · rw [Set.not_nonempty_iff_eq_empty.mp nh,measureReal_empty]
   exact k67 probNonneg hε
end
section
open Finset
theorem s55 {p q:ℕ} {V:Type} (G H:SGraph V) (U P:Set V)
 (s:Root p q) (a:s4 s→V) (ha:∀ i,a i∉P)
 (h:∀ x∉P,∀ y∉P,G.Adj x y↔H.Adj x y):
 endpointSet G (U \ P) s a=endpointSet H (U \ P) s a:=by
 ext z
 unfold endpointSet
 simp only [Set.mem_ofPred_eq]
 apply exists_congr
 intro w
 apply and_congr_right
 intro _
 apply and_congr_right
 intro hw
 exact and_congr_right fun _=>and_congr_right fun _ =>
  and_congr (forall_congr' fun j=>h _ (hw _).2 _ (ha j))
   (forall_congr' fun _=>h _ (hw _).2 _ (hw _).2)
theorem s161 {V ι:Type*} [k58 V] [k58 ι]
 (B S:FSet ι) (W:ι→FSet V) (adj:V→V→Prop) (rel:V→ι→Prop) (v:V)
 (star:∀ j∈B,rel v j↔∃ w∈W j,adj v w)
 (hneg:∀ w∈(B \ S).biUnion W,¬ adj v w)
 (hpos:∀ j∈S,∃ w∈s156 B W j,adj v w):
 ∀ j∈B,rel v j↔j∈S:=by
 intro j hj
 rw [star j hj]
 constructor
 · rintro ⟨w,hw,hit⟩
   by_contra hs
   exact hneg w (k8.mpr ⟨j,k5.mpr ⟨hj,hs⟩,hw⟩) hit
 · intro hs
   obtain ⟨w,hw,hit⟩:=hpos j hs
   exact ⟨w,(k5.mp hw).1,hit⟩
private theorem s15 {t:ℝ} (ht:0≤t) (ht1:t≤1) (L:ℕ):
 (1-t)^L≤(1+L*t)⁻¹:=by
 have h':(1-t)*(1+t)≤1:=by nlinarith [sq_nonneg t]
 have hx:1-t≤1/(1+t):=(k147 (by positivity)).mpr h'
 calc
  _≤(1/(1+t))^L:=powLeft (by linarith) hx _
  _=((1+t)^L)⁻¹:=by simp
  _≤_:=inv_anti₀ (by positivity) (one_add_mul_le_pow (by linarith) L)
theorem s214 {ι:Type*} (J:FSet ι) (size:ι→ℕ) (N H C D:ℕ)
 (hH:0<H) (hC:0<C) (hN:N≤8*D*H) (hJ:J.card≤D)
 (hsize:∀ j∈J,2*H≤ size j*C):
 let t:=((2*H:ℕ):ℝ)⁻¹
 ((256*((C:ℝ)+1))^D)⁻¹ ≤
  (1-t)^N * ∏ j∈J,(1-(1-t)^(size j)):=by
 classical
 intro t
 have hh:0<(H:ℝ):=by exact_mod_cast hH
 have hc:0<(C:ℝ):=by exact_mod_cast hC
 have g:1≤(2*H:ℕ):=by omega
 have ht:0≤t:=by dsimp [t]; positivity
 have i:t≤1:=inv_le_one_of_one_le₀ (by exact_mod_cast g)
 have e:(1/2:ℝ)≤(1-t)^H:=by
  have d:=one_add_mul_le_pow (show -2≤ -t by linarith) H
  have k:(H:ℝ)*t=1/2:=by dsimp [t]; push_cast; field_simp
  rw [← sub_eq_add_neg,mul_neg,k] at d
  linarith
 have c:(1/2:ℝ)^(8*D)≤(1-t)^N:=calc
  _≤((1-t)^H)^(8*D):=powLeft (by norm_num) e _
  _=(1-t)^(8*D*H):=by rw [← k59,k28]
  _≤_:=powAnti (by linarith) (by linarith) hN
 have a j (hj:j∈J):((C:ℝ)+1)⁻¹≤1-(1-t)^(size j):=by
  have h:=s15 ht i (size j)
  have ht':t=1/(2*(H:ℝ)):=by simp [t,k138]
  have hx:(1:ℝ)≤(size j:ℝ)*t*C:=by
   rw [ht',mul_one_div,div_mul_eq_mul_div,k147 (by positivity),k150]
   exact_mod_cast hsize j hj
  have hx':(1+(size j:ℝ)*t)⁻¹≤(C:ℝ)/(C+1):=by
   rw [← k138,div_le_div_iff₀ (by positivity) (by positivity)]
   linarith
  have n:(C:ℝ)/(C+1)+((C:ℝ)+1)⁻¹=1:=by field_simp
  linarith
 have b:=prod_le_prod (f:=fun _:ι=>((C:ℝ)+1)⁻¹) (fun _ _=>by positivity) a
 simp only [prod_const] at b
 have hj:=powAnti (by positivity:0≤((C:ℝ)+1)⁻¹)
  (inv_le_one_of_one_le₀ (by linarith)) hJ
 refine k68 ?_ (mul_le_mul c (hj.trans b) (by positivity) (by positivity))
 rw [k137,mul_inv,k145,k59]
 norm_num [k138,k145]
 simp only [k138,k145,le_refl]
end
section
open Finset MeasureTheory
theorem s197 {n p q:ℕ} {ι:Type} [k58 ι]
 (t:UnitI) (r:Root p q) (a:ι→s4 r→Fin n) (U:Set (Fin n))
 (P:FSet (Fin n)) (B S:FSet ι) (hS:S⊆B)
 (hroot:∀ j∈B,∀ i,a j i∉P) (H C D:ℕ) (hH:0<H) (hC:0<C)
 (ht:(t:ℝ)=((2*H:ℕ):ℝ)⁻¹) (hD:S.card≤D):
 let W (G:SGraph (Fin n)) j:=(endpointSet G (U \ (P:Set _)) r (a j)).toFinset
 let neg G:=(B \ S).biUnion (W G)
 let cls G:=s156 B (W G)
 (k78 (Fin n) t).real {G |
  (neg G).card≤8*D*H∧(∀ j∈S,2*H≤(cls G j).card*C) ∧
  ¬ ∃ v∈P,∀ j∈B,(∃ w∈W G j,G.Adj v w)↔j∈S} ≤
  (1-((256*((C:ℝ)+1))^D)⁻¹)^P.card:=by
 classical
 intro W neg cls
 let ε:=(1-((256*((C:ℝ)+1))^D)⁻¹)^P.card
 have c:((256*((C:ℝ)+1))^D)⁻¹≤1:=
  inv_le_one_of_one_le₀ (one_le_pow₀ (by linarith [show 0≤(C:ℝ) by positivity]))
 have f:=s120 t P S neg cls ε (k64 (k134.mpr c) _)
  (by
   intro G G' h
   have hw j (hj:j∈B):W G j=W G' j:=by
    ext v
    simp only [W,k47]
    rw [s55 G G' U (P:Set _) r (a j) (hroot j hj) h]
   constructor
   · exact biUnion_congr rfl (fun j hj=>hw j (k5.mp hj).1)
   · intro j hj
     change W G j \ (B.erase j).biUnion (W G)=W G' j \ (B.erase j).biUnion (W G')
     rw [hw j (hS hj),biUnion_congr rfl (fun i (hi:i∈B.erase j)=>hw i (k17.mp hi).2)])
 refine (probMono (μ:=k78 (Fin n) t) ?_ (measFinite _ _)).trans f
 rintro G ⟨hN,hW,hno⟩
 have b j:k57 P (W G j):=k25.mpr fun v hv hw=>by
  obtain ⟨w,ho,hi,_⟩:=k47.mp hw
  exact (hi r.1).2 (ho.symm ▸ hv)
 obtain ⟨pair,non⟩:=s158 B S hS (W G)
 refine ⟨(disjoint_biUnion_right _ _ _).mpr (fun j _=>b j),
  fun j hj=>⟨(b j).mono_right sdiff_subset,non j hj⟩,pair,?_,?_⟩
 · have lo:=s214 S (fun j=>(cls G j).card) (neg G).card H C D hH hC hN hD hW
   dsimp only at lo
   rw [← ht] at lo
   have g:(t:ℝ)≤1:=t.property.2
   have d j:0≤1-(1-(t:ℝ))^(cls G j).card:=
    k134.mpr (k144 (by linarith) (by linarith [t.property.1]))
   have e:(∏ j∈S,(1-(1-(t:ℝ))^(cls G j).card))≤1:=
    prod_le_one (fun j _=>d j) (fun j _=>by have:=k64 (k134.mpr g) (cls G j).card; linarith)
   apply powLeft _ (sub_le_sub_left lo 1)
   apply k134.mpr
   exact mul_le_one₀ (k144 (by linarith) (by linarith [t.property.1]))
    (prod_nonneg fun j _=>d j) e
 · rintro v hv ⟨hn,hp⟩
   exact hno ⟨v,hv,s161 B S (W G) G.Adj (fun x j=>∃ w∈W G j,G.Adj x w)
    v (fun _ _=>Iff.rfl) hn hp⟩
end
section
namespace Tower
open Finset
def s205 {k n:ℕ} (g:Gadgets k) (m:ℕ) (G:SGraph (Fin n)):Prop:=
 ∀ a,k53 a→∀ B:FSet (Fin n),(∀ z∈B,¬ named a z) →
  B.card≤zd (m-1)→s195 (Rrel g G a) B
theorem s142 {p q n:ℕ} (s t:Root p q) (G:SGraph (Fin n))
 (a:Fin (fcard (Parameters s t))→Fin n) (x z:Fin n)
 (hz:z∈levelSet (pathGadgets s t) G a x):¬ named a z:=by
 obtain ⟨_,_,hd⟩:=(s172 G _ _ _ _ _ _).mp (k0.mp hz).2
 rintro ⟨i,hi⟩
 exact hd i hi
theorem s141 {p q n:ℕ} (s t:Root p q) (G:SGraph (Fin n))
 (a:Fin (fcard (Parameters s t))→Fin n) (z:Fin n)
 (hz:z∈u140 (pathGadgets s t) G a):¬ named a z:=by
 obtain ⟨_,_,hd⟩:=(s172 G _ _ _ _ _ _).mp (k0.mp hz).2
 rintro ⟨i,hi⟩
 exact hd i hi
theorem s244 {p q n m:ℕ} (s t:Root p q) (G:SGraph (Fin n))
 (h:s205 (pathGadgets s t) m G):
 (∀ a,k53 a→∀ x,(levelSet (pathGadgets s t) G a x).card≤zd (m-1) →
  s195 (Rrel (pathGadgets s t) G a) (levelSet (pathGadgets s t) G a x)) ∧
 (∀ a,k53 a→(u140 (pathGadgets s t) G a).card≤zd (m-1) →
  s195 (Rrel (pathGadgets s t) G a) (u140 (pathGadgets s t) G a)):=
 ⟨fun a ha x=>h a ha _ (s142 s t G a x),
  fun a ha=>h a ha _ (s141 s t G a)⟩
end Tower
end
section
namespace Tower
open Finset FirstOrder Language
noncomputable def s193 {p q n:ℕ} (s t:Root p q)
 (a:Fin (fcard (Parameters s t))→Fin n) (x z:Fin n) (j:Root p q):Fin n:=
 if hs:j=s then x else if ht:j=t then z else
  a (k55 (Parameters s t) (.inr (.inr (.inl ⟨j,hs,ht⟩))))
theorem s194 {p q n:ℕ} (s t:Root p q)
 (a:Fin (fcard (Parameters s t))→Fin n) (ha:k53 a)
 {x z:Fin n} (hxz:x≠z) (hx:¬ named a x) (hz:¬ named a z):
 k53 (s193 s t a x z):=by
 intro i j h
 have sx k:x≠a k:=fun e=>hx ⟨k,e⟩
 have sz k:z≠a k:=fun e=>hz ⟨k,e⟩
 dsimp only [s193] at h
 split_ifs at h <;> first
  | subst_vars; rfl
  | contradiction
  | exact k115 (hxz h)
  | exact k115 (hxz h.symm)
  | exact k115 (sx _ h)
  | exact k115 (sx _ h.symm)
  | exact k115 (sz _ h)
  | exact k115 (sz _ h.symm)
  | exact k56 k117 (k51.inj (k52.inj (k52.inj
    ((k55 (Parameters s t)).injective (ha h)))))
theorem s144 {p q n:ℕ} (s t:Root p q) (G:SGraph (Fin n))
 (a:Fin (fcard (Parameters s t))→Fin n) (x z:Fin n):
 Rrel (pathGadgets s t) G a x z ↔
  @Formula.Realize _ _ G.structure _ (s133 p q _)
   (k50 (s193 s t a x z) a):=by
 let _:=G.structure
 change @Formula.Realize _ _ G.structure _ (Formula.relabel _ _) _↔_
 rw [Formula.realize_relabel]
 apply Iff.of_eq
 apply k56 (fun v=>@Formula.Realize _ _ G.structure _ (s133 p q _) v)
 funext j
 rcases j with j|j
 · change k50 a ![x,z] (if h:j=s then _ else if h':j=t then _ else _)=_
   by_cases hs:j=s <;> by_cases ht:j=t <;> simp [s193,hs,ht]
   split <;> rfl
 · rfl
end Tower
end
section
open Finset MeasureTheory
theorem s242 {p q:ℕ} (hp:0<p) (hpq:p≤q)
 (cop:p.Coprime q) (hα:0<(p:ℝ)/q) (s:Root p q) (k:ℕ):
 ∃ d M:ℕ,∀ m≥M,
 let R:=2^(8*zd (m-1)^10)
 let n:=R^q
 (sparseRG n ((p:ℝ)/q) hα).real
  {G | ∃ (b:Fin k→Fin n) (a:Root p q→Fin n),k53 a ∧
   (endpointSet G (k46 b)ᶜ s (fun j=>a j.val)).toFinset.card<(R/2^d)^p}≤(n:ℝ)⁻¹:=by
 classical
 obtain ⟨d,M,lower⟩:=s63 hp hpq cop hα s (k+1)
 refine ⟨d,max M (2*k+2),fun m hm=>?_⟩
 let R:=2^(8*zd (m-1)^10)
 let n:=R^q
 have hn:m≤n:=Tower.le_scale (hp.trans_le hpq) (by omega)
 let μ:=sparseRG n ((p:ℝ)/q) hα
 let c (b:Fin k→Fin n):={G:SGraph (Fin n) |
  ∃ a:Root p q→Fin n,k53 a ∧
   (endpointSet G (k46 b)ᶜ s (fun j=>a j.val)).toFinset.card<(R/2^d)^p}
 have g (b):μ.real (c b)≤((n:ℝ)^(k+1))⁻¹:=by
  let V:=(univ.image b)ᶜ
  have f:n≤2*V.card:=by
   have hi:(univ.image b).card≤k:=k11.trans (by simp)
   simp only [V,card_compl,k92]
   omega
  have e:(V:Set (Fin n))=(k46 b)ᶜ:=by ext; simp [V]
  simpa only [c,← e,μ] using lower m (by omega) (fun _=>V) (fun _=>f)
 have e:{G | ∃ (b:Fin k→Fin n) (a:Root p q→Fin n),k53 a ∧
  (endpointSet G (k46 b)ᶜ s (fun j=>a j.val)).toFinset.card<(R/2^d)^p} =
  ⋃ b∈univ,c b:=by ext; simp [c]
 change μ.real _≤(n:ℝ)⁻¹
 rw [e]
 calc
  _≤ ∑ b,μ.real (c b):=probUnionFin _ _
  _≤ ∑ _b:Fin k→Fin n,((n:ℝ)^(k+1))⁻¹:=k4 fun b _=>g b
  _=_:=by
   have hn':(n:ℝ)≠0:=by exact_mod_cast (by omega:n≠0)
   simp [k61]
   field_simp
theorem s155 {n p q:ℕ} {ι κ:Type} [Fintype ι] [k58 ι]
 (t:UnitI) (r:Root p q) (a:ι→s4 r→Fin n) (U:Set (Fin n))
 (reserved:FSet (Fin n)) (hroot:∀ i j,a i j∈reserved)
 (I:FSet κ) (P:κ→FSet (Fin n)) (hd:(I:Set κ).PairwiseDisjoint P)
 (S:FSet ι) (D H C M:ℕ) (hH:0<H) (hC:0<C) (hD:S.card≤D)
 (ht:(t:ℝ)=((2*H:ℕ):ℝ)⁻¹) (hM:∀ i∈I,(P i).card=M)
 (rel:SGraph (Fin n)→Fin n→ι→Prop)
 (star:∀ G i,i∈I→k57 (P i) reserved →
  (∀ j,endpointSet G (U \ (P i:Set _)) r (a j)=endpointSet G U r (a j)) →
  ∀ v∈P i,∀ j,rel G v j↔∃ w∈endpointSet G U r (a j),G.Adj v w):
 let W (G:SGraph (Fin n)) j:=(endpointSet G U r (a j)).toFinset
 (k78 (Fin n) t).real {G |
  reserved.card + ∑ j,p*(W G j).card<I.card ∧
  ((univ \ S).biUnion (W G)).card≤8*D*H ∧
  (∀ j∈S,2*H≤(s156 univ (W G) j).card*C) ∧
  ¬ ∃ v,∀ j,rel G v j↔j∈S} ≤
  I.card*(1-((256*((C:ℝ)+1))^D)⁻¹)^M:=by
 classical
 intro W
 let μ:=k78 (Fin n) t
 let V (i:κ) (G:SGraph (Fin n)) j:=(endpointSet G (U \ (P i:Set _)) r (a j)).toFinset
 let c (i:κ):={G:SGraph (Fin n) | k57 (P i) reserved ∧
  ((univ \ S).biUnion (V i G)).card≤8*D*H ∧
  (∀ j∈S,2*H≤(s156 univ (V i G) j).card*C) ∧
  ¬ ∃ v∈P i,∀ j∈(univ:FSet ι),(∃ w∈V i G j,G.Adj v w)↔j∈S}
 let ε:=(1-((256*((C:ℝ)+1))^D)⁻¹)^M
 have e i (hi:i∈I):μ.real (c i)≤ε:=by
  by_cases dis:k57 (P i) reserved
  · have d:=s197 t r a U (P i) univ S (subset_univ _)
      (fun j _ k hk=>k25.mp dis hk (hroot j k)) H C D hH hC ht hD
    simpa only [c,dis,true_and,hM i hi,V,μ,ε] using d
  · have b:c i = ∅:=Set.eq_empty_iff_forall_notMem.mpr fun _ hg=>dis hg.1
    rw [b,measureReal_empty]
    apply k64
    exact k134.mpr (inv_le_one_of_one_le₀ (one_le_pow₀ (by linarith [show 0≤(C:ℝ) by positivity])))
 refine k68 (probMono (μ:=μ) (s₂:=⋃ i∈I,c i) ?_ (measFinite _ _)) ?_
 · rintro G ⟨hsize,hN,hcls,hno⟩
   obtain ⟨i,hi,dis,hkeep⟩:=s77 G (fun _:ι=>r) a
    (fun _=>U) reserved I P hd hsize
   have b:V i G=W G:=by
    funext j; ext v; simp only [V,W,k47]; rw [hkeep j]
   refine k48.mpr ⟨i,hi,dis,b ▸ hN,b ▸ hcls,?_⟩
   rintro ⟨v,hv,hits⟩
   apply hno
   refine ⟨v,fun j=>(star G i hi dis hkeep v hv j).trans ?_⟩
   have h:=hits j (k2 j)
   simpa only [b,W,k47] using h
 · calc
     _≤ ∑ i∈I,μ.real (c i):=probUnionFin _ _
     _≤ ∑ _∈I,ε:=k4 e
     _=_:=by simp [ε]
end
section
namespace Tower
open Finset FirstOrder Language
noncomputable def s192 {p q n:ℕ} (s t:Root p q)
 (a:Fin (fcard (Parameters s t))→Fin n):=
 a (k55 (Parameters s t) (.inr (.inr (.inr false))))
theorem s50 {p q n:ℕ} (s t:Root p q)
 (a:Fin (fcard (Parameters s t))→Fin n) (ha:k53 a)
 (z:Fin n) (hz:¬ named a z):
 k53 (s193 s t a (s192 s t a) z):=by
 have sz k:z≠a k:=fun e=>hz ⟨k,e⟩
 let c:=k55 (Parameters s t)
 let f (i:{j:Root p q // j≠s∧j≠t}):=a (c (.inr (.inr (.inl i))))
 have d (i):s192 s t a≠f i:=by
  intro eq
  have b:=k52.inj (k52.inj (c.injective (ha eq)))
  contradiction
 intro i j h
 dsimp only [s193] at h
 split_ifs at h <;> first
  | subst_vars; rfl
  | contradiction
  | exact k115 (sz _ h)
  | exact k115 (sz _ h.symm)
  | exact k115 (d _ h)
  | exact k115 (d _ h.symm)
  | exact k56 k117 (k51.inj (k52.inj (k52.inj (c.injective (ha h)))))
theorem s49 {p q n:ℕ} (s t:Root p q) (hst:t≠s)
 (a:Fin (fcard (Parameters s t))→Fin n) {z u:Fin n}
 (hz:¬ named a z) (hzu:z≠u):
 s193 s t a (s192 s t a) z t ∉
  k46 (s193 s t a (s192 s t a) u):=by
 rintro ⟨j,hj⟩
 simp only [s193,dif_neg hst,↓reduceDIte] at hj
 split_ifs at hj <;> first | exact hzu hj.symm | exact hz ⟨_,hj.symm⟩
theorem s143 {p q n:ℕ} (s t:Root p q) (G:SGraph (Fin n))
 (a:Fin (fcard (Parameters s t))→Fin n) (ha:k53 a)
 {x z:Fin n} (hxz:x≠z) (hx:¬ named a x) (hz:¬ named a z)
 (P:FSet (Fin n)) (hv:x∈P):
 let labels:=fun j:s4 s=> s193 s t a (s192 s t a) z j.val
 let U:=(k46 a)ᶜ
 endpointSet G (U \ (P:Set _)) s labels=endpointSet G U s labels →
 (Rrel (pathGadgets s t) G a x z↔∃ w∈endpointSet G U s labels,G.Adj x w):=by
 intro labels U keep
 let c:=s193 s t a x z
 have cx:c s=x:=by simp [c,s193]
 have rem:(fun j:s4 s=>c j.val)=labels:=by
  funext j; simp [c,labels,s193,j.property]
 rw [s144]
 have h:=s134 G s c (s194 s t a ha hxz hx hz) a P
  (cx ▸ hv) (by simpa only [rem,U] using keep)
 rw [rem,keep,cx] at h
 exact h
end Tower
end
section
open Finset MeasureTheory
theorem s56 {p q:ℕ} {V:Type} (G:SGraph V) {U T:Set V}
 (h:U⊆T) (s:Root p q) (a:s4 s→V):
 endpointSet G U s a⊆endpointSet G T s a:=by
 rintro z ⟨w,ho,hw,hi,hsep,he,hpath⟩
 exact ⟨w,ho,fun i=>h (hw i),hi,hsep,he,hpath⟩
namespace Tower
private structure s0 {p q n:ℕ} (s t:Root p q)
 (k lo up overlap:ℕ) (G:SGraph (Fin n)):Prop where
 lower:∀ (b:Fin k→Fin n) (a:Root p q→Fin n),k53 a →
  lo≤(endpointSet G (k46 b)ᶜ s (fun j=>a j.val)).toFinset.card
 upper:∀ a:Root p q→Fin n,k53 a →
  (endpointSet G ({a s}ᶜ) s (fun j=>a j.val)).toFinset.card<up
 shared:∀ a b:Root p q→Fin n,k53 a→k53 b →
  b t∉k46 a→((endpointSet G ({a s}ᶜ) s (fun j=>a j.val)).toFinset ∩
   (endpointSet G ({b s}ᶜ) s (fun j=>b j.val)).toFinset).card<overlap
private theorem s95 {p q n:ℕ} (s t:Root p q) (hst:t≠s)
 (u:UnitI) (a:Fin (fcard (Parameters s t))→Fin n) (ha:k53 a)
 (B S:FSet (Fin n)) (unnamed:∀ z∈B,¬ named a z)
 (D H C lo up overlap Z M:ℕ) (hD:B.card≤D) (hH:0<H) (hC:0<C)
 (ht:(u:ℝ)=((2*H:ℕ):ℝ)⁻¹) (hup:up≤8*H)
 (hlo:2*H≤(lo-D*overlap)*C)
 (hroom:fcard (Parameters s t)+D+D*(p*up)<Z)
 (P:Fin Z→FSet (Fin n)) (hd:(Set.univ:Set (Fin Z)).PairwiseDisjoint P)
 (hM:∀ i,(P i).card=M):
 (k78 (Fin n) u).real {G |
  s0 s t (fcard (Parameters s t)) lo up overlap G ∧
  ¬ ∃ v,∀ j∈B,Rrel (pathGadgets s t) G a v j↔j∈S} ≤
  Z*(1-((256*((C:ℝ)+1))^D)⁻¹)^M:=by
 classical
 let f:=univ.image a
 let U:=(k46 a)ᶜ
 let b:=f∪B
 let c (j:B):=s193 s t a (s192 s t a) j.val
 let d (j:B) (l:s4 s):=c j l.val
 let J:=univ.filter (fun j:B=>j.val∈S)
 have e (j:B):=s50 s t a ha j.val (unnamed _ j.property)
 have A j l:d j l∈b:=by
  dsimp [d,c,s193]
  split_ifs <;> first
   | exact k14 _ (k6 a (k2 _))
   | exact k15 _ j.property
 have hd':((univ:FSet (Fin Z)):Set _).PairwiseDisjoint P:=by simpa using hd
 have N:J.card≤D:=(card_le_univ J).trans (by simpa using hD)
 have w:=s155 u s d U b A univ P hd' J D H C M hH hC N
  ht (fun i _=>hM i) (fun G v j=>Rrel (pathGadgets s t) G a v j.val) (by
   intro G i _ dis keep v hv j
   have o:v∉b:=fun h=>k25.mp dis hv h
   have hx:¬ named a v:=fun ⟨k,h⟩=>o (k14 _ (h ▸ k6 a (k2 k)))
   have L:v≠j.val:=fun h=>o (k15 _ (h ▸ j.property))
   exact s143 s t G a ha L hx (unnamed _ j.property) (P i) hv (keep j))
 refine (probMono (μ:=k78 (Fin n) u) ?_ (measFinite _ _)).trans
  (by simpa only [k10,k92,k33] using w)
 rintro G ⟨prof,miss⟩
 let W (j:B):=(endpointSet G U s (d j)).toFinset
 let r (j:B):=(endpointSet G ({c j s}ᶜ) s (d j)).toFinset
 have g j:W j⊆r j:=by
  intro z hz
  apply k47.mpr
  apply s56 G (s:=s) (U:=U) _ _ (k47.mp hz)
  intro x hx h
  have K:c j s=s192 s t a:=by simp [c,s193]
  exact hx ⟨_,K ▸ (Set.mem_singleton_iff.mp h).symm⟩
 have upper j:(W j).card≤up:=(k3 (g j)).trans (prof.upper _ (e j)).le
 have overlap' (i j:B) (hn:i≠j):(W j∩W i).card≤overlap:=by
  have h:=prof.shared (c j) (c i) (e j) (e i)
   (s49 s t hst a (unnamed _ i.property) (fun h=>hn (k116 h)))
  exact (k3 (inter_subset_inter (g j) (g i))).trans h.le
 have y:b.card≤fcard (Parameters s t)+D:=
  (k22 _ _).trans (k94 (k11.trans (by simp)) hD)
 refine ⟨?_,?_,?_,?_⟩
 · have E:∑ j:B,p*(W j).card≤D*(p*up):=calc
     _≤ ∑ _:B,p*up:=k4 fun j _=>natMulL p (upper j)
     _≤_:=by simp; gcongr
   exact (k94 y E).trans_lt (by simpa using hroom)
 · calc
     _≤ ∑ j∈(univ \ J),(W j).card:=k7
     _≤ ∑ _∈(univ \ J),up:=k4 fun j _=>upper j
     _≤D*(8*H):=by simp only [sum_const,nsmul_eq_mul]; gcongr; exact (card_le_univ _).trans (by simpa using hD)
     _=_:=by ring
 · intro j _
   have sz:=s159 univ W j overlap (fun i _ hij=>overlap' i j hij)
   have er:((univ:FSet B).erase j).card≤D:=(card_le_univ _).trans (by simpa using hD)
   have F:lo≤(W j).card:=prof.lower a (c j) (e j)
   have I:=natMulR overlap er
   change 2*H≤(s156 univ W j).card*C
   exact hlo.trans (natMulR C (by omega))
 · rintro ⟨v,hv⟩
   exact miss ⟨v,fun j hj=>by simpa [J] using hv (⟨j,hj⟩:B)⟩
end Tower
end
section
namespace Tower
open Finset MeasureTheory
private theorem s211 (n D:ℕ) (hn:0<n):
 ((univ:FSet (FSet (Fin n))).filter (fun B=>B.card≤D)).card≤(D+1)*n^D:=by
 let F:=fun i=>(univ:FSet (Fin n)).powersetCard i
 have a:(univ.filter (fun B:FSet (Fin n)=>B.card≤D))⊆(range (D+1)).biUnion F:=
  fun B h=>k8.mpr ⟨B.card,k9.mpr (by have:=(k0.mp h).2; omega),
   k19.mpr ⟨subset_univ _,rfl⟩⟩
 calc
  _≤_:=k3 a
  _≤ ∑ i∈range (D+1),(F i).card:=k7
  _≤ ∑ _∈range (D+1),n^D:=k4 fun i hi=>by
   simp only [F,card_powersetCard,k10,k92]
   exact (Nat.choose_le_pow _ _).trans (natPowR hn (by have:=k9.mp hi; omega))
  _=_:=by simp
private theorem s34 {Z M n:ℕ} (room:Z*M≤n):
 ∃ P:Fin Z→FSet (Fin n),(Set.univ:Set (Fin Z)).PairwiseDisjoint P ∧
  ∀ j,(P j).card=M:=by
 classical
 let f (j:Fin Z) (i:Fin M):Fin n:=⟨(finProdFinEquiv (j,i)).val,
  (finProdFinEquiv (j,i)).isLt.trans_le room⟩
 have c {i j:Fin Z} {a b:Fin M} (h:f i a=f j b):(i,a)=(j,b):=
  finProdFinEquiv.injective (k84 (k56 (fun x:Fin n=>x.val) h))
 refine ⟨fun j=>univ.image (f j),?_,fun j=>?_⟩
 · intro i _ j _ hn
   apply k25.mpr
   intro v hv hw
   obtain ⟨a,_,rfl⟩:=k1.mp hv
   obtain ⟨b,_,h⟩:=k1.mp hw
   exact hn (k56 k118 (c h.symm))
 · rw [k18 _ (fun _ _ h=>k56 k119 (c h))]
   simp
private theorem s10 {p q n m:ℕ} (s t:Root p q) (hst:t≠s)
 (u:UnitI) (H C lo up overlap Z M:ℕ) (hH:0<H) (hC:0<C)
 (ht:(u:ℝ)=((2*H:ℕ):ℝ)⁻¹) (hup:up≤8*H)
 (hlo:2*H≤(lo-zd (m-1)*overlap)*C)
 (hroom:fcard (Parameters s t)+zd (m-1)+zd (m-1)*(p*up)<Z)
 (hpack:Z*M≤n) (hn:0<n):
 let k:=fcard (Parameters s t)
 let D:=zd (m-1)
 (k78 (Fin n) u).real {G |
  s0 s t k lo up overlap G∧¬ s205 (pathGadgets s t) m G} ≤
  (n:ℝ)^k*(((D+1:ℕ):ℝ)*(n:ℝ)^D)^2*Z*(1-((256*((C:ℝ)+1))^D)⁻¹)^M:=by
 classical
 intro k D
 let μ:=k78 (Fin n) u
 let c:=(univ:FSet (FSet (Fin n))).filter (fun B=>B.card≤D)
 let T:=(univ:FSet (Fin k→Fin n)) ×ˢ (c ×ˢ c)
 let ε:=(Z:ℝ)*(1-((256*((C:ℝ)+1))^D)⁻¹)^M
 have hε:0≤ε:=k67 (by positivity) (k64 (k134.mpr
  (inv_le_one_of_one_le₀ (one_le_pow₀ (by linarith [show 0≤(C:ℝ) by positivity])))) _)
 let b (j:(Fin k→Fin n) × FSet (Fin n) × FSet (Fin n)):={G:SGraph (Fin n) |
  k53 j.1∧(∀ z∈j.2.1,¬ named j.1 z)∧j.2.2⊆j.2.1 ∧
  s0 s t k lo up overlap G∧¬ ∃ v,∀ z∈j.2.1,
   Rrel (pathGadgets s t) G j.1 v z↔z∈j.2.2}
 obtain ⟨P,hd,hM⟩:=s34 hpack
 have e j (hj:j∈T):μ.real (b j)≤ε:=by
  rcases j with ⟨a,B,S⟩
  have hD:B.card≤D:=(k0.mp (k13.mp (k13.mp hj).2).1).2
  by_cases h:k53 a∧(∀ z∈B,¬ named a z)∧S⊆B
  · exact (probMono (μ:=μ) (fun _ hg=>hg.2.2.2:
      b (a,B,S)⊆_) (measFinite _ _)).trans
      (s95 s t hst u a h.1 B S h.2.1 D H C lo up overlap Z M hD hH hC
       ht hup hlo hroom P hd hM)
  · have em:b (a,B,S) = ∅:=Set.eq_empty_iff_forall_notMem.mpr
      (fun _ hg=>h ⟨hg.1,hg.2.1,hg.2.2.1⟩)
    simpa only [em,measureReal_empty] using hε
 have hs:c.card≤(D+1)*n^D:=s211 n D hn
 calc
  _≤μ.real (⋃ j∈T,b j):=by
   refine probMono (μ:=μ) ?_ (measFinite _ _)
   rintro G ⟨prof,miss⟩
   change ¬ ∀ a,k53 a→∀ B:FSet (Fin n),(∀ z∈B,¬ named a z) →
    B.card≤D→∀ S⊆B,∃ v,∀ z∈B,Rrel (pathGadgets s t) G a v z↔z∈S at miss
   push Not at miss
   obtain ⟨a,ha,B,unnamed,hsz,S,hS,none⟩:=miss
   refine k48.mpr ⟨(a,B,S),k13.mpr ⟨k2 _,k13.mpr
    ⟨k0.mpr ⟨k2 _,hsz⟩,k0.mpr ⟨k2 _,(k3 hS).trans hsz⟩⟩⟩,
    ha,unnamed,hS,prof,?_⟩
   rintro ⟨v,hv⟩
   obtain ⟨z,hz,contra⟩:=none v
   have:=hv z hz
   tauto
  _≤ ∑ j∈T,μ.real (b j):=probUnionFin _ _
  _≤ ∑ _∈T,ε:=k4 e
  _≤_:=by
   rw [sum_const,nsmul_eq_mul]
   have d:T.card≤n^k*((D+1)*n^D)^2:=by
    simp only [T,card_product,k10,Fintype.card_fun,k92,k73]
    gcongr
   calc
    _≤((n^k*((D+1)*n^D)^2:ℕ):ℝ)*ε:=mulRight (by exact_mod_cast d) hε
    _=_:=by dsimp [ε]; push_cast; ring
private theorem s121 {A L M:ℕ} (hA:0<A) (hM:A*L≤M):
 (1-(A:ℝ)⁻¹)^M≤(2:ℝ)⁻¹^L:=by
 have a1:1≤(A:ℝ):=by exact_mod_cast hA
 have ap:(A:ℝ)≠0:=by positivity
 have b:=s15 (inv_nonneg.mpr (by linarith:0≤(A:ℝ))) (inv_le_one_of_one_le₀ a1) A
 rw [mul_inv_cancel₀ ap,one_add_one_eq_two] at b
 have a:=k134.mpr (inv_le_one_of_one_le₀ a1)
 exact (powAnti a (by linarith [inv_nonneg.mpr (show 0≤(A:ℝ) by positivity)]) hM).trans
  (by rw [k59]; exact powLeft (k64 a _) b L)
private theorem s100 {D C Z M n e k:ℕ} (hD:D+1≤n) (hz:Z≤n)
 (hn:n=2^e) (hm:(256*(C+1))^D*(e*(k+2*D+4))≤M):
 (n:ℝ)^k*(((D+1:ℕ):ℝ)*(n:ℝ)^D)^2*Z*(1-((256*((C:ℝ)+1))^D)⁻¹)^M≤(n:ℝ)⁻¹:=by
 let l:=k+2*D+4
 have b:=s121 (A:=(256*(C+1))^D) (L:=e*l) (by positivity) hm
 push_cast at b
 have ne:(n:ℝ)=(2:ℝ)^e:=by simp [hn]
 have f:0<(n:ℝ):=ne ▸ k66 (by norm_num) _
 have c:(2:ℝ)⁻¹^(e*l)=((n:ℝ)^l)⁻¹:=by rw [ne,k145,k59]
 rw [c] at b
 have hc:((D+1:ℕ):ℝ)≤n:=by exact_mod_cast hD
 have zc:(Z:ℝ)≤n:=by exact_mod_cast hz
 have a:0≤(1-((256*((C:ℝ)+1))^D)⁻¹)^M:=
  k64 (k134.mpr (inv_le_one_of_one_le₀ (one_le_pow₀ (by linarith [show 0≤(C:ℝ) by positivity])))) _
 calc
  _≤(n:ℝ)^k*((n:ℝ)*(n:ℝ)^D)^2*n*((n:ℝ)^l)⁻¹:=by gcongr
  _=_:=by
   have d:(n:ℝ)^l=(n:ℝ)^k*((n:ℝ)^D)^2*(n:ℝ)^4:=by
    dsimp [l]; rw [k60,k60,k28 2 D,k59]
   rw [d]
   field_simp
private theorem s162 {p q n:ℕ} (s t:Root p q) (k lo up overlap:ℕ)
 (μ:Measure (SGraph (Fin n))) [IsFiniteMeasure μ]
 (low:μ.real {G | ∃ (b:Fin k→Fin n) (a:Root p q→Fin n),k53 a ∧
  (endpointSet G (k46 b)ᶜ s (fun j=>a j.val)).toFinset.card<lo}≤(n:ℝ)⁻¹)
 (high:μ.real {G | ∃ a:Root p q→Fin n,k53 a ∧
  up≤(endpointSet G ({a s}ᶜ) s (fun j=>a j.val)).toFinset.card}≤(n:ℝ)⁻¹)
 (both:μ.real {G | ∃ a b:Root p q→Fin n,k53 a∧k53 b ∧
  b t∉k46 a∧overlap ≤
   ((endpointSet G ({a s}ᶜ) s (fun j=>a j.val)).toFinset ∩
    (endpointSet G ({b s}ᶜ) s (fun j=>b j.val)).toFinset).card}≤(n:ℝ)⁻¹):
 μ.real {G | ¬ s0 s t k lo up overlap G}≤3*(n:ℝ)⁻¹:=by
 have h:=(probUnion (μ:=μ) _ _).trans
  (k62 ((probUnion (μ:=μ) _ _).trans (k62 low high)) both)
 refine (probMono (μ:=μ) ?_ (measFinite _ _)).trans (h.trans_eq (by ring))
 rintro G hg
 by_contra! hn
 apply hg
 exact ⟨fun b a ha=>k74 fun h=>hn (k80 (k80 ⟨b,a,ha,h⟩)),
  fun a ha=>lt_of_not_ge fun h=>hn (k80 (k81 ⟨a,ha,h⟩)),
  fun a b ha hb hz=>lt_of_not_ge fun h=>hn (k81 ⟨a,b,ha,hb,hz,h⟩)⟩
theorem s247 {p q:ℕ} (hp:0<p) (hpq:p<q)
 (cop:p.Coprime q) (hα:0<(p:ℝ)/q) (s t:Root p q) (hst:t≠s):
 ∃ m₀:ℕ,∀ m≥ m₀,
  let n:=scale q m
  (sparseRG n ((p:ℝ)/q) hα).real
   {G | ¬ s205 (pathGadgets s t) m G}≤4*(n:ℝ)⁻¹:=by
 classical
 let k:=fcard (Parameters s t)
 obtain ⟨d,m₁,low⟩:=s242 hp hpq.le cop hα s k
 obtain ⟨m₂,high⟩:=s67 hp hpq.le cop hα s
 obtain ⟨m₃,shared⟩:=s239 hp hpq.le cop hα s t hst
 let b:=(2^d)^p
 let C:=2*b
 let A:=256*(C+1)
 let c:=8*q*(k+6)+k+4*p+2*b+4
 obtain ⟨m₄,poly⟩:=s76 c 11
 refine ⟨m₁+m₂+m₃+m₄+A+d+4,fun m hm=>?_⟩
 let D:=zd (m-1)
 let N:=8*D^10
 let M:=2^(4*D^10)
 let R:=2^N
 let n:=R^q
 let Z:=M*R^p
 let a:=M*R^(p-1)
 let lo:=(R/2^d)^p
 let H:=2^(N*p-1)
 let up:=4*R^p
 let u:=sparseP n ((p:ℝ)/q) hα
 let μ:=k78 (Fin n) u
 have kD:m≤D:=u78 m (by omega)
 have d1:1≤D:=by omega
 have W:D≤D^10:=lePow (by decide) _
 have T:D≤D^11:=lePow (by decide) _
 have ND:D≤N:=by dsimp [N]; omega
 have rM:R=M*M:=by dsimp [R,N,M]; rw [← k60]; congr 1; omega
 have e:0<R:=by dsimp [R]; positivity
 have y:0<M:=by dsimp [M]; positivity
 have J:0<C:=by dsimp [C,b]; positivity
 have O:0<H:=by dsimp [H]; positivity
 have g:2*H=R^p:=by
  dsimp [H,R]
  rw [← k59,← pow_succ',subAdd (k37 (by omega) hp)]
 have I:R=2^d*2^(N-d):=by dsimp [R]; rw [← k60]; congr 1; omega
 have x:lo*b=R^p:=by
  dsimp [lo,b]
  conv_lhs=>rw [I,Nat.mul_div_cancel_left _ (by positivity)]
  rw [← k137,k28,I]
 have j:c*D^11≤2^D:=poly D (by omega)
 have z:2^D≤M:=natPowR (by decide) (by omega:D≤4*D^10)
 have o:c*D≤M:=(natMulL _ T).trans (j.trans z)
 have kl:k≤k*D:=leMulR _ d1
 have F:k+D+4*p*D<M:=by
  have h:=(natMulR D (by dsimp [c]; omega:k+4*p+2≤ c)).trans o
  simp only [k30] at h
  omega
 have r:2*D*b≤M:=calc
  _=(2*b)*D:=Nat.mul_right_comm 2 D b
  _≤ c*D:=natMulR D (by dsimp [c]; omega)
  _≤M:=o
 have E:k+D+D*(p*up)<Z:=calc
  _≤(k+D+4*p*D)*R^p:=by dsimp [up]; nlinarith only [leMulR (k+D) (k66 e p)]
  _<_:=Nat.mul_lt_mul_of_pos_right F (k66 e _)
 have i:Z*M≤n:=calc
  _=R^p*(M*M):=by dsimp [Z]; ring
  _=R^(p+1):=by rw [← rM,k61]
  _≤R^q:=natPowR e hpq
 have S:Z≤n:=(leMulR _ y).trans i
 have lD:D+1≤n:=calc
  D+1≤2^D:=ltTwoPow
  _≤M:=z
  _≤R:=rM ▸ leMulR _ y
  _≤n:=lePow (by omega:q≠0) R
 have w:2*D*a≤lo:=by
  have hb:0<b:=by dsimp [b]; positivity
  refine Nat.le_of_mul_le_mul_right ?_ hb
  rw [x]
  calc
   _=(2*D*b)*(M*R^(p-1)):=by dsimp [a]; ring
   _≤M*(M*R^(p-1)):=natMulR _ r
   _=R^p:=by rw [← k29,← rM,← pow_succ',subAdd hp]
 rw [k29] at w
 have U:2*H≤(lo-D*a)*C:=calc
  _=lo*b:=g.trans x.symm
  _≤(2*(lo-D*a))*b:=natMulR b (by omega)
  _=_:=by dsimp [C]; ring
 have ht:(u:ℝ)=((2*H:ℕ):ℝ)⁻¹:=by
  rw [g,k27]
  exact s212 R p q (hp.trans hpq) hα
 have B:=s162 s t k lo up a μ (low m (by omega)) (high m (by omega)) (shared m (by omega))
 have P:=s10 s t hst u H C lo up a Z M O J ht
  (by dsimp [up]; rw [← g]; omega) U E i (k66 e _)
 have V:n=2^(N*q):=(k59 2 N q).symm
 have f:(N*q)*(k+2*D+4)≤2^D:=by
  calc
   _≤(N*q)*((k+6)*D):=natMulL _ (by nlinarith only [kl,d1])
   _=(8*q*(k+6))*D^11:=by dsimp [N]; ring
   _≤ c*D^11:=natMulR _ (by dsimp [c]; omega)
   _≤_:=j
 have v:A^D*((N*q)*(k+2*D+4))≤M:=calc
  _≤(2^A)^D*2^D:=natMul (Nat.pow_le_pow_left A.lt_two_pow_self.le _) f
  _=2^((A+1)*D):=by rw [← k59,← k60]; congr 1; ring
  _≤M:=by
   apply natPowR (by decide)
   have h2:D^2≤D^10:=natPowR d1 (by decide)
   have L:=natMulR D (by omega:A+1≤D)
   nlinarith only [h2,L,show 0≤D^10 by omega]
 have K:=s100 (C:=C) (M:=M) (k:=k) lD S V v
 have Q:=(probUnion (μ:=μ) _ _).trans (k62 B (P.trans K))
 change μ.real {G | ¬ s205 (pathGadgets s t) m G}≤4*(n:ℝ)⁻¹
 refine (probMono (μ:=μ) ?_ (measFinite _ _)).trans (Q.trans_eq (by ring))
 intro G h
 by_cases reg:s0 s t k lo up a G
 · exact k81 ⟨reg,h⟩
 · exact k80 reg
end Tower
end
section
namespace Tower
open Finset MeasureTheory
def EventE2 {k n:ℕ} (g:Gadgets k) (m:ℕ) (G:SGraph (Fin n)):Prop:=
 (∀ a,valid g G a→∀ x∈u140 g G a,(levelSet g G a x).card≤zd (m-1) →
  s195 (Rrel g G a) (levelSet g G a x)) ∧
 (∀ a,valid g G a→(u140 g G a).card≤zd (m-1) →
  s195 (Rrel g G a) (u140 g G a))
theorem s71 {p q:ℕ} (hp:0<p) (hpq:p<q)
 (cop:p.Coprime q) (hα:0<(p:ℝ)/q) (s t:Root p q) (hst:t≠s):
 ∃ M:ℕ,∀ m≥M,
  let n:=scale q m
  (sparseRG n ((p:ℝ)/q) hα).real
   {G | ¬ EventE2 (pathGadgets s t) m G}≤4*(n:ℝ)⁻¹:=by
 obtain ⟨M,hm⟩:=s247 hp hpq cop hα s t hst
 refine ⟨M,fun m h=>?_⟩
 let μ:=sparseRG (scale q m) ((p:ℝ)/q) hα
 have:ProbMeas μ:=by dsimp [μ,sparseRG]; infer_instance
 refine (probMono (μ:=μ) ?_ (measFinite _ _)).trans (hm m h)
 intro G hb hall
 obtain ⟨level,dom⟩:=s244 s t G hall
 exact hb ⟨fun a hv x _=>level a hv.1 x,fun a hv=>dom a hv.1⟩
end Tower
end
section
open Finset MeasureTheory
private theorem s227 {n p:ℕ} (F:FSet (Fin p→Fin n)) (T:FSet (Fin n))
 (hit:∀ w∈F,∃ i,w i∈T):F.card≤p*T.card*n^(p-1):=by
 classical
 let b (i j:Fin p):=if j=i then T else univ
 let a (i:Fin p):=Fintype.piFinset (b i)
 have d:F⊆univ.biUnion a:=by
  intro w hw
  obtain ⟨i,hi⟩:=hit w hw
  refine k8.mpr ⟨i,k2 _,Fintype.mem_piFinset.mpr (fun j=>?_)⟩
  by_cases h:j=i <;> simp [b,h,hi]
 have c (i:Fin p):(a i).card=T.card*n^(p-1):=by
  rw [Fintype.card_piFinset,← mul_prod_erase _ _ (k2 i)]
  simp only [b,if_pos rfl]
  congr 1
  calc
   _ = ∏ _j∈univ.erase i,n:=prod_congr rfl fun j hj=>by simp [(k17.mp hj).1]
   _=_:=by simp
 calc
  _≤_:=k3 d
  _≤ ∑ i,(a i).card:=k7
  _=_:=by simp [c,k29]
theorem s196 {n p:ℕ} (t:UnitI)
 (F:FSet (Fin p→Fin n)) (E:(Fin p→Fin n)→FSet (Sym2 (Fin n)))
 (loopless:∀ w∈F,∀ e∈E w,¬ e.IsDiag) (e:ℕ) (size:∀ w∈F,(E w).card=e)
 (T:FSet (Fin n)):
 (k78 (Fin n) t).real {G |
  ∃ w∈F,(∃ j,w j∈T)∧(E w:Set _)⊆G.edgeSet} ≤
  ((p*T.card*n^(p-1):ℕ):ℝ)*(t:ℝ)^e:=by
 classical
 let A:=F.filter (fun w=>∃ j,w j∈T)
 let μ:=k78 (Fin n) t
 let a w:={G:SGraph (Fin n) | (E w:Set _)⊆G.edgeSet}
 have b w (hw:w∈A):μ.real (a w)=(t:ℝ)^e:=by
  rw [← size w (k0.mp hw).1]
  exact s151 _ _ _ (loopless w (k0.mp hw).1)
 calc
  _≤μ.real (⋃ w∈A,a w):=by
   refine probMono (μ:=μ) ?_ (measFinite _ _)
   rintro G ⟨w,hw,hj,he⟩
   exact k48.mpr ⟨w,k0.mpr ⟨hw,hj⟩,he⟩
  _≤ ∑ w∈A,μ.real (a w):=probUnionFin _ _
  _=(A.card:ℝ)*(t:ℝ)^e:=by rw [k132 rfl b]; simp
  _≤_:=mulRight (by exact_mod_cast s227 A T (fun _ h=>(k0.mp h).2))
   (k64 t.property.1 _)
private theorem s92 {p q R:ℕ} (hp:0<p) (hpq:p≤q) (hR:1≤R)
 (hα:0<(p:ℝ)/q) (s:Root p q) (a:Root p q→Fin (R^q)) (T:FSet (Fin (R^q))):
 let A:=s102 hp hpq s a
 (sparseRG (R^q) ((p:ℝ)/q) hα).real {G |
  ∃ w∈A.paths,(∃ j,w j∈T)∧(A.E w:Set _)⊆G.edgeSet} ≤
  (p:ℝ)*T.card/(R:ℝ)^(q-p):=by
 intro A
 let t:=sparseP (R^q) ((p:ℝ)/q) hα
 refine (s196 t A.paths A.E (s103 hp hpq s a) (q-1) A.card T).trans_eq ?_
 have hr:0<(R:ℝ):=by exact_mod_cast hR
 rw [show (t:ℝ)=((R:ℝ)^p)⁻¹ from s212 R p q (hp.trans_le hpq) hα]
 push_cast
 rw [k145,← k59,← k59]
 have ex:q*(p-1)+(q-p)=p*(q-1):=by
  rw [Nat.mul_sub,Nat.mul_sub,Nat.mul_one,Nat.mul_one,k28 q p]
  have hm:=leMulL q hp
  omega
 rw [← ex,k60]
 field_simp
end
section
open Finset
def pathInside {p q:ℕ} {V:Type} (G:SGraph V) (U:Set V) (c:Root p q→V):Prop:=
 ∃ w:Fin p→V,k53 (k50 c w)∧(∀ i,w i∈U) ∧
  (∀ j,G.Adj (w j.1) (c j))∧∀ i:Fin (p-1),
   G.Adj (w ⟨i.val,by have:=i.isLt; omega⟩) (w ⟨i.val+1,by have:=i.isLt; omega⟩)
theorem s139 {p q:ℕ} {V:Type} (G:SGraph V) {U T:Set V}
 (h:U⊆T) (c:Root p q→V):pathInside G U c→pathInside G T c:=
 fun ⟨w,hi,hw,he,hp⟩=>⟨w,hi,fun i=>h (hw i),he,hp⟩
theorem s78 {p q:ℕ} {V κ:Type} [Fintype V]
 (G:SGraph V) (U:Set V) (s:Root p q) (base:s4 s→V)
 (c:V→V→Root p q→V) (B reserved:FSet V) (I:FSet κ) (P:κ→FSet V)
 (dis:(I:Set κ).PairwiseDisjoint P)
 (room:reserved.card+p*(endpointSet G U s base).toFinset.card*(B.card+1)<I.card):
 ∃ i∈I,k57 (P i) reserved ∧
  endpointSet G (U \ (P i:Set V)) s base=endpointSet G U s base ∧
  (∀ y∈P i,endpointSet G (U \ {y}) s base=endpointSet G (U \ (P i:Set V)) s base) ∧
  ∀ x∈endpointSet G U s base,∀ z∈B,
   pathInside G U (c x z)↔pathInside G (U \ (P i:Set V)) (c x z):=by
 classical
 let A:=(endpointSet G U s base).toFinset
 let J:=(A ×ˢ B).filter (fun j=>pathInside G U (c j.1 j.2))
 have d (j:J):=(k0.mp j.property).2
 let w (j:J):=(d j).choose
 let F:=(univ:FSet J).biUnion (fun j=>univ.image (w j))
 have b:F.card≤p*(A.card*B.card):=calc
  _≤ ∑ j:J,(univ.image (w j)).card:=k7
  _≤ ∑ _:J,p:=k4 fun j _=>k11.trans (by simp)
  _=p*J.card:=by simp [k28]
  _≤_:=natMulL _ ((card_filter_le _ _).trans_eq (card_product _ _))
 have e:(reserved∪F).card + ∑ _:Unit,p*(endpointSet G U s base).toFinset.card<I.card:=by
  simp only [Fintype.sum_unique]
  have h:=k22 reserved F
  change reserved.card+p*A.card*(B.card+1)<I.card at room
  change _+p*A.card<I.card
  nlinarith only [room,b,h]
 obtain ⟨i,hi,hd,he⟩:=s77 G (fun _:Unit=> s)
  (fun _=>base) (fun _=>U) (reserved∪F) I P dis e
 have a:=he ()
 refine ⟨i,hi,hd.mono_right subset_union_left,a,?_,?_⟩
 · intro y hy
   apply Set.Subset.antisymm
   · rw [a]; exact s56 G Set.sdiff_subset _ _
   · refine s56 G ?_ s base
     exact fun _ hv=>⟨hv.1,fun h=>hv.2 ((Set.mem_singleton_iff.mp h).symm ▸ hy)⟩
 · intro x hx z hz
   refine ⟨fun h=>?_,s139 G Set.sdiff_subset _⟩
   let j:J:=⟨(x,z),k0.mpr ⟨k13.mpr ⟨k47.mpr hx,hz⟩,h⟩⟩
   obtain ⟨hin,hu,edges,path⟩:=(d j).choose_spec
   refine ⟨w j,hin,fun k=>⟨hu k,?_⟩,edges,path⟩
   intro hk
   exact k25.mp hd hk (k15 _ (k8.mpr
    ⟨j,k2 _,k6 _ (k2 k)⟩))
end
section
open FirstOrder Language Finset MeasureTheory
theorem s138 {p q:ℕ} {V ι:Type} [Finite ι] (G:SGraph V)
 (a:Root p q→V) (banned:ι→V):
 pathInside G (k46 banned)ᶜ a↔@Formula.Realize _ _ G.structure _
  (s133 p q ι) (k50 a banned):=by
 rw [s186]
 unfold pathInside
 exact exists_congr fun w=>and_congr_right fun _ =>
  and_congr (by simp [Set.mem_range,eq_comm]) Iff.rfl
end
section
namespace Tower
open Finset MeasureTheory
theorem s24 {p q:ℕ} (hp:0<p) (hpq:p<q)
 (cop:p.Coprime q) (hα:0<(p:ℝ)/q) (s t:Root p q) (hst:t≠s):
 ∃ M:ℕ,∀ m≥M,
  let n:=scale q m
  (sparseRG n ((p:ℝ)/q) hα).real
   {G | ¬ (u177 (pathGadgets s t) m G∧s205 (pathGadgets s t) m G)} ≤
   5*(n:ℝ)⁻¹:=by
 obtain ⟨M₁,cap⟩:=s245 hp hpq.le hα s t
 obtain ⟨M₂,univ⟩:=s247 hp hpq cop hα s t hst
 refine ⟨max M₁ M₂,fun m hm=>?_⟩
 let μ:=sparseRG (scale q m) ((p:ℝ)/q) hα
 have:ProbMeas μ:=by dsimp [μ,sparseRG]; infer_instance
 have h:=(probUnion (μ:=μ) _ _).trans (k62 (cap m (by omega)) (univ m (by omega)))
 refine (probMono (μ:=μ) ?_ (measFinite _ _)).trans (h.trans_eq (by ring))
 intro G hg
 exact not_and_or.mp hg
end Tower
end
section
open Finset MeasureTheory
theorem s220 {p q:ℕ} (hp:0<p) (hpq:p≤q)
 (cop:p.Coprime q) (hα:0<(p:ℝ)/q) (s:Root p q) (power:ℕ):
 ∃ d M:ℕ,∀ m≥M,∀ l≤(zd (m-1))^9,
  let D:=zd (m-1)
  let R:=2^(8*D^10)
  let n:=R^q
  let K:=2^l
  ∀ V:(Root p q→Fin n)→FSet (Fin n),(∀ a,n≤K*(V a).card) →
  (sparseRG n ((p:ℝ)/q) hα).real
   {G | ∃ a:Root p q→Fin n,k53 a ∧
    (endpointSet G (V a) s (fun j=>a j.val)).toFinset.card<(R/(2^d*K))^p} ≤
    ((n:ℝ)^power)⁻¹:=by
 classical
 let k:=fcard (Root p q)
 let J:=q*k+q*power+1
 let e:=J*p+k+1
 let F:=2^e
 let c:=4*F^p*(2*(q-1)+1)^p+4^p*(p+k+1)^p
 refine ⟨e+2,e+4+c*J+p*J,fun m hm l hl=>?_⟩
 let D:=zd (m-1)
 let N:=8*D^10
 let K:=2^l
 let C:=F*K
 let x:=2^(N-(e+2+l))
 let R:=2^N
 let n:=R^q
 have z:m≤D:=u78 m (by omega)
 have hD:1≤D:=by omega
 have w:D^9*D=D^10:=by rw [← k61]
 have h9:D^9≤D^10:=natPowR hD (by decide)
 have h1:D≤D^10:=by simpa using (natPowR hD (by decide:1≤10))
 change l≤D^9 at hl
 have hN:e+2+l≤N:=by
  dsimp [N]
  omega
 have hK:0<K:=k40 _
 have hF:0<F:=k40 _
 have hC:=k37 hF hK
 have hx:0<x:=k40 _
 have hR:0<R:=k40 _
 have v:4*C*x=R:=by
  change 4*(2^e*2^l)*2^(N-(e+2+l))=2^N
  rw [show 4=2^2 by decide,← k60,← k60,← k60]
  congr 1
  omega
 have r:R/(2^(e+2)*K)=x:=by
  rw [← v,show 2^(e+2)*K=4*C by dsimp [C,F]; rw [k60]; ring]
  exact Nat.mul_div_cancel_left _ (by positivity)
 intro _ _ _ _ V hV
 let c':=4*C^p*(2*(q-1)+1)^p+4^p*(p+k+1)^p
 have g (u:ℕ) (heq:4*C*x=u)
  (W:(Root p q→Fin (u^q))→FSet (Fin (u^q)))
  (hw:∀ a,u^q≤K*(W a).card):
  (sparseRG (u^q) ((p:ℝ)/q) hα).real
   {G | ∃ a:Root p q→Fin (u^q),k53 a ∧
    (endpointSet G (W a) s (fun j=>a j.val)).toFinset.card<x^p} ≤
   ((u^q:ℕ):ℝ)^k*((c':ℝ)/u)^J:=by
  subst u
  apply (s241 (C:=C) (J:=J) hp hpq cop hx hC hα s W ?_).trans_eq
  · dsimp only [c',k]
    push_cast
    rfl
  · intro a _
    let b:=4*x*(4*C*x)^(q-1)
    have hb:0<b:=by dsimp [b]; positivity
    have hn:(4*C*x)^q=K*(F*b):=by
     conv_lhs=>rw [← subAdd (hp.trans_le hpq),k61]
     dsimp [b,C]
     ring
    have f:F*b≤(W a).card:=Nat.le_of_mul_le_mul_left (hn ▸ hw a) hK
    have he:J*p+k≤F:=by
     have:=ltTwoPow (n:=e)
     dsimp [e,F] at *
     omega
    exact (show J*(p*b)+k≤F*b by
     nlinarith only [natMulR b he,leMulR k hb]).trans f
 have t:=g R v V hV
 have o:c'≤ c*K^p:=by
  have hh:=leMulR (4^p*(p+k+1)^p) (k66 hK p)
  dsimp [c',c,C]
  rw [k137]
  nlinarith only [hh]
 have y:c'^J≤R:=calc
  _≤(2^c*K^p)^J:=Nat.pow_le_pow_left
   (o.trans (natMulR _ (ltTwoPow.le))) _
  _=2^((c+l*p)*J):=by dsimp [K]; rw [← k59,← k60,← k59]
  _≤_:=by
   apply natPowR (by decide)
   have h:=natMul hl (show p*J≤D by omega)
   dsimp [N]
   nlinarith only [h,w,h1,show c*J≤D by omega]
 have hc':(c':ℝ)^J≤R:=by exact_mod_cast y
 change (sparseRG n ((p:ℝ)/q) hα).real
  {G | ∃ a:Root p q→Fin n,k53 a ∧
   (endpointSet G (V a) s (fun j=>a j.val)).toFinset.card<(R/(2^(e+2)*K))^p}≤_
 rw [r]
 refine t.trans ?_
 have i:0<(R:ℝ):=by exact_mod_cast hR
 change ((R^q:ℕ):ℝ)^k*((c':ℝ)/R)^J≤(((R^q:ℕ):ℝ)^power)⁻¹
 rw [k27,div_pow,← k59,inv_eq_one_div,← k59]
 apply (k147 (k66 i (q*power))).2
 rw [← mul_div_assoc,div_mul_eq_mul_div,div_le_one (k66 i J)]
 calc
  _≤(R:ℝ)^(q*k)*R*(R:ℝ)^(q*power):=by gcongr
  _=_:=by dsimp [J]; rw [k61,k60]; ring
end
section
namespace Tower
open Finset MeasureTheory
theorem s118 {k n:ℕ} {g:Gadgets k} {G:SGraph (Fin n)}
 {a:Fin k→Fin n} {x y:Fin n}
 (trace:∀ S⊆levelSet g G a x,∃! u,u∈levelSet g G a y ∧
  ∀ z∈levelSet g G a x,Rrel g G a u z↔z∈S):u92 g G a x y:=by
 classical
 apply (s117 _ _ _ _ _).2
 let A:=levelSet g G a x
 let c (v:Fin n):=A.filter (Rrel g G a v)
 have b v z (hz:z∈A):Rrel g G a v z↔z∈c v:=by simp [c,hz]
 constructor
 · intro u hu v hv hne
   by_contra! h
   obtain ⟨w,_,hw⟩:=trace (c u) (filter_subset _ _)
   exact hne ((hw u ⟨hu,b u⟩).trans
    (hw v ⟨hv,fun z hz=>(h z hz).symm.trans (b u z hz)⟩).symm)
 · intro v
   obtain ⟨u,⟨hu,rep⟩,_⟩:=trace (c v) (filter_subset _ _)
   exact ⟨u,hu,fun z hz=>(rep z hz).trans (b v z hz).symm⟩
theorem s107 {k n m:ℕ} {g:Gadgets k} {G:SGraph (Fin n)}
 {a:Fin k→Fin n} (x:Fin m→Fin n) (w:{j:Fin m // 0< j.val}→Fin n)
 (markers:∀ z,inE g G a z↔∃ j,w j=z)
 (table:∀ i j,Rrel g G a (x i) (w j)↔j.val≤ i) (i j:Fin m):
 less g G a (x i) (x j)↔i< j:=by
 constructor
 · rintro ⟨_,z,hz,hj,hi⟩
   obtain ⟨l,rfl⟩:=(markers z).1 hz
   exact lt_of_lt_of_le (lt_of_not_ge (fun h=>hi ((table i l).2 h))) ((table j l).1 hj)
 · intro hij
   constructor
   · intro z hz hi
     obtain ⟨l,rfl⟩:=(markers z).1 hz
     exact (table j l).2 (((table i l).1 hi).trans hij.le)
   · let l:{j:Fin m // 0< j.val}:=⟨j,by have:i.val< j.val:=hij; omega⟩
     exact ⟨w l,(markers _).2 ⟨l,rfl⟩,(table j l).2 k72,
      fun h=>hij.not_ge ((table i l).1 h)⟩
end Tower
end
section
open Finset MeasureTheory EdgeBlocks
theorem s88 {n:ℕ} (t:UnitI) (P:FSet (Fin n))
 (D:Set (SGraph (Fin n))) (B:P→Set (SGraph (Fin n)))
 (hD:∀ G H:SGraph (Fin n),
  (∀ x∉P,∀ y∉P,G.Adj x y↔H.Adj x y)→(G∈D↔H∈D))
 (hB:∀ v (G H:SGraph (Fin n)),
  (∀ y∉P,G.Adj v.val y↔H.Adj v.val y)→(G∈B v↔H∈B v)):
 let μ:=k78 (Fin n) t
 μ.real {G | G∈D∧∀ v,G∈B v}=μ.real D * ∏ v,μ.real (B v):=by
 classical
 intro μ
 let c:Option P→FSet (Fin n)
  | none=>∅
  | some v=>{v.val}
 have p:k53 c:=by
  rintro (_|u) (_|v) h <;> simp_all [c]
 let T (i:Option P):=(univ:FSet (Edge n)).filter (fun e=>e.val.toFinset∩P=c i)
 let b:Option P→Set (SGraph (Fin n))
  | none=>D
  | some v=>B v
 have o:k87 ((univ:FSet (Option P)):Set _) T:=by
  intro i _ j _ hij
  exact k25.mpr fun _ hi hj =>
   hij (p ((k0.mp hi).2.symm.trans (k0.mp hj).2))
 have a:=u218 univ T o (t:ℝ) (fun i f=>u200 f∈b i) (by
  intro i _ f g hagree
  cases i with
  | none =>
    apply hD
    intro x hx y hy
    by_cases eq:x=y
    · subst y; simp
    rw [u201 f eq,u201 g eq,hagree (edge x y eq) (k0.mpr ⟨k2 _,?_⟩)]
    ext w
    simp [edge,Sym2.toFinset_mk_eq,c]
    grind
  | some v =>
    apply hB
    intro y hy
    have k:v.val≠y:=fun h=>hy (h ▸ v.property)
    rw [u201 f k,u201 g k,hagree (edge v.val y k) (k0.mpr ⟨k2 _,?_⟩)]
    ext w
    simp [edge,Sym2.toFinset_mk_eq,c]
    grind [v.property])
 have d (f:Edge n→Bool):
  (∀ i∈(univ:FSet (Option P)),u200 f∈b i) ↔
   u200 f∈D∧∀ v,u200 f∈B v:=
  ⟨fun h=>⟨h none (k2 _),fun v=>h (some v) (k2 _)⟩,
   fun h i _=>by cases i with | none=>exact h.1 | some v=>exact h.2 v⟩
 simp only [μ,s167,u212]
 simp_rw [d] at a
 rw [Fintype.prod_option] at a
 exact a
theorem s87 {n:ℕ} (t:UnitI) (P A:FSet (Fin n))
 (hd:k57 P A) (D:Set (SGraph (Fin n)))
 (hD:∀ G H:SGraph (Fin n),
  (∀ x∉P,∀ y∉P,G.Adj x y↔H.Adj x y)→(G∈D↔H∈D))
 (F:FSet (FSet (Fin n))) (k:ℕ) (hF:F⊆A.powersetCard k):
 let μ:=k78 (Fin n) t
 μ.real {G | G∈D∧∀ v:P,A.filter (G.Adj v.val)∉F} =
  μ.real D*(1 - F.card*(t:ℝ)^k*(1-(t:ℝ))^(A.card-k))^P.card:=by
 classical
 intro μ
 let B (v:P):={G:SGraph (Fin n) | A.filter (G.Adj v.val)∈F}
 have c (v:P) (G H:SGraph (Fin n))
  (h:∀ y∉P,G.Adj v.val y↔H.Adj v.val y):G∈(B v)ᶜ↔H∈(B v)ᶜ:=by
  have he:A.filter (G.Adj v.val)=A.filter (H.Adj v.val):=
   k129 fun y hy=>h y (fun hp=>k25.mp hd hp hy)
  change _∉F↔_∉F
  rw [he]
 have b (v:P):μ.real (B v)=F.card*(t:ℝ)^k*(1-(t:ℝ))^(A.card-k):=by
  let a (y:Fin n):={G:SGraph (Fin n) | G.Adj v.val y}
  have h:=s114 μ Set.univ MeasurableSet.univ a
   (fun _=>k123 _)
   A (t:ℝ) (by
    intro S hS
    let E:=u66 v.val S
    have d:(Set.univ∩⋂ i∈S,a i) = {G:SGraph (Fin n) | (E:Set _)⊆G.edgeSet}:=by
     ext G
     simp [E,a,u66,Set.subset_def]
    rw [d,s151,show μ.real Set.univ=1 by simp [μ,measureReal_def],k150,show E.card=S.card from s213 _ _]
    rintro e he
    obtain ⟨w,hw,rfl⟩:=k1.mp he
    exact fun h=>k25.mp hd v.property ((Sym2.mk_isDiag_iff.mp h).symm ▸ hS hw))
   F k hF
  simpa [a,B,k77] using h
 have f (v:P):μ.real ((B v)ᶜ)=1 - F.card*(t:ℝ)^k*(1-(t:ℝ))^(A.card-k):=by
  rw [measureReal_compl (k123 _),
   show μ.real Set.univ=1 by simp [μ,measureReal_def],b]
 have h:=s88 t P D (fun v=>(B v)ᶜ) hD c
 change _=μ.real D * ∏ v,μ.real ((B v)ᶜ) at h
 simp only [f,prod_const,k10,Fintype.card_coe] at h
 simpa [B,μ] using h
end
section
open Finset MeasureTheory
theorem u297 {n k:ℕ} (t:UnitI)
 (P:FSet (Fin n)) (A:SGraph (Fin n)→FSet (Fin n))
 (F:SGraph (Fin n)→FSet (FSet (Fin n))) (ε:ℝ) (hε:0≤ε)
 (dep:∀ G H:SGraph (Fin n),
  (∀ x∉P,∀ y∉P,G.Adj x y↔H.Adj x y)→A G=A H∧F G=F H):
 (k78 (Fin n) t).real {G |
  k57 P (A G)∧F G⊆(A G).powersetCard k ∧
  (1-(F G).card*(t:ℝ)^k*(1-(t:ℝ))^((A G).card-k))^P.card≤ε ∧
  ∀ v:P,(A G).filter (G.Adj v.val)∉F G}≤ε:=by
 classical
 let μ:=k78 (Fin n) t
 let a (i:FSet (Fin n) × FSet (FSet (Fin n))):=
  {G:SGraph (Fin n) | A G=i.1∧F G=i.2}
 set event:={G:SGraph (Fin n) | _}
 have e i:μ.real (a i∩event)≤μ.real (a i)*ε:=by
  by_cases hn:(a i∩event).Nonempty
  · obtain ⟨G,⟨ha,hf⟩,hd,hs,hbound,_⟩:=hn
    simp only [ha,hf] at hd hs hbound
    have b:=s87 t P i.1 hd (a i) (by
     intro G H agree
     obtain ⟨eq₁,eq₂⟩:=dep G H agree
     simp only [a,Set.mem_ofPred_eq,eq₁,eq₂]) i.2 k hs
    refine (probMono (μ:=μ) ?_ (measFinite _ _)).trans
     (b.le.trans (mulLeft hbound probNonneg))
    rintro H ⟨hH,_,_,_,hno⟩
    exact ⟨hH,hH.1 ▸ hH.2 ▸ hno⟩
  · rw [Set.not_nonempty_iff_eq_empty.mp hn,measureReal_empty]
    exact k67 probNonneg hε
 have f:k87 ((univ:FSet (FSet (Fin n) × FSet (FSet (Fin n)))):Set _) a:=by
  intro i _ j _ h
  exact k49.mpr fun _ hi hj =>
   h (Prod.ext (hi.1.symm.trans hj.1) (hi.2.symm.trans hj.2))
 have c:⋃ i∈(univ:FSet _),a i=Set.univ:=by
  apply Set.eq_univ_of_forall
  exact fun G=>k48.mpr ⟨(A G,F G),k2 _,rfl,rfl⟩
 have d:∑ i,μ.real (a i)=1:=by
  rw [← measureReal_biUnion_finset f (fun i _ =>
   k123 _),c]
  simp [μ,measureReal_def]
 calc
  μ.real event≤μ.real (⋃ i∈(univ:FSet _),a i∩event):=by
   apply probMono (μ:=μ) _ (measFinite _ _)
   exact fun G hg=>k48.mpr ⟨(A G,F G),k2 _,⟨rfl,rfl⟩,hg⟩
  _≤ ∑ i,μ.real (a i∩event):=probUnionFin _ _
  _≤ ∑ i,μ.real (a i)*ε:=k4 fun i _=>e i
  _=ε:=by rw [← sum_mul,d,k150]
end
section
open Finset
theorem s39 {p q R:ℕ} (hp:0<p) (hpq:p≤q) (cop:p.Coprime q)
 (hR:1≤R) (A:FSet (Fin p→Fin (R^q)))
 (label:(Fin p→Fin (R^q))→u16→Fin (R^q))
 (hslot:∀ f∈A,∀ j:Fin p,label f (.inl j.val)=f j)
 (E:(Fin p→Fin (R^q))→FSet (Sym2 (Fin (R^q))))
 (hsub:∀ f∈A,E f⊆(u25 p q (range p)).image (Sym2.map (label f)))
 (hcard:∀ f∈A,(E f).card=q)
 (old:FSet (Sym2 (Fin (R^q)))) (hpay:∀ f∈A,¬ E f⊆old):
 ∑ f∈A,((R:ℝ)^p)⁻¹ ^ (E f \ old).card ≤
  A.card*((R:ℝ)^p)⁻¹^q+(2*(old.card:ℝ)+1)^p/R:=by
 classical
 let _:Inhabited (Fin (R^q)):=⟨⟨0,k66 hR q⟩⟩
 let a f:=if h:(E f \ old).Nonempty then h.choose else default
 have hd f (hf:f∈A):a f∈E f \ old:=by
  simp only [a,dif_pos (sdiff_nonempty.mpr (hpay f hf))]
  exact (sdiff_nonempty.mpr (hpay f hf)).choose_spec
 let F f:=(E f).erase (a f)
 have d:=s131 hp hpq cop hR A label hslot F
  (fun f hf=>(erase_subset _ _).trans (hsub f hf))
  (fun f hf=>(card_erase_of_mem (k5.mp (hd f hf)).1).trans (k56 (·-1) (hcard f hf))) old
 let u:=((R:ℝ)^p)⁻¹
 have b f (hf:f∈A):u^(E f \ old).card=u*u^(F f \ old).card:=by
  have c:F f \ old=(E f \ old).erase (a f):=by ext; simp [F]; tauto
  rw [c,card_erase_of_mem (hd f hf),← pow_succ',subAdd (k21.mpr ⟨_,hd f hf⟩)]
 have hr:0<(R:ℝ):=by exact_mod_cast hR
 calc
  _=u * ∑ f∈A,u^(F f \ old).card:=by rw [mul_sum]; exact k132 rfl b
  _≤_:=mulLeft d (by dsimp [u]; positivity)
  _=_:=by
   change u*((A.card:ℝ)*u^(q-1)+_)=(A.card:ℝ)*u^q+_
   rw [show u^q=u*u^(q-1) by rw [← pow_succ',subAdd (hp.trans_le hpq)]]
   dsimp only [u]
   field_simp
theorem s43 {V:Type*} [k58 V] {p:ℕ}
 (hp:0<p) (w:Fin p→V) (z b:V) (inside blocked:Set V)
 (old base E:FSet (Sym2 V)) (hz:z∈inside) (hb:b∉inside) (hb':b∉blocked)
 (away:∀ i,w i∉blocked)
 (cut:∀ x∈inside,∀ y∉blocked,s(x,y)∈old∪base→y∈inside)
 (first:s(z,w ⟨0,hp⟩)∈E) (last:s(w ⟨p-1,by omega⟩,b)∈E)
 (path:∀ i j:Fin p,j.val=i.val+1→s(w i,w j)∈E):
 ¬ E⊆old∪base:=by
 intro h
 have a (i:ℕ) (hi:i<p):w ⟨i,hi⟩∈inside:=by
  induction i with
  | zero=>exact cut z hz _ (away _) (h first)
  | succ j ih =>
    have hj:j<p:=by omega
    exact cut _ (ih hj) _ (away _) (h (path ⟨j,hj⟩ ⟨j+1,hi⟩ rfl))
 exact hb (cut _ (a (p-1) (by omega)) b hb' (h last))
theorem s42 {p q R:ℕ} (hp:0<p) (hpq:p≤q) (cop:p.Coprime q)
 (hR:1≤R) (A:FSet (Fin p→Fin (R^q)))
 (label:(Fin p→Fin (R^q))→u16→Fin (R^q))
 (hslot:∀ f∈A,∀ j:Fin p,label f (.inl j.val)=f j)
 (E:(Fin p→Fin (R^q))→FSet (Sym2 (Fin (R^q))))
 (hsub:∀ f∈A,E f⊆(u25 p q (range p)).image (Sym2.map (label f)))
 (hcard:∀ f∈A,(E f).card=q-1)
 (old:FSet (Sym2 (Fin (R^q)))) (U:FSet (Fin (R^q)))
 (hsupp:∀ x y,s(x,y)∈old→x∈U∧y∈U)
 (inner:(Fin p→Fin (R^q))→ℝ) (L H:ℝ) (hL:0≤L) (hH:0≤H)
 (touch:∀ f∈A,(∃ i,f i∈U)→inner f≤L)
 (fresh:∀ f∈A,(∀ i,f i∉U)→k57 (E f) old∧inner f≤H):
 ∑ f∈A,((R:ℝ)^p)⁻¹^(E f \ old).card*inner f ≤
  A.card*((R:ℝ)^p)⁻¹^(q-1)*H+(((R:ℝ)^p/R)*((U.card:ℝ)+1)^p)*L:=by
 classical
 let B:=A.filter (fun f=>∃ i,f i∈U)
 let a f:=((R:ℝ)^p)⁻¹^(E f \ old).card
 have sub:B⊆A:=filter_subset _ _
 have c:=s132 hp hpq cop hR B label (fun f hf=>hslot f (sub hf))
  E (fun f hf=>hsub f (sub hf)) (fun f hf=>hcard f (sub hf)) old U hsupp
  (fun f hf=>(k0.mp hf).2)
 have d:∑ f∈B,a f*inner f≤(((R:ℝ)^p/R)*((U.card:ℝ)+1)^p)*L:=calc
  _≤ ∑ f∈B,a f*L:=k4 fun f hf =>
   mulLeft (touch f (sub hf) (k0.mp hf).2) (by dsimp [a]; positivity)
  _≤_:=by rw [← sum_mul]; exact mulRight c hL
 have b:∑ f∈A \ B,a f*inner f≤A.card*((R:ℝ)^p)⁻¹^(q-1)*H:=calc
  _≤ ∑ _∈A \ B,((R:ℝ)^p)⁻¹^(q-1)*H:=by
   apply k4
   intro f hf
   obtain ⟨ha,hb⟩:=k5.mp hf
   obtain ⟨hd,hi⟩:=fresh f ha (fun i h=>hb (k0.mpr ⟨ha,i,h⟩))
   dsimp only [a]
   rw [sdiff_eq_self_of_disjoint hd,hcard f ha]
   exact mulLeft hi (by positivity)
  _≤_:=by
   rw [sum_const,nsmul_eq_mul,← k77]
   gcongr
   exact sdiff_subset
 rw [← sum_sdiff sub]
 exact k62 b d
end
section
open Finset MeasureTheory
end
section
open Finset
theorem u301 {p q R:ℕ} (hp:0<p) (hpq:p≤q)
 (cop:p.Coprime q) (hR:1≤R) (A:FSet (Fin p→Fin (R^q)))
 (label:(Fin p→Fin (R^q))→u16→Fin (R^q))
 (hslot:∀ f∈A,∀ j:Fin p,label f (.inl j.val)=f j)
 (E:(Fin p→Fin (R^q))→FSet (Sym2 (Fin (R^q))))
 (hsub:∀ f∈A,E f⊆(u25 p q (range p)).image (Sym2.map (label f)))
 (hcard:∀ f∈A,(E f).card=q) (old:FSet (Sym2 (Fin (R^q))))
 (hpay:∀ f∈A,¬ E f⊆old) (T:FSet (Fin (R^q)))
 (hit:∀ f∈A,∃ i,f i∈T):
 ∑ f∈A,((R:ℝ)^p)⁻¹ ^ (E f \ old).card ≤
  p*T.card/(R:ℝ)^q+(2*(old.card:ℝ)+1)^p/R:=by
 have a:=s39 hp hpq cop hR A label hslot E hsub hcard old hpay
 refine a.trans (k62 ?_ k72)
 have b:(A.card:ℝ)≤p*T.card*((R:ℝ)^q)^(p-1):=by
  exact_mod_cast s227 A T hit
 have c:0<(R:ℝ):=by exact_mod_cast hR
 calc
  _≤_:=mulRight b (by positivity)
  _=_:=by
   rw [k145,show ((R:ℝ)^p)^q=((R:ℝ)^q)^p by rw [← k59,← k59,k28 p q],
    show ((R:ℝ)^q)^p=((R:ℝ)^q)^(p-1)*(R:ℝ)^q by rw [← k61,subAdd hp]]
   field_simp
end
section
namespace Tower
open Finset
theorem s250 {k n m:ℕ} {g:Gadgets k} {G:SGraph (Fin n)}
 {a:Fin k→Fin n} (ha:k53 a) (hm:0< m) (cap:u177 g m G)
 (x:Fin m→Fin n) (w:{j:Fin m // 0< j.val}→Fin n)
 (A:Fin m→FSet (Fin n)) (rel:Fin n→Fin n→Prop)
 (dom:∀ y,inDom g G a y↔∃ j,y=x j)
 (markers:∀ y,inE g G a y↔∃ j,w j=y)
 (order:∀ i j,rel (x i) (w j)↔j.val≤ i)
 (keepMarkers:∀ i j,Rrel g G a (x i) (w j)↔rel (x i) (w j))
 (levels:∀ i,levelSet g G a (x i)=A i) (one:(A ⟨0,hm⟩).card=1)
 (representatives:∀ i j:Fin m,j.val=i.val+1→∀ S⊆A i,
  ∃! u,u∈A j∧∀ z∈A i,rel u z↔z∈S)
 (keepLevels:∀ i j:Fin m,j.val=i.val+1 →
  ∀ u∈A j,∀ z∈A i,Rrel g G a u z↔rel u z)
 (rep:∀ i,(A i).card≤zd (m-1)→s195 (Rrel g G a) (A i)):valid g G a:=by
 apply s249 ha hm cap x dom
  (s107 x w markers (fun i j=>(keepMarkers i j).trans (order i j)))
  ((k56 Finset.card (levels _)).trans one)
 · intro i j h
   apply s118
   rw [levels i,levels j]
   intro S hS
   obtain ⟨u,⟨hu,hs⟩,uniq⟩:=representatives i j h S hS
   refine ⟨u,⟨hu,fun z hz=>(keepLevels i j h u hu z hz).trans (hs z hz)⟩,?_⟩
   rintro v ⟨hv,ht⟩
   exact uniq v ⟨hv,fun z hz=>(keepLevels i j h v hv z hz).symm.trans (ht z hz)⟩
 · intro i
   rw [levels i]
   exact rep i
end Tower
end
section
namespace Tower
open Finset MeasureTheory
def u303 {k n:ℕ} (g:Gadgets k) (m:ℕ) (G:SGraph (Fin n)):Prop:=
 ∀ a,valid g G a→∀ x∈u140 g G a,(levelSet g G a x).card≤zd (m-2) →
  ∃ y,¬ named a y∧u92 g G a x y
theorem s163
 (est:∀ (p q:ℕ) (hp:2≤p) (hpq:p<q),p.Coprime q→∀ hα:0<(p:ℝ)/q,
  ∃ M:ℕ,∀ m≥M,
  let g:=pathGadgets (u154 p q hp hpq) (u155 p q hp hpq)
  let n:=scale q m
  let μ:=sparseRG n ((p:ℝ)/q) hα
  μ.real {G | ¬ u303 g m G}≤10*(n:ℝ)⁻¹ ∧
  μ.real {G | ¬ ∃ a,valid g G a}≤1/16):
 OMA.R_ShelahSpencerZeroOneLaw_zeroOne_rational_R1.H2:=by
 apply s165
 intro p q hp hpq cop hα
 let s:=u154 p q hp hpq
 let t:=u155 p q hp hpq
 let g:=pathGadgets s t
 have d:t≠s:=by
  intro eq
  have c:p-1=0:=k56 (fun (r:Root p q)=>r.1.val) eq
  omega
 obtain ⟨M,hest⟩:=est p q hp hpq cop hα
 obtain ⟨M₂,h₂⟩:=s71 (by omega:0<p) hpq cop hα s t d
 refine ⟨max 224 (max M M₂),fun m hm=>?_⟩
 let n:=scale q m
 let μ:=sparseRG n ((p:ℝ)/q) hα
 have:ProbMeas μ:=by dsimp [μ,sparseRG]; infer_instance
 let U:={G:SGraph (Fin n) | ¬ EventE2 g m G}
 let E:={G:SGraph (Fin n) | ¬ u303 g m G}
 let V:={G:SGraph (Fin n) | ¬ ∃ a,valid g G a}
 let b:={G:SGraph (Fin n) | s2 g m G}
 have f:bᶜ⊆(U∪E)∪V:=by
  classical
  intro G h
  by_cases u:EventE2 g m G
  · by_cases e:u303 g m G
    · exact k81 (fun v=>h ⟨u.1,u.2,e,v⟩)
    · exact k80 (k81 e)
  · exact k80 (k80 u)
 obtain ⟨he,hv⟩:=hest m (by omega)
 have hu:μ.real U≤4*(n:ℝ)⁻¹:=h₂ m (by omega)
 have c:μ.real bᶜ≤(4*(n:ℝ)⁻¹+10*(n:ℝ)⁻¹)+1/16:=
  (probMono (μ:=μ) f).trans ((probUnion _ _).trans
   (k62 ((probUnion _ _).trans (k62 hu he)) hv))
 have hn:224≤n:=(show 224≤ m by omega).trans (le_scale (q:=q) (by omega) (by omega))
 have i:(n:ℝ)⁻¹≤(224:ℝ)⁻¹:=inv_anti₀ (by norm_num) (by exact_mod_cast hn)
 rw [measureReal_compl (k123 _),
  show μ.real Set.univ=1 by simp [measureReal_def]] at c
 change 7/8≤μ.real b
 linarith
end Tower
end
section
open Finset
private theorem u305 (k:ℕ):∑ i∈range k,zd i≤zd k:=by
 induction k with
 | zero=> simp [zd]
 | succ k ih =>
   have a:=zd_pos k
   have hx:=ltTwoPow (n:=zd k - 1)
   have h:zd k≤2^(zd k-1):=by omega
   have he:zd (k+1)=2^(zd k-1)*2:=by
    change 2^(zd k)=_
    rw [← k61,subAdd a]
   rw [sum_range_succ,he]
   omega
theorem s29 {V:Type*} [k58 V] {m:ℕ} (hm:2≤ m)
 (X W:FSet V) (A:ℕ→FSet V) (hx:X.card≤ m) (hw:W.card≤ m)
 (lev:∀ i< m,(A i).card=zd i):
 (((range (m-1)).biUnion (fun i=>A (i+1) ×ˢ A i))∪(X ×ˢ W)).card ≤
  2*(zd (m-1))^2:=by
 let D:=zd (m-1)
 have c:m≤D:=u78 m hm
 have b:((range (m-1)).biUnion (fun i=>A (i+1) ×ˢ A i)).card≤D^2:=calc
  _≤ ∑ i∈range (m-1),(A (i+1) ×ˢ A i).card:=k7
  _≤ ∑ i∈range (m-1),D*zd i:=by
   apply k4
   intro i hi
   have h:=k9.mp hi
   rw [card_product,lev _ (by omega),lev _ (by omega)]
   exact natMulR _ (u77 (show i+1≤ m-1 by omega))
  _≤_:=by
   rw [← mul_sum,k73]
   exact natMulL _ (u305 _)
 have a:(X ×ˢ W).card≤D^2:=by
  rw [card_product,k73]
  exact natMul (hx.trans c) (hw.trans c)
 exact (k22 _ _).trans ((k94 b a).trans_eq (two_mul _).symm)
end
section
open Finset MeasureTheory
theorem s83 {n:ℕ} {ι:Type*} [k58 ι]
 (μ:Measure (SGraph (Fin n))) [IsFiniteMeasure μ]
 (atom:Set (SGraph (Fin n))) (A:FSet ι)
 (hit:SGraph (Fin n)→ι→Prop) (u:ℝ)
 (miss:∀ S⊆A,μ.real {G | G∈atom∧∀ v∈S,¬ hit G v} =
  μ.real atom*(1-u)^S.card) (I:ℕ):
 (2:ℝ)^(A.card-I)*μ.real {G | G∈atom∧(A.filter (hit G)).card≤I} ≤
  μ.real atom*(2-u)^A.card:=by
 classical
 let a (G:SGraph (Fin n)):=A.filter (fun v=>¬ hit G v)
 let b (G:SGraph (Fin n)) (S:FSet ι):=
  if G∈atom∧∀ v∈S,¬ hit G v then μ.real {G} else 0
 have c G (hg:G∈atom):
  (∑ S∈A.powerset,b G S)=(2:ℝ)^(a G).card*μ.real {G}:=by
  have d:A.powerset.filter (fun S=>∀ v∈S,¬ hit G v)=(a G).powerset:=by
   ext S
   simp only [a,k0,k133,subset_iff]
   grind
  simp only [b,hg,true_and,← sum_filter,d,sum_const,nsmul_eq_mul,k127,k27,
   k33]
 rw [← atoms μ (fun G=>G∈atom∧(A.filter (hit G)).card≤I),mul_sum]
 calc
  _≤ ∑ G,∑ S∈A.powerset,b G S:=by
   apply k4
   intro G _
   split_ifs with h
   · rw [c G h.1]
     apply mulRight _ probNonneg
     apply pow_le_pow_right₀ (by norm_num)
     have hc:=card_filter_add_card_filter_not (s:=A) (p:=hit G)
     change A.card-I≤(A.filter (fun v=>¬ hit G v)).card
     omega
   · simp only [mul_zero]
     exact k20 fun S _=>by dsimp [b]; split <;> positivity
  _ = ∑ S∈A.powerset,μ.real atom*(1-u)^S.card:=by
   rw [sum_comm]
   apply k132 rfl
   intro S hS
   rw [← miss S (k133.mp hS),← atoms]
   apply k132 rfl
   intro G _
   dsimp only [b]
   split_ifs <;> rfl
  _=_:=by
   rw [← mul_sum]
   congr 1
   simpa only [one_pow,k141,show 1-u+1=2-u by ring] using sum_pow_mul_eq_add_pow (1-u) (1:ℝ) A
theorem s82 {n:ℕ} {ι:Type*} [k58 ι]
 (μ:Measure (SGraph (Fin n))) [IsFiniteMeasure μ]
 (atom:Set (SGraph (Fin n))) (A:FSet ι)
 (hit:SGraph (Fin n)→ι→Prop) (u:ℝ) (hu:u≤1)
 (miss:∀ S⊆A,μ.real {G | G∈atom∧∀ v∈S,¬ hit G v} =
  μ.real atom*(1-u)^S.card) (I:ℕ) (small:(I:ℝ)≤u*A.card/2):
 μ.real {G | G∈atom∧(A.filter (hit G)).card≤I} ≤
  μ.real atom*k113 (-u*A.card/8):=by
 have a:=s83 μ atom A hit u miss I
 have g:=mulRight hu (castPos A.card:(0:ℝ)≤A.card)
 have hI:I≤A.card:=by
  exact_mod_cast (by linarith:(I:ℝ)≤A.card)
 have d:(2:ℝ)^(A.card-I)*(2:ℝ)^I=(2:ℝ)^A.card:=by
  rw [← k60,subAdd hI]
 have f:(2:ℝ)≤k113 (3/4):=
  (by norm_num:(2:ℝ)≤1+3/4+(3/4)^2/2).trans (Real.quadratic_le_exp_of_nonneg (by norm_num))
 have e:1-u/2≤k113 (-u/2):=by linarith only [Real.add_one_le_exp (-u/2)]
 have b:(2:ℝ)^I*(1-u/2)^A.card≤k113 (-u*A.card/8):=calc
  _≤(k113 (3/4))^I*(k113 (-u/2))^A.card:=by
   exact mul_le_mul (powLeft (by norm_num) f _) (powLeft (by linarith) e _)
    (k64 (by linarith) _) (by positivity)
  _=k113 (I*(3/4))*k113 (A.card*(-u/2)):=by rw [← Real.exp_nat_mul,← Real.exp_nat_mul]
  _≤_:=by rw [← Real.exp_add,Real.exp_le_exp]; nlinarith only [small]
 let c:={G | G∈atom∧(A.filter (hit G)).card≤I}
 have h:(2:ℝ)^A.card*μ.real c≤(2:ℝ)^A.card*(μ.real atom*((2:ℝ)^I*(1-u/2)^A.card)):=calc
  _=(2:ℝ)^I*((2:ℝ)^(A.card-I)*μ.real c):=by rw [← d]; ring
  _≤(2:ℝ)^I*(μ.real atom*(2-u)^A.card):=mulLeft a (by positivity)
  _=_:=by rw [show 2-u=2*(1-u/2) by ring,k137]; ring
 exact (le_of_mul_le_mul_left h (by positivity)).trans
  (mulLeft b probNonneg)
theorem s160 {n I:ℕ} {ι:Type*} [k58 ι] (t:UnitI)
 (A N:FSet (Fin n)) (J:FSet ι) (W:ι→FSet (Fin n))
 (onEdges off:FSet (Sym2 (Fin n))) (hd:k57 off onEdges)
 (h0:∀ e∈off,¬ e.IsDiag) (h1:∀ e∈onEdges,¬ e.IsDiag)
 (hAN:k57 A N) (hAW:∀ j∈J,k57 A (W j))
 (hWN:∀ j∈J,k57 (W j) N) (hWW:k87 (J:Set ι) W)
 (hfree:∀ v∈A,∀ w∈N∪J.biUnion W,s(v,w)∉off∧s(v,w)∉onEdges):
 let atom:={G:SGraph (Fin n) |
  (onEdges:Set _)⊆G.edgeSet∧∀ e∈off,e∉G.edgeSet}
 let hit (G:SGraph (Fin n)) v:=
  (∀ w∈N,¬ G.Adj v w)∧∀ j∈J,∃ w∈W j,G.Adj v w
 let u:=((1-(t:ℝ))^N.card) * ∏ j∈J,(1-(1-(t:ℝ))^(W j).card)
 let μ:=k78 (Fin n) t
 (I:ℝ)≤u*A.card/2 →
 μ.real {G | G∈atom∧(@Finset.filter _ (hit G) (fun v=>Classical.propDecidable (hit G v)) A).card≤I} ≤
  μ.real atom*k113 (-u*A.card/8):=by
 classical
 intro atom hit u μ small
 apply s82 μ atom A hit u ?_ ?_ I small
 · have hz:=t.property.1
   have ho:=t.property.2
   have a j:0≤1-(1-(t:ℝ))^(W j).card:=
    k134.mpr (k144 (by linarith) (by linarith))
   exact mul_le_one₀ (k144 (by linarith) (by linarith)) (prod_nonneg fun j _=>a j)
    (prod_le_one (fun j _=>a j) (fun j _=>by
     have h:=k64 (k134.mpr ho) (W j).card
     linarith))
 · intro S hS
   have h:=s148 t S N J W onEdges off hd h0 h1 (hAN.mono_left hS)
    (fun j hj=>(hAW j hj).mono_left hS) hWN hWW (fun v hv=>hfree v (hS hv))
   rw [show μ.real atom=_ from s153 t off onEdges hd h0 h1]
   exact h
set_option maxHeartbeats 2000000 in
theorem s44 {p q R:ℕ} (hp:0<p) (hpq:p≤q)
 (cop:p.Coprime q) (hR:1≤R) (hα:0<(p:ℝ)/q)
 (s first last:Root p q) (hfirst:first.1.val=0) (hlast:last.1.val=p-1)
 (a:Root p q→Fin (R^q)) (b:Fin (R^q)) (hb:b∉k46 a)
 (c:Fin (R^q)→Root p q→Fin (R^q)) (start:∀ z,c z first=z)
 (stop:∀ z,c z last=b) (V T:FSet (Fin (R^q))) (r K:ℕ):
 let A:=(Fintype.piFinset (fun _:Fin p=>V)).filter
  (fun f=>k53 (k50 a f))
 let B:=fun f:Fin p→Fin (R^q)=>univ.filter (fun g:Fin p→Fin (R^q) =>
  k53 (k50 (c (f s.1)) g)∧(∀ j,g j∉k46 a)∧∃ j,g j∈T)
 let base:=fun f=>((u25 p q (range p)).image (Sym2.map (u161 (a s) a f))).erase s(f s.1,a s)
 let rel:=fun (f g:Fin p→Fin (R^q))=>(u25 p q (range p)).image (Sym2.map (u161 b (c (f s.1)) g))
 let I:=(f:A) × ↥(B f.val)
 let E:=fun i:I=>base i.1.val∪rel i.1.val i.2.val
 let H:=(4*(r:ℝ)*q+2*q+3)^p
 let t:=((R:ℝ)^p)⁻¹
 (K:ℝ)^r*(sparseRG (R^q) ((p:ℝ)/q) hα).real
  {G | K≤(univ.filter (fun i:I=>(E i:Set _)⊆G.edgeSet)).card} ≤
  ((V.card:ℝ)^p*t^(q-1)*(p*T.card/(R:ℝ)^q+H/R)+((R:ℝ)^p/R)*H*H)^r:=by
 classical
 intro A B base rel I E H t
 let F:=s102 hp hpq s a
 have ha f (hf:f∈A):f∈F.paths:=k0.mpr ⟨k2 _,(k0.mp hf).2⟩
 have w f (hf:f∈A):base f⊆u52 (s208 a f (k0.mp hf).2) (fun _=>0):=by
  rw [s209 hp hpq (a s)]
  exact erase_subset _ _
 have rr f g (hg:g∈B f):rel f g =
  u52 (s208 (c (f s.1)) g (k0.mp hg).2.1) (fun _=>0):=
  (s209 hp hpq b _ _ _).symm
 have cs f (hf:f∈A):(base f).card=q-1:=F.card f (ha f hf)
 have cr f g (hg:g∈B f):(rel f g).card=q:=by rw [rr f g hg,u53 hp hpq]
 let u:=sparseP (R^q) ((p:ℝ)/q) hα
 have hu:(u:ℝ)=t:=s212 _ _ _ (hp.trans_le hpq) _
 have hr:0<(R:ℝ):=by exact_mod_cast hR
 have ht:0≤t:=by dsimp [t]; positivity
 have nn (i:I) (e) (he:e∈E i):¬ e.IsDiag:=by
  rcases k16.mp he with h | h
  · exact s145 _ _ (w _ i.1.property h)
  · exact s145 _ _ ((rr _ _ i.2.property) ▸ h)
 apply s202 u E nn r K (by dsimp [H]; positivity)
 intro j hj hist
 let n:=univ.biUnion (fun k=>E (hist k))
 let U:=insert b (n.biUnion Sym2.toFinset)
 have hs x y (he:s(x,y)∈n):x∈U∧y∈U:=by
  constructor <;> apply mem_insert_of_mem <;> exact k8.mpr ⟨_,he,by simp [Sym2.toFinset_mk_eq]⟩
 have os:n.card≤2*r*q:=calc
  _≤ ∑ k:Fin j,(E (hist k)).card:=k7
  _≤ ∑ _k:Fin j,(q+q):=k4 fun k _ =>
   (k22 _ _).trans (by rw [cs _ (hist k).1.property,cr _ _ (hist k).2.property]; omega)
  _≤_:=by simp; nlinarith
 have os':n.card≤2*(r*q):=by simpa only [k29] using os
 have us:U.card≤2*n.card+1:=(card_insert_le _ _).trans (Nat.add_le_add_right (calc
  _≤ ∑ e∈n,e.toFinset.card:=k7
  _≤ ∑ _∈n,2:=k4 fun e _=>by rw [Sym2.card_toFinset]; split <;> decide
  _=_:=by simp [k28]) _)
 have ub:((U.card:ℝ)+1)^p≤H:=by
  apply powLeft (by positivity)
  exact_mod_cast (by rw [k29 4]; omega:U.card+1≤4*r*q+2*q+3)
 have ob f (hf:f∈A):(2*((n∪base f).card:ℝ)+1)^p≤H:=by
  have h:=k22 n (base f)
  rw [cs f hf] at h
  apply powLeft (by positivity)
  exact_mod_cast (by rw [k29 4]; omega:2*(n∪base f).card+1≤4*r*q+2*q+3)
 let v f:=∑ g∈B f,t^(rel f g \ (n∪base f)).card
 have slot (f g:Fin p→Fin (R^q)) (i:Fin p):u161 b (c (f s.1)) g (.inl i.val)=g i:=by simp [u161,i.isLt]
 have M f (hf:f∈A):v f≤H:=
  (s36 hp hpq hR (B f) (u161 b (c (f s.1)))
   (fun g _ i=> slot f g i) _ (cr f)).trans (ob f hf)
 have C f (hf:f∈A) (free:∀ i,f i∉U):
  k57 (base f) n∧v f≤p*T.card/(R:ℝ)^q+H/R:=by
  constructor
  · apply k25.mpr
    intro e he ho
    obtain ⟨d,hd,eq⟩:=k124.mp (w f hf he)
    rcases (s112 _ _).mp hd with ⟨l,rfl⟩ | ⟨i,k,hik,rfl⟩
    · change s(f l.1,a l)=e at eq
      rw [← eq] at ho
      exact free l.1 (hs _ _ ho).1
    · change s(f k,f i)=e at eq
      rw [← eq] at ho
      exact free k (hs _ _ ho).1
  · apply (u301 hp hpq cop hR (B f) (u161 b (c (f s.1)))
      (fun g _ i=> slot f g i) (rel f) (fun _ _=>Subset.rfl)
      (cr f) (n∪base f) ?_ T (fun g hg=>(k0.mp hg).2.2.2)).trans
      (k62 k72 (div_le_div_of_nonneg_right (ob f hf) hr.le))
    intro g hg
    let o:=k46 f
    have hi:b∉o:=by rintro ⟨i,eq⟩; exact free i (eq ▸ mem_insert_self _ _)
    have D x (hx:x∈o) y (hy:y∉k46 a) (he:s(x,y)∈n∪base f):y∈o:=by
     obtain ⟨i,rfl⟩:=hx
     rcases k16.mp he with h | h
     · exact k115 (free i (hs _ _ h).1)
     · rcases k16.mp (F.supp f (ha f hf) _ _ h).2 with h | h
       · obtain ⟨l,_,eq⟩:=k1.mp h
         exact ⟨l,eq⟩
       · obtain ⟨l,_,eq⟩:=k1.mp (show y∈univ.image a from h)
         exact k115 (hy ⟨l,eq⟩)
    apply s43 hp g (f s.1) b o (k46 a) n (base f) (rel f g)
     ⟨_,rfl⟩ hi hb (k0.mp hg).2.2.1 D
    · rw [rr f g hg,show (⟨0,hp⟩:Fin p)=first.1 from k84 hfirst.symm,Sym2.eq_swap]
      refine k124.mpr ⟨_,(s112 _ _).mpr (k80 ⟨first,rfl⟩),?_⟩
      change s(g first.1,c (f s.1) first)=_
      rw [start]
    · rw [rr f g hg,show (⟨p-1,by omega⟩:Fin p)=last.1 from k84 hlast.symm]
      refine k124.mpr ⟨_,(s112 _ _).mpr (k80 ⟨last,rfl⟩),?_⟩
      change s(g last.1,c (f s.1) last)=_
      rw [stop]
    · intro i k hik
      rw [rr f g hg,Sym2.eq_swap]
      exact k124.mpr ⟨_,(s112 _ _).mpr (k81 ⟨i,k,hik,rfl⟩),rfl⟩
 have L:=s42 hp hpq cop hR A F.label (fun f hf=>F.slot f (ha f hf)) base
  (fun f hf=>(F.sub f (ha f hf)).trans (image_mono _ (erase_subset _ _))) cs n U hs
  v H (p*T.card/(R:ℝ)^q+H/R) (by dsimp [H]; positivity) (by dsimp [H]; positivity)
  (fun f hf _=>M f hf) C
 have ac:A.card≤V.card^p:=(card_filter_le _ _).trans_eq (by simp [Fintype.card_piFinset])
 change (∑ i:I,(u:ℝ)^(E i \ n).card)≤_
 rw [hu,Fintype.sum_sigma]
 calc
  _ = ∑ f∈A,t^(base f \ n).card*v f:=by
   rw [← sum_coe_sort A (fun f=>t^(base f \ n).card*v f)]
   apply k132 rfl
   intro f _
   change (∑ g:B f.val,t^((base f.val∪rel f.val g.val) \ n).card) =
    t^(base f.val \ n).card * ∑ g∈B f.val,t^(rel f.val g \ (n∪base f.val)).card
   rw [sum_coe_sort (B f.val) (fun g=>t^((base f.val∪rel f.val g) \ n).card),mul_sum]
   apply k132 rfl
   intro g _
   have h:base f \ n⊆(base f∪rel f g) \ n:=by grind
   have J:((base f∪rel f g) \ n) \ (base f \ n)=rel f g \ (n∪base f):=by ext; simp; tauto
   rw [← k60,k135,← J,card_sdiff_add_card_eq_card h]
  _≤_:=L.trans (by
   have ar:(A.card:ℝ)≤(V.card:ℝ)^p:=by exact_mod_cast ac
   dsimp only [t]
   gcongr)
theorem s41 {p q R:ℕ} (hp:0<p) (hpq:p≤q)
 (cop:p.Coprime q) (hR:1≤R) (hα:0<(p:ℝ)/q)
 (s first last:Root p q) (hfirst:first.1.val=0) (hlast:last.1.val=p-1)
 (a:Root p q→Fin (R^q)) (ha:k53 a) (b:Fin (R^q)) (hb:b∉k46 a)
 (c:Fin (R^q)→Root p q→Fin (R^q)) (start:∀ z,c z first=z)
 (stop:∀ z,c z last=b) (blocked:Set (Fin (R^q))) (incl:k46 a⊆blocked)
 (V T:FSet (Fin (R^q))) (r K:ℕ):
 let lost (G:SGraph (Fin (R^q))):=((endpointSet G ((V:Set _) \ {a s}) s
  (fun j=>a j.val)).toFinset).filter (fun z=>pathInside G blockedᶜ (c z) ∧
   ¬ pathInside G (blockedᶜ \ (T:Set _)) (c z))
 let H:=(4*(r:ℝ)*q+2*q+3)^p
 let t:=((R:ℝ)^p)⁻¹
 (K:ℝ)^r*(sparseRG (R^q) ((p:ℝ)/q) hα).real
  {G | K≤(lost G).card} ≤
  ((V.card:ℝ)^p*t^(q-1)*(p*T.card/(R:ℝ)^q+H/R)+((R:ℝ)^p/R)*H*H)^r:=by
 classical
 intro lost H t
 let A:=(Fintype.piFinset (fun _:Fin p=>V)).filter
  (fun f=>k53 (k50 a f))
 let B:=fun f:Fin p→Fin (R^q)=>univ.filter (fun g:Fin p→Fin (R^q) =>
  k53 (k50 (c (f s.1)) g)∧(∀ j,g j∉k46 a)∧∃ j,g j∈T)
 let h:=fun f=>((u25 p q (range p)).image (Sym2.map (u161 (a s) a f))).erase s(f s.1,a s)
 let w:=fun (f g:Fin p→Fin (R^q))=>(u25 p q (range p)).image (Sym2.map (u161 b (c (f s.1)) g))
 let I:=(f:A) × ↥(B f.val)
 let E:=fun i:I=>h i.1.val∪w i.1.val i.2.val
 have k:=s44 hp hpq cop hR hα s first last hfirst hlast
  a b hb c start stop V T r K
 refine k68 ?_ k
 apply mulLeft _ (by positivity)
 let μ:=sparseRG (R^q) ((p:ℝ)/q) hα
 have:ProbMeas μ:=by dsimp [μ,sparseRG]; infer_instance
 apply probMono (μ:=μ) _ (measFinite _ _)
 intro G hG
 let d:=univ.filter (fun i:I=>(E i:Set _)⊆G.edgeSet)
 have o:lost G⊆d.image (fun i=>i.1.val s.1):=by
  intro z hz
  obtain ⟨hbase,⟨g,inj,clean,attachR,pathR⟩,habs⟩:=k0.mp hz
  obtain ⟨f,hz,allowed,fi,sep,att,path⟩:=k47.mp hbase
  obtain ⟨legal,eb⟩:=s104 hp hpq s a ha G f (fun i=>(allowed i).2) fi sep att path
  have hf:f∈A:=k0.mpr ⟨Fintype.mem_piFinset.mpr (fun i=>(allowed i).1),(k0.mp legal).2⟩
  have n:∃ i,g i∈T:=by
   by_contra! hn
   exact habs ⟨g,inj,fun i=>⟨clean i,hn i⟩,attachR,pathR⟩
  subst z
  have hg:g∈B f:=k0.mpr ⟨k2 _,inj,fun j hj=>clean j (incl hj),n⟩
  let u:I:=⟨⟨f,hf⟩,⟨g,hg⟩⟩
  refine k1.mpr ⟨u,k0.mpr ⟨k2 _,?_⟩,rfl⟩
  intro e he
  rcases k16.mp he with he | he
  · exact eb he
  · change e∈(u25 p q (range p)).image (Sym2.map (u161 b (c (f s.1)) g)) at he
    rw [← s209 hp hpq b _ _ inj] at he
    apply ((s146 _ _ G).2 ?_) he
    refine ⟨attachR,fun i j hij=>?_⟩
    have v:(⟨i.val+1,by omega⟩:Fin p)=j:=k84 hij.symm
    change G.Adj (g i) (g j)
    simpa only [v] using pathR ⟨i.val,by omega⟩
 exact hG.trans ((k3 o).trans k11)
end
section
theorem s223 {p q r:ℕ} (hq:1≤q)
 {R K L v w H τ prob:ℝ} (hR:0<R) (hK:1≤K) (hL:0<L)
 (hv:0≤ v) (hw:0≤w) (hh:1≤H)
 (vsmall:v*K≤R^q) (wsmall:w*K≤2*R^q)
 (room:H^2*K^(p+1)≤R) (threshold:R^p≤τ*K^p*L)
 (moment:τ^r*prob ≤
  (v^p*(R^p)⁻¹^(q-1)*(p*w/R^q+H/R)+(R^p/R)*H*H)^r):
 prob≤(((2*p+2)*L)/K)^r:=by
 have kp:0<K:=by linarith
 have k1:1≤K^p:=one_le_pow₀ hK
 have hs:H*K≤R:=calc
  _≤H^2*(K^p*K):=by
   rw [sq]
   gcongr <;> nlinarith
  _≤_:=by simpa [k61] using room
 have g:(R^q)^p*(R^p)⁻¹^(q-1)=R^p:=u14 hR p q hq
 have hc:(v^p*(R^p)⁻¹^(q-1))*K^p≤R^p:=calc
  _=(v*K)^p*(R^p)⁻¹^(q-1):=by rw [k137]; ring
  _≤_:=(mulRight (powLeft (by positivity) vsmall p) (by positivity)).trans_eq g
 have hr:(p*w/R^q+H/R)*K≤2*p+1:=by
  have a:w*K/R^q≤2:=(k146 (k66 hR _)).2 wsmall
  have b:H*K/R≤1:=(div_le_one hR).2 hs
  have c:=mulLeft a (castPos p:(0:ℝ)≤p)
  calc
   _=(p:ℝ)*(w*K/R^q)+H*K/R:=by ring
   _≤(p:ℝ)*2+1:=k62 c b
   _=_:=by ring
 let d:=v^p*(R^p)⁻¹^(q-1)*(p*w/R^q+H/R)+(R^p/R)*H*H
 have e:((R^p/R)*H*H)*(K^p*K)≤R^p:=calc
  _=R^p*(H^2*K^(p+1)/R):=by rw [k61]; ring
  _≤_:=(mulLeft ((div_le_one hR).2 room) (k64 hR.le _)).trans_eq (k141 _)
 have f:d*(K^p*K)≤R^p*(2*p+2):=by
  have k:0≤H:=by linarith
  have h:=mul_le_mul hc hr (by positivity) (k64 hR.le _)
  dsimp [d]
  linarith only [h,e]
 have i:0<τ:=by
  by_contra! h
  have h0:=mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg h (k64 kp.le p)) hL.le
  linarith only [threshold,h0,k66 hR p]
 have j:d≤τ*(((2*p+2)*L)/K):=by
  apply (mul_le_mul_iff_left₀ (show 0<K^p*K by positivity)).mp
  calc
   _≤R^p*(2*p+2):=f
   _≤(τ*K^p*L)*(2*p+2):=mulRight threshold (by positivity)
   _=_:=by field_simp
 have hH:0≤H:=by linarith
 have le:=moment.trans (powLeft (by dsimp [d]; positivity:0≤d) j r)
 rw [k137] at le
 exact le_of_mul_le_mul_left le (k66 i r)
end
section
open Finset MeasureTheory
theorem s229 {p q:ℕ} (hp:0<p) (hpq:p≤q) (cop:p.Coprime q)
 (hα:0<(p:ℝ)/q) (s:Root p q):∃ M:ℕ,∀ m≥M,
 let S:=2^(4*zd (m-1)^10)
 let R:=2^(8*zd (m-1)^10)
 let n:=R^q
 (sparseRG n ((p:ℝ)/q) hα).real
  {G | ∃ a:Root p q→Fin n,k53 a∧∃ b:Fin n,
   S*R^(p-1)≤(s228 G s a {b}).toFinset.card}≤(n:ℝ)⁻¹:=by
 classical
 let k:=fcard (Root p q)
 let r:=2*q*(k+1)+2*q+1
 let C:=(2*r*q+2)^p
 refine ⟨max 2 (C^r),fun m hm=>?_⟩
 let D:=zd (m-1)
 let S:=2^(4*D^10)
 let R:=2^(8*D^10)
 let n:=R^q
 let K:=S*R^(p-1)
 have ds:m≤D:=u78 m (by omega)
 have hD:D≤D^10:=lePow (by decide) D
 have hC:C^r≤S:=(show C^r≤4*D^10 by omega).trans ltTwoPow.le
 have hS:0<(S:ℝ):=by dsimp [S]; positivity
 have hR:0<R:=by dsimp [R]; positivity
 have hr:0<(R:ℝ):=by exact_mod_cast hR
 have j:R=S^2:=by dsimp [R,S]; rw [← k59]; congr 1; ring
 let μ:=sparseRG n ((p:ℝ)/q) hα
 let d (ab:(Root p q→Fin n) × Fin n):={G:SGraph (Fin n) |
  k53 ab.1∧K≤(s228 G s ab.1 {ab.2}).toFinset.card}
 have g (ab):μ.real (d ab)≤(C:ℝ)^r/(S:ℝ)^r:=by
  by_cases ha:k53 ab.1
  · have f:=s230 hp hpq cop hR hα s ab.1 ha {ab.2} r K
    have hh:(R:ℝ)^p/R=(R:ℝ)^(p-1):=by
     conv_lhs=>lhs; rw [← subAdd (show 1≤p by omega),k61]
     field_simp
    have cc:(C:ℝ)=(2*(r:ℝ)*q+1+1)^p:=by push_cast [C]; ring
    rw [hh,card_singleton,Nat.cast_one,← cc,show (K:ℝ)=(S:ℝ)*(R:ℝ)^(p-1) by simp [K],
     k137,k137] at f
    apply (k147 (k66 hS r)).mpr
    apply (mul_le_mul_iff_right₀ (k66 (k66 hr (p-1)) r)).mp
    simp only [d,ha,true_and]
    have e (x y z c:ℝ) (h:x*y*z≤y*c):y*(z*x)≤y*c:=by linarith only [h]
    exact e _ _ _ _ f
  · have he:d ab = ∅:=Set.eq_empty_iff_forall_notMem.mpr (fun G hg=>ha hg.1)
    rw [he,measureReal_empty]
    positivity
 have i:{G | ∃ a:Root p q→Fin n,k53 a∧∃ b:Fin n,
  K≤(s228 G s a {b}).toFinset.card} = ⋃ ab∈univ,d ab:=by
  ext; simp [d]
 change μ.real _≤(n:ℝ)⁻¹
 rw [i]
 calc
  _≤ ∑ ab,μ.real (d ab):=probUnionFin _ _
  _≤ ∑ _ab:(Root p q→Fin n) × Fin n,(C:ℝ)^r/(S:ℝ)^r:=k4 fun ab _=>g ab
  _=(n:ℝ)^(k+1)*((C:ℝ)^r/(S:ℝ)^r):=by simp [k61,k]
  _≤(n:ℝ)^(k+1)*((S:ℝ)/(S:ℝ)^r):=by gcongr; exact_mod_cast hC
  _=_:=by
   have hn:(n:ℝ)=(S:ℝ)^(2*q):=by simp [n,j,k59]
   rw [hn,show r=2*q*(k+1)+2*q+1 by rfl,k61 (S:ℝ) (2*q*(k+1)+2*q),k60,← k59]
   field_simp
   rw [← k59,← k60]
   congr 1
   ring
theorem s140 {V:Type} {ι:Type*} {p q:ℕ} (old:SGraph V)
 (U:Set V) (color:V→ι) (first last:Root p q) (hf:first.1.val=0)
 (a:Root p q→V)
 (sep:color (a first)≠color (a last))
 (edge:∀ x∈insert (a first) (insert (a last) U),
  ∀ y∈insert (a first) (insert (a last) U),old.Adj x y→color x=color y):
 ¬ pathInside old U a:=by
 rintro ⟨w,_,hw,att,path⟩
 have b i:w i∈insert (a first) (insert (a last) U):=k81 (k81 (hw i))
 have c (i:ℕ) (hi:i<p):color (w first.1)=color (w ⟨i,hi⟩):=by
  induction i with
  | zero=>rw [show first.1=⟨0,hi⟩ from k84 hf]
  | succ i ih =>
    exact (ih (by omega)).trans (edge _ (b _) _ (b _) (path ⟨i,by omega⟩))
 exact sep (((edge _ (b _) _ (k80 rfl) (att first)).symm.trans
  (c last.1.val last.1.isLt)).trans (edge _ (b _) _ (k81 (k80 rfl)) (att last)))
set_option maxHeartbeats 1000000 in
theorem s199 {n I:ℕ} {ι:Type*} [k58 ι]
 (t:UnitI) (revealed:FSet (Sym2 (Fin n)))
 (nonloop:∀ e∈revealed,¬ e.IsDiag) (J:FSet ι)
 (A N:SGraph (Fin n)→FSet (Fin n))
 (W:SGraph (Fin n)→ι→FSet (Fin n))
 (dep:∀ G H:SGraph (Fin n),(∀ e∈revealed,e∈G.edgeSet↔e∈H.edgeSet) →
  A G=A H∧N G=N H∧∀ j∈J,W G j=W H j)
 (ε:ℝ) (hε:0≤ε):
 let u (G:SGraph (Fin n)):=(1-(t:ℝ))^(N G).card *
  ∏ j∈J,(1-(1-(t:ℝ))^(W G j).card)
 let hits (G:SGraph (Fin n)):=(A G).filter fun v =>
  (∀ w∈N G,¬ G.Adj v w)∧∀ j∈J,∃ w∈W G j,G.Adj v w
 (k78 (Fin n) t).real {G |
  k57 (A G) (N G)∧(∀ j∈J,k57 (A G) (W G j)∧k57 (W G j) (N G)) ∧
  k87 (J:Set ι) (W G) ∧
  (∀ v∈A G,∀ w∈N G∪J.biUnion (W G),s(v,w)∉revealed) ∧
  (I:ℝ)≤u G*(A G).card/2∧k113 (-u G*(A G).card/8)≤ε ∧
  (hits G).card≤I}≤ε:=by
 classical
 intro u hits
 let μ:=k78 (Fin n) t
 set event:={G:SGraph (Fin n) | _}
 apply s79 t revealed
 intro on hon atom
 by_cases hn:(atom∩event).Nonempty
 · obtain ⟨G,hG,hAN,hj,hWW,free,small,budget,_⟩:=hn
   have a:=s160 (I:=I) t (A G) (N G) J (W G) on (revealed \ on)
    sdiff_disjoint (fun e he=>nonloop e (k5.mp he).1) (fun e he=>nonloop e (hon he))
    hAN (fun j h=>(hj j h).1) (fun j h=>(hj j h).2) hWW (by
     intro v hv w hw
     exact ⟨fun he=>free v hv w hw (k5.mp he).1,fun he=>free v hv w hw (hon he)⟩) small
   refine (probMono (μ:=μ) ?_ (measFinite _ _)).trans
    (a.trans (mulLeft budget probNonneg))
   rintro H ⟨hH,_,_,_,_,_,_,hcount⟩
   obtain ⟨ea,en,ew⟩:=dep G H (by
    intro e he
    by_cases h:e∈on
    · exact iff_of_true (hG.1 h) (hH.1 h)
    · exact iff_of_false (hG.2 _ (k5.mpr ⟨he,h⟩)) (hH.2 _ (k5.mpr ⟨he,h⟩)))
   refine ⟨hH,?_⟩
   rw [ea,en]
   dsimp only [hits] at hcount
   convert hcount using 2
   ext v
   simp only [k0]
   apply and_congr_right
   intro _
   apply and_congr_right
   intro _
   exact forall_congr' fun j=>forall_congr' fun hj=>by rw [ew j hj]
 · rw [Set.not_nonempty_iff_eq_empty.mp hn,measureReal_empty]
   exact k67 probNonneg hε
end
section
open Finset
theorem s115 {V ι:Type*} [k58 V] [Fintype ι]
 (A:FSet V) (label:V→ι) (C:ι→FSet V)
 (sub:∀ i,C i⊆A) (correct:∀ i v,v∈C i→label v=i):
 ∃ F⊆A.powersetCard (fcard ι),F.card = ∏ i,(C i).card ∧
  ∀ B∈F,∀ i,∃! v,v∈B∧label v=i:=by
 classical
 let d:=(i:ι)→↥(C i)
 let a (f:d):=univ.image fun i=>(f i).val
 have b (f:d) i:label (f i).val=i:=correct _ _ (f i).property
 have c (f:d) (i:ι) (v:V) (hv:v∈a f) (hi:label v=i):
  v=(f i).val:=by
  obtain ⟨j,_,rfl⟩:=k1.mp hv
  exact k56 (fun t=>(f t).val) ((b f j).symm.trans hi)
 have e:k53 a:=by
  intro f g eqn
  funext i
  apply k116
  exact c g i _ (eqn ▸ k6 _ (k2 i)) (b f i)
 refine ⟨univ.image a,?_,?_,?_⟩
 · rintro B hB
   obtain ⟨f,_,rfl⟩:=k1.mp hB
   apply k19.mpr
   constructor
   · intro v hv
     obtain ⟨i,_,rfl⟩:=k1.mp hv
     exact sub i (f i).property
   · exact (k18 _ (fun i j eqn =>
       (b f i).symm.trans ((k56 label eqn).trans (b f j)))).trans k10
 · rw [k18 _ e,k10]
   simp [d,Fintype.card_pi]
 · intro B hB i
   obtain ⟨f,_,rfl⟩:=k1.mp hB
   exact ⟨(f i).val,⟨k6 _ (k2 i),b f i⟩,
    fun v hv=>c f i v hv.1 hv.2⟩
end
section
open Finset MeasureTheory
set_option maxHeartbeats 1000000 in
theorem s19 {n p q I:ℕ} {ι:Type*} [k58 ι]
 (t:UnitI) (P Q V:FSet (Fin n)) (pq:k57 P Q) (vq:k57 V Q)
 (s r:Root p q) (a:s4 s→Fin n) (ha:∀ j,a j∉Q)
 (B S:FSet ι) (hS:S⊆B) (b:ι→s4 r→Fin n)
 (hb:∀ i∈B,∀ j,b i j∉P) (ε:ℝ) (hε:0≤ε):
 let A (G:SGraph (Fin n)):=(endpointSet G V s a).toFinset∩P
 let W (G:SGraph (Fin n)) i:=(endpointSet G Q r (b i)).toFinset
 let N G:=(B \ S).biUnion (W G)
 let u G:=(1-(t:ℝ))^(N G).card *
  ∏ i∈S,(1-(1-(t:ℝ))^(s156 B (W G) i).card)
 (k78 (Fin n) t).real {G |
  (I:ℝ)≤u G*(A G).card/2∧k113 (-u G*(A G).card/8)≤ε ∧
  ((A G).filter (fun v=>∀ i∈B,(∃ w∈W G i,G.Adj v w)↔i∈S)).card≤I}≤ε:=by
 classical
 intro A W N u
 let g:=univ.filter (fun e:Sym2 (Fin n)=>¬ e.IsDiag ∧
  ∀ v∈P,∀ w∈Q,e≠s(v,w))
 have f (G:SGraph (Fin n)) i:W G i⊆Q:=by
  intro z hz
  obtain ⟨w,ho,hw,_⟩:=k47.mp hz
  exact ho ▸ hw r.1
 have o (G):N G⊆Q:=biUnion_subset.mpr fun i _=>f G i
 have C (G) i:s156 B (W G) i⊆Q:=sdiff_subset.trans (f G i)
 have k:=s199 (I:=I) t g (fun _ h=>(k0.mp h).2.1)
  S A N (fun G=> s156 B (W G)) (by
   intro G H agree
   have c (X:FSet (Fin n)) (side:X=P∨X=Q) (x) (hx:x∉X) (y) (hy:y∉X):
    G.Adj x y↔H.Adj x y:=by
    by_cases eqn:x=y
    · subst y; simp
    apply agree s(x,y) (k0.mpr ⟨k2 _,by simp [eqn],?_⟩)
    intro v hv w hw eqn
    rcases side with rfl | rfl <;> rcases Sym2.eq_iff.mp eqn with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> contradiction
   have d:=s55 G H (V:Set _) (Q:Set _) s a ha (c Q (k81 rfl))
   have F:(V:Set (Fin n)) \ (Q:Set (Fin n))=(V:Set (Fin n)):=
    sdiff_eq_left.mpr (show k57 (V:Set (Fin n)) (Q:Set (Fin n)) from Finset.disjoint_coe.mpr vq)
   rw [F] at d
   have D i (hi:i∈B):W G i=W H i:=by
    have h:=s55 G H (Q:Set _) (P:Set _) r (b i) (hb i hi) (c P (k80 rfl))
    rw [sdiff_eq_left.mpr (show k57 (Q:Set (Fin n)) (P:Set (Fin n)) from Finset.disjoint_coe.mpr pq.symm)] at h
    exact k56 (fun T:Set (Fin n)=>T.toFinset) h
   refine ⟨by simp only [A,d],biUnion_congr rfl (fun i hi=>D i (k5.mp hi).1),?_⟩
   intro i hi
   unfold s156
   rw [D i (hS hi),biUnion_congr rfl (fun j hj=>D j (k17.mp hj).2)] ) ε hε
 refine (probMono (μ:=k78 (Fin n) t) ?_ (measFinite _ _)).trans k
 rintro G ⟨small,budget,count⟩
 have ap:A G⊆P:=inter_subset_right
 have E:=s158 B S hS (W G)
 refine ⟨pq.mono ap (o G),fun i hi=>⟨pq.mono ap (C G i),E.2 i hi⟩,E.1,?_,small,budget,?_⟩
 · intro v hv w hw hr
   exact (k0.mp hr).2.2 v (ap hv) w
    ((union_subset (o G) (biUnion_subset.mpr fun j _=>C G j)) hw) rfl
 · refine (k3 ?_).trans count
   intro v hv
   obtain ⟨ha,hneg,hpos⟩:=k0.mp hv
   exact k0.mpr ⟨ha,s161 B S (W G) G.Adj
    (fun x i=>∃ w∈W G i,G.Adj x w) v (fun _ _=>Iff.rfl) hneg hpos⟩
end
section
open Finset
theorem s234 {V ι:Type*} [k58 V] [k58 ι]
 (A:FSet V) (B S:FSet ι) (restricted full:V→ι→Prop) (L:ℕ)
 (up:∀ v∈A,∀ b∈B,restricted v b→full v b)
 (small:∀ b∈B,(A.filter (fun v=>full v b∧¬ restricted v b)).card≤L):
 (A.filter (fun v=>∀ b∈B,restricted v b↔b∈S)).card ≤
  (A.filter (fun v=>∀ b∈B,full v b↔b∈S)).card+B.card*L:=by
 classical
 let a b:=A.filter fun v=>full v b∧¬ restricted v b
 let c:=A.filter fun v=>∀ b∈B,full v b↔b∈S
 have d:(A.filter fun v=>∀ b∈B,restricted v b↔b∈S)⊆c∪B.biUnion a:=by
  intro v hv
  obtain ⟨ha,trace⟩:=k0.mp hv
  by_cases h:v∈B.biUnion a
  · exact k15 _ h
  refine k14 _ (k0.mpr ⟨ha,fun b hb=>?_⟩)
  refine ⟨fun hf=>?_,fun hs=>up v ha b hb ((trace b hb).2 hs)⟩
  by_contra hs
  exact h (k8.mpr ⟨b,hb,k0.mpr ⟨ha,hf,fun hr=>hs ((trace b hb).1 hr)⟩⟩)
 have e:(B.biUnion a).card≤B.card*L:=calc
  _≤ ∑ b∈B,(a b).card:=k7
  _≤ ∑ _b∈B,L:=k4 small
  _=_:=by simp
 exact (k3 d).trans ((k22 _ _).trans (Nat.add_le_add_left e _))
theorem s231 {n p q:ℕ} (G:SGraph (Fin n)) (s:Root p q)
 (a:Root p q→Fin n) (F:FSet (Fin n)) (L:ℕ)
 (small:∀ b∈F,(s228 G s a {b}).toFinset.card≤L):
 (s228 G s a F).toFinset.card≤F.card*L:=by
 classical
 let c b:=(s228 G s a {b}).toFinset
 have d:(s228 G s a F).toFinset⊆F.biUnion c:=by
  intro v hv
  obtain ⟨w,ho,hw,hi,hs,he,hp,i,hF⟩:=k47.mp hv
  exact k8.mpr ⟨w i,hF,k47.mpr ⟨w,ho,hw,hi,hs,he,hp,i,mem_singleton_self _⟩⟩
 calc
  _≤(F.biUnion c).card:=k3 d
  _≤ ∑ b∈F,(c b).card:=k7
  _≤ ∑ _b∈F,L:=k4 small
  _=_:=by simp
end
section
open Finset MeasureTheory
theorem s150 {p q R:ℕ} (hp:0<p) (hpq:p≤q)
 (hR:1≤R) (hα:0<(p:ℝ)/q) (s:Root p q) (a:Root p q→Fin (R^q))
 (ha:k53 a) (T:FSet (Fin (R^q))):
 (sparseRG (R^q) ((p:ℝ)/q) hα).real {G |
  ∃ U:Set (Fin (R^q)),a s∉U ∧
   endpointSet G (U \ (T:Set _)) s (fun j=>a j.val) ≠
   endpointSet G U s (fun j=>a j.val)}≤p*T.card/(R:ℝ)^(q-p):=by
 let u:=sparseP (R^q) ((p:ℝ)/q) hα
 refine (probMono (μ:=k78 (Fin (R^q)) u) ?_
  (measFinite _ _)).trans (s92 hp hpq hR hα s a T)
 rintro G ⟨U,hs,ne⟩
 by_contra no
 apply ne
 apply Set.Subset.antisymm (s56 G Set.sdiff_subset _ _)
 rintro z ⟨w,ho,hw,hi,sep,hed,path⟩
 have b i:w i∈({a s}:Set _)ᶜ:=fun e=>hs ((Set.mem_singleton_iff.mp e) ▸ hw i)
 obtain ⟨legal,edges⟩:=s104 hp hpq s a ha G w b hi sep hed path
 exact ⟨w,ho,fun i=>⟨hw i,fun h=>no ⟨w,legal,⟨i,h⟩,edges⟩⟩,hi,sep,hed,path⟩
end
section
namespace Tower
open Finset MeasureTheory
noncomputable def levelRoots {p q n:ℕ} (s t:Root p q)
 (a:Fin (fcard (Parameters s t))→Fin n) (j:s4 t):=
 a (k55 (Parameters s t) (.inl j))
private theorem s108 {p q n:ℕ} (s t:Root p q)
 (a:Fin (fcard (Parameters s t))→Fin n) (G:SGraph (Fin n))
 (P:FSet (Fin n)) (y:Fin n)
 (keep:endpointSet G ((k46 a)ᶜ \ {y}) t (levelRoots s t a) =
  endpointSet G ((k46 a)ᶜ \ (P:Set _)) t (levelRoots s t a)):
 levelSet (pathGadgets s t) G a y =
  (endpointSet G ((k46 a)ᶜ \ (P:Set _)) t (levelRoots s t a)).toFinset.filter (G.Adj y):=by
 classical
 rw [← keep]
 ext z
 simp only [levelSet,k0,k2,true_and,k47]
 rw [show Ax (pathGadgets s t) G a y z↔_ from s172 G _ _ _ _ _ _]
 change (z∈endpointSet G (k46 (k50 (fun _:Unit=>y) a))ᶜ t (levelRoots s t a) ∧
  G.Adj z y∧∀ i,z≠a i)↔_
 have b:(k46 (k50 (fun _:Unit=>y) a))ᶜ=(k46 a)ᶜ \ {y}:=by
  ext v
  change (¬ ∃ j,k50 (fun _:Unit=>y) a j=v)↔(v∉k46 a∧v≠y)
  constructor
  · exact fun h=>⟨fun ⟨i,hi⟩=>h ⟨.inr i,hi⟩,fun e=>h ⟨.inl (),e.symm⟩⟩
  · rintro ⟨ha,hy⟩ ⟨j,hj⟩
    rcases j with i|i
    · exact hy hj.symm
    · exact ha ⟨i,hj⟩
 rw [b]
 constructor
 · rintro ⟨hz,h,_⟩
   exact ⟨hz,h.symm⟩
 · rintro ⟨hz,h⟩
   refine ⟨hz,h.symm,?_⟩
   obtain ⟨w,ho,hw,_⟩:=hz
   exact fun i e=>(hw t.1).1 ⟨i,(ho.trans e).symm⟩
noncomputable def s232 {V:Type*} [k58 V] (A B:FSet V)
 (rel:V→V→Prop):=
 (A.powersetCard (2^B.card)).filter fun L =>
  ∀ S⊆B,∃! v,v∈L∧∀ z∈B,rel v z↔z∈S
theorem s233 {V:Type*} [k58 V] (A B:FSet V)
 (rel:V→V→Prop):
 (∏ S:↥B.powerset,(A.filter fun v=>B.filter (rel v)=S.val).card) ≤
  (s232 A B rel).card:=by
 classical
 let a (v:V):↥B.powerset:=⟨B.filter (rel v),k133.mpr (filter_subset _ _)⟩
 let C (S:↥B.powerset):=A.filter fun v=>B.filter (rel v)=S.val
 obtain ⟨F,sub,hcard,unique⟩:=s115 A a C (fun _=>filter_subset _ _)
  (fun _ _ h=>k116 (k0.mp h).2)
 refine hcard ▸ k3 ?_
 intro L hL
 refine k0.mpr ⟨by simpa using sub hL,?_⟩
 intro S hS
 let i:↥B.powerset:=⟨S,k133.mpr hS⟩
 have b v:a v=i↔∀ z∈B,rel v z↔z∈S:=by
  change (⟨B.filter (rel v),_⟩:↥B.powerset)=⟨S,_⟩↔_
  rw [Subtype.mk.injEq]
  constructor
  · intro h z hz
    rw [← h,k0,and_iff_right hz]
  · intro h
    ext z
    exact ⟨fun hz=>(h z (k0.mp hz).1).1 (k0.mp hz).2,
     fun hz=>k0.mpr ⟨hS hz,(h z (hS hz)).2 hz⟩⟩
 simpa only [b] using unique L hL i
private theorem s136 {p q n:ℕ} (G H:SGraph (Fin n))
 (U:Set (Fin n)) (P:FSet (Fin n)) (c:Root p q→Fin n) (hc:∀ j,c j∉P)
 (agree:∀ x∉P,∀ y∉P,G.Adj x y↔H.Adj x y):
 pathInside G (U \ (P:Set _)) c↔pathInside H (U \ (P:Set _)) c:=by
 unfold pathInside
 apply exists_congr
 intro w
 apply and_congr_right
 intro _
 apply and_congr_right
 intro hw
 exact and_congr (forall_congr' fun j=>agree _ (hw _).2 _ (hc j))
  (forall_congr' fun _=>agree _ (hw _).2 _ (hw _).2)
theorem s154 {p q n Z M:ℕ} (s t:Root p q) (h:UnitI)
 (a:Fin (fcard (Parameters s t))→Fin n) (B:FSet (Fin n))
 (P:Fin Z→FSet (Fin n)) (dis:(Set.univ:Set (Fin Z)).PairwiseDisjoint P)
 (size:∀ i,(P i).card=M) (ε:ℝ) (hε:0≤ε):
 let g:=pathGadgets s t
 let A (G:SGraph (Fin n)):=(endpointSet G (k46 a)ᶜ t (levelRoots s t a)).toFinset
 let F (G:SGraph (Fin n)):=s232 (A G) B (Rrel g G a)
 let k:=2^B.card
 (k78 (Fin n) h).real {G |
  ((univ.image a)∪B).card+p*(A G).card*(B.card+1)<Z ∧
  (1-(F G).card*(h:ℝ)^k*(1-(h:ℝ))^((A G).card-k))^M≤ε ∧
  ∃ x,levelSet g G a x=B∧¬ ∃ y,¬ named a y∧u92 g G a x y}≤Z*ε:=by
 classical
 intro g A F k
 let U:=(k46 a)ᶜ
 let b:=(univ.image a)∪B
 let c:=s193 s t a
 let A' i (G:SGraph (Fin n)):=(endpointSet G (U \ (P i:Set _)) t (levelRoots s t a)).toFinset
 let r i (G:SGraph (Fin n)) x z:=pathInside G (U \ (P i:Set _)) (c x z)
 let F' i G:=s232 (A' i G) B (r i G)
 let μ:=k78 (Fin n) h
 let o i:={G:SGraph (Fin n) | k57 (P i) b∧k57 (P i) (A' i G) ∧
  F' i G⊆(A' i G).powersetCard k ∧
  (1-(F' i G).card*(h:ℝ)^k*(1-(h:ℝ))^((A' i G).card-k))^(P i).card≤ε ∧
  ∀ v:P i,(A' i G).filter (G.Adj v.val)∉F' i G}
 have C i G v (hv:v∈A' i G):v∉P i:=by
  obtain ⟨w,ho,hw,_⟩:=k47.mp hv
  exact ho ▸ (hw t.1).2
 have e (A₀:FSet (Fin n)) (r₁ r₂:Fin n→Fin n→Prop)
  (same:∀ v∈A₀,∀ z∈B,r₁ v z↔r₂ v z):
  s232 A₀ B r₁=s232 A₀ B r₂:=by
  apply k129
  intro L hL
  apply forall_congr'
  intro S
  apply forall_congr'
  intro _
  apply existsUnique_congr
  intro v
  exact and_congr_right fun hv=>forall_congr' fun z=>forall_congr' fun hz =>
   iff_congr (same v ((k19.mp hL).1 hv) z hz) Iff.rfl
 have D i:μ.real (o i)≤ε:=by
  by_cases hd:k57 (P i) b
  · have hn j:a j∉P i:=fun h=>k25.mp hd h
      (k14 _ (k6 _ (k2 j)))
    have I (G H:SGraph (Fin n)) (ag:∀ x∉P i,∀ y∉P i,G.Adj x y↔H.Adj x y):
     A' i G=A' i H∧F' i G=F' i H:=by
     have f:A' i G=A' i H:=k56 (fun T:Set (Fin n)=>T.toFinset)
      (s55 G H U _ t _ (fun _=>hn _) ag)
     refine ⟨f,?_⟩
     dsimp only [F']
     rw [← f]
     apply e
     intro v hv z hz
     apply s136 G H U (P i) _ _ ag
     intro j
     dsimp [c,s193]
     split_ifs
     · exact C i G v hv
     · exact fun hit=>k25.mp hd hit (k15 _ hz)
     · exact hn _
    exact (probMono (μ:=μ) (fun _ hg=>hg.2:o i⊆_) (measFinite _ _)).trans
     (u297 h (P i) (A' i) (F' i) ε hε I)
  · have d:o i = ∅:=Set.eq_empty_iff_forall_notMem.mpr fun _ hg=>hd hg.1
    rwa [d,measureReal_empty]
 refine (probMono (μ:=μ) (s₂:=⋃ i∈univ,o i) ?_ (measFinite _ _)).trans ?_
 · rintro G ⟨room,budget,x,hx,no⟩
   obtain ⟨i,_,hd,keep,centers,tables⟩:=s78 G U t (levelRoots s t a)
    c B b univ P (by simpa using dis) (by simpa [A,U,b] using room)
   have f:A' i G=A G:=k56 (fun T:Set (Fin n)=>T.toFinset) keep
   have E:F' i G=F G:=by
    dsimp only [F',F]
    rw [f]
    apply e
    intro v hv z hz
    exact (tables v (k47.mp hv) z hz).symm.trans
     ((s138 G (c v z) a).trans (s144 s t G a v z).symm)
   refine k48.mpr ⟨i,k2 _,hd,
    k25.mpr (fun _ hp hv=>C i G _ hv hp),filter_subset _ _,?_,?_⟩
   · rwa [f,E,size]
   · intro v hit
     apply no
     refine ⟨v.val,fun ⟨j,ej⟩=>k25.mp hd v.property
      (k14 _ (ej ▸ k6 a (k2 j))),?_⟩
     rw [E] at hit
     have u:=(k0.mp hit).2
     apply s118
     rw [hx,s108 s t a G (P i) v.val (centers _ v.property)]
     exact u
 · calc
     _≤ ∑ i,μ.real (o i):=probUnionFin _ _
     _≤ ∑ _i:Fin Z,ε:=k4 fun i _=>D i
     _=_:=by simp
end Tower
end
section
open Finset MeasureTheory
theorem s81 {p q R:ℕ} (hp:0<p) (hpq:p≤q)
 (cop:p.Coprime q) (hR:1≤R) (hα:0<(p:ℝ)/q)
 (A:FSet (Fin p→Fin (R^q))) (label:(Fin p→Fin (R^q))→u16→Fin (R^q))
 (hslot:∀ f∈A,∀ j:Fin p,label f (.inl j.val)=f j)
 (E:(Fin p→Fin (R^q))→FSet (Sym2 (Fin (R^q))))
 (hsub:∀ f∈A,E f⊆(u25 p q (range p)).image (Sym2.map (label f)))
 (hc:∀ f∈A,(E f).card=q) (loop:∀ f∈A,∀ e∈E f,¬ e.IsDiag)
 (T:FSet (Fin (R^q))) (hit:∀ f∈A,∃ i,f i∈T)
 (seen:FSet (Sym2 (Fin (R^q)))) (l:ℕ) (hl:0<l)
 (fresh:∀ f∈A,(E f \ seen).card=l) (r K:ℕ):
 let t:=((R:ℝ)^p)⁻¹
 let μ:=sparseRG (R^q) ((p:ℝ)/q) hα
 ((K:ℝ)*t^l)^r*μ.real {G | K≤(univ.filter fun f:A =>
  ((E f.val∩seen:FSet _):Set _)⊆G.edgeSet).card} ≤
  (p*T.card/(R:ℝ)^q+(2*(r:ℝ)*q+1)^p/R)^r:=by
 classical
 intro t μ
 let n:=sparseP (R^q) ((p:ℝ)/q) hα
 have ht:(n:ℝ)=t:=s212 _ _ _ (hp.trans_le hpq) _
 have c:0<t:=by dsimp [t]; positivity
 let C:=p*T.card/(R:ℝ)^q+(2*(r:ℝ)*q+1)^p/R
 let F (i:A):=E i.val∩seen
 have o:=s202 n F (fun i e he=>loop _ i.property _ (k125.mp he).1)
  r K (a:=C/t^l) (by dsimp [C]; positivity) (by
   intro j hj h
   let b:=univ.biUnion fun k=>F (h k)
   have d:b⊆seen:=biUnion_subset.mpr fun _ _=>inter_subset_right
   have v:b.card≤ r*q:=calc
    _≤ ∑ k:Fin j,(F (h k)).card:=k7
    _≤ ∑ _k:Fin j,q:=k4 fun k _ =>
     (k3 inter_subset_left).trans_eq (hc _ (h k).property)
    _≤_:=by simpa using natMulR q hj.le
   have w (i:A):(F i \ b).card+l=(E i.val \ b).card:=by
    rw [← fresh _ i.property,← card_union_of_disjoint
     ((disjoint_sdiff_self_right.mono_left (sdiff_subset.trans inter_subset_right)):
      k57 (F i \ b) (E i.val \ seen))]
    apply k56 Finset.card
    ext e
    simp [F]
    grind
   have g f (hf:f∈A) (sub:E f⊆b):False:=by
    have u:=sdiff_eq_empty_iff_subset.mpr (sub.trans d)
    have x:=fresh f hf
    rw [u,card_empty] at x
    omega
   have y:=u301 hp hpq cop hR A label hslot E hsub hc b g T hit
   rw [k147 (k66 c _),ht,sum_mul]
   change (∑ i:A,t^(F i \ b).card*t^l)≤C
   simp_rw [← k60,w]
   rw [sum_coe_sort A (fun f=>t^(E f \ b).card)]
   refine y.trans (k62 k72 (div_le_div_of_nonneg_right ?_ (castPos R:(0:ℝ)≤R)))
   apply powLeft (by positivity)
   have sz:(b.card:ℝ)≤ r*(q:ℝ):=by exact_mod_cast v
   linarith)
 change (K:ℝ)^r*μ.real _≤(C/t^l)^r at o
 rw [div_pow,k147 (k66 (k66 c _) _)] at o
 rw [k137]
 linarith only [o]
end
section
namespace Tower
open Finset MeasureTheory
private theorem s89 {V:Type*} [k58 V] {A:FSet V}
 {F:FSet (FSet V)} {k:ℕ} (sub:F⊆A.powersetCard k) (t:UnitI):
 (F.card:ℝ)*(t:ℝ)^k*(1-(t:ℝ))^(A.card-k)≤1:=by
 have h0:=t.property.1
 have h1:=k134.mpr t.property.2
 have a:=k3 sub
 rw [card_powersetCard] at a
 by_cases hk:k≤A.card
 · calc
     _≤(t:ℝ)^k*(1-(t:ℝ))^(A.card-k)*A.card.choose k:=by
      have sz:(F.card:ℝ)≤A.card.choose k:=by exact_mod_cast a
      calc
       _=((t:ℝ)^k*(1-(t:ℝ))^(A.card-k))*F.card:=by ring
       _≤_:=mulLeft sz (by positivity)
     _≤ ∑ j∈range (A.card+1),(t:ℝ)^j*(1-(t:ℝ))^(A.card-j)*A.card.choose j:=
      single_le_sum (f:=fun j:ℕ=>(t:ℝ)^j*(1-(t:ℝ))^(A.card-j)*A.card.choose j)
       (fun i _=>by positivity) (k9.mpr (Nat.lt_succ_of_le hk))
     _=1:=by rw [← add_pow]; simp
 · rw [Nat.choose_eq_zero_of_lt (by omega)] at a
   simp [show F.card=0 by omega]
theorem s72 {p q n Z M m N H:ℕ} (s t:Root p q) (u:UnitI)
 (hn:0<n) (pack:Z*M≤n) (ε:ℝ) (hε:0≤ε)
 (cost:∀ b≤zd (m-2),(1-((N:ℝ)*(u:ℝ))^(2^b)*(1-(u:ℝ))^H)^M≤ε):
 let k:=fcard (Parameters s t)
 let g:=pathGadgets s t
 let D:=zd (m-2)
 let A (a:Fin k→Fin n) (G:SGraph (Fin n)):=
  (endpointSet G (k46 a)ᶜ t (levelRoots s t a)).toFinset
 (k78 (Fin n) u).real {G |
  (∀ a,valid g G a→∀ x∈u140 g G a,
   let B:=levelSet g G a x
   B.card≤D→(A a G).card≤H∧k+B.card+p*H*(B.card+1)<Z ∧
    ∀ S⊆B,N≤((A a G).filter fun v=>B.filter (Rrel g G a v)=S).card) ∧
  ¬ u303 g m G}≤((n^k*((D+1)*n^D)*Z:ℕ):ℝ)*ε:=by
 classical
 intro k g D A
 let μ:=k78 (Fin n) u
 let f:=univ.filter fun B:FSet (Fin n)=>B.card≤D
 let I:=(univ:FSet (Fin k→Fin n)) ×ˢ f
 obtain ⟨P,dis,size⟩:=s34 pack
 let d (j:(Fin k→Fin n) × FSet (Fin n)):={G:SGraph (Fin n) |
  ((univ.image j.1)∪j.2).card+p*(A j.1 G).card*(j.2.card+1)<Z ∧
  (1-((s232 (A j.1 G) j.2 (Rrel g G j.1)).card:ℝ)*(u:ℝ)^(2^j.2.card)*
   (1-(u:ℝ))^((A j.1 G).card-2^j.2.card))^M≤ε ∧
  ∃ x,levelSet g G j.1 x=j.2∧¬ ∃ y,¬ named j.1 y∧u92 g G j.1 x y}
 have h j:μ.real (d j)≤Z*ε:=s154 s t u j.1 j.2 P dis size ε hε
 calc
  _≤μ.real (⋃ i∈I,d i):=by
   apply probMono (μ:=μ) _ (measFinite _ _)
   rintro G ⟨counts,fail⟩
   unfold u303 at fail
   push Not at fail
   obtain ⟨a,ha,x,hx,small,no⟩:=fail
   let B:=levelSet g G a x
   obtain ⟨hH,room,classes⟩:=counts a ha x hx small
   refine k48.mpr ⟨(a,B),k13.mpr ⟨k2 _,k0.mpr ⟨k2 _,small⟩⟩,?_,?_,?_⟩
   · refine lt_of_le_of_lt (k94 ((k22 _ _).trans (Nat.add_le_add_right ?_ _))
       (natMulR _ (natMulL _ hH))) room
     exact k11.trans (by simp)
   · let F:=s232 (A a G) B (Rrel g G a)
     have c:N^(2^B.card)≤F.card:=calc
      _ = ∏ _S:↥B.powerset,N:=by simp
      _≤_:=(Finset.prod_le_prod' (fun S _=>classes S.val (k133.mp S.property)))
      _≤_:=s233 _ _ _
     have p0:=u.property.1
     have p1:=u.property.2
     have e:0≤1-(u:ℝ):=k134.mpr p1
     have o:=s89 (F:=F) (A:=A a G) (k:=2^B.card) (filter_subset _ _) u
     refine (powLeft (k134.mpr o) (sub_le_sub_left ?_ _) M).trans (cost _ small)
     rw [k137]
     exact mul_le_mul (mulRight (by exact_mod_cast c) (k64 p0 _))
      (powAnti e (by linarith) (Nat.sub_le _ _ |>.trans hH))
      (k64 e _) (by positivity)
   · refine ⟨x,rfl,?_⟩
     rintro ⟨y,hy,hnext⟩
     exact no y hy hnext
  _≤ ∑ j∈I,μ.real (d j):=probUnionFin _ _
  _≤ ∑ _j∈I,(Z:ℝ)*ε:=k4 fun j _=>h j
  _≤_:=by
   rw [sum_const,nsmul_eq_mul,← k77]
   apply mulRight _ hε
   have card:I.card≤n^k*((D+1)*n^D):=by
    simpa only [I,card_product,k10,Fintype.card_fun,k92] using
     natMulL (n^k) (s211 n D hn)
   exact_mod_cast natMulR Z card
end Tower
end
section
open Finset MeasureTheory
theorem final_pool_base_survival {p q:ℕ} (hp:0<p) (hpq:p<q)
 (hα:0<(p:ℝ)/q) (s:Root p q) (m:ℕ) (hm:4000*p+2≤ m):
 let D:=zd (m-1)
 let R:=2^(8*D^10)
 let n:=R^q
 ∀ (a b:Root p q→Fin n),k53 a→k53 b →
 ∀ T:FSet (Fin n),T.card≤2*2^(4*p*D^9) →
 (sparseRG n ((p:ℝ)/q) hα).real {G |
  ∃ c∈({a,b}:FSet _),∃ U:Set (Fin n),c s∉U ∧
   endpointSet G (U \ (T:Set _)) s (fun j=>c j.val) ≠
   endpointSet G U s (fun j=>c j.val)}≤1/1000:=by
 intro D R n a b ha hb T hT
 let μ:=sparseRG n ((p:ℝ)/q) hα
 have:ProbMeas μ:=by dsimp [μ,sparseRG]; infer_instance
 let d (c:Root p q→Fin n):={G:SGraph (Fin n) |
  ∃ U:Set (Fin n),c s∉U∧endpointSet G (U \ (T:Set _)) s (fun j=>c j.val) ≠
   endpointSet G U s (fun j=>c j.val)}
 have hD:m≤D:=u78 _ (by omega)
 have e:1≤R:=oneTwoPow
 have ub c (hi:k53 c):=s150 hp hpq.le e hα s c hi T
 have f:2000*p*T.card≤R:=calc
  _≤4000*p*2^(4*p*D^9):=by nlinarith only [natMulL (2000*p) hT]
  _≤2^D*2^(4*p*D^9):=natMulR _ ((show 4000*p≤D by omega).trans ltTwoPow.le)
  _≤_:=by
   rw [← k60]
   apply natPowR (by decide)
   have i:=natMulR (4*D^9) (show p≤D by omega)
   have h:D≤D^10:=lePow (by decide) _
   nlinarith only [i,h]
 have hR:(0:ℝ)<R:=by exact_mod_cast e
 have g:R≤R^(q-p):=lePow (by omega) _
 have k:2000*(p:ℝ)*T.card≤(R:ℝ)^(q-p):=by exact_mod_cast f.trans g
 calc
  _≤μ.real (d a∪d b):=by
   apply probMono (μ:=μ) _ (measFinite _ _)
   rintro G ⟨c,hc,hu⟩
   rcases k12.mp hc with rfl | hc
   · exact k80 hu
   · exact k81 ((k128.mp hc) ▸ hu)
  _≤μ.real (d a)+μ.real (d b):=probUnion _ _
  _≤_:=(k62 (ub a ha) (ub b hb)).trans (by
   rw [← add_div,k146 (k66 hR _)]
   linarith)
theorem s9 {n:ℕ} {ι:Type*} (t:UnitI)
 (seen:FSet (Sym2 (Fin n))) (hs:∀ e∈seen,¬ e.IsDiag)
 (F:SGraph (Fin n)→FSet ι) (E:ι→FSet (Sym2 (Fin n)))
 (he:∀ i e,e∈E i→¬ e.IsDiag) (ε:ℝ) (hε:0≤ε)
 (dep:∀ G H:SGraph (Fin n),(∀ e∈seen,e∈G.edgeSet↔e∈H.edgeSet)→F G=F H):
 (k78 (Fin n) t).real {G |
  (∑ i∈F G,(t:ℝ)^(E i \ seen).card)≤ε ∧
  ∃ i∈F G,(E i:Set _)⊆G.edgeSet}≤ε:=by
 classical
 let μ:=k78 (Fin n) t
 set event:={G:SGraph (Fin n) | _}
 apply s79 t seen
 intro on hon atom
 by_cases hn:(atom∩event).Nonempty
 · obtain ⟨G,hG,budget,_⟩:=hn
   let W i:={H:SGraph (Fin n) | H∈atom∧((E i \ seen:FSet _):Set _)⊆H.edgeSet}
   have b i:μ.real (W i)=μ.real atom*(t:ℝ)^(E i \ seen).card:=by
    have a:k57 on (E i \ seen):=disjoint_sdiff_self_right.mono_left hon
    have c:W i = {H:SGraph (Fin n) | ((on∪(E i \ seen):FSet _):Set _)⊆H.edgeSet ∧
     ∀ e∈seen \ on,e∉H.edgeSet}:=by
     ext H
     simp only [W,atom,Set.mem_ofPred_eq,coe_union,Set.union_subset_iff]
     tauto
    have ha:μ.real atom=_:=s153 t (seen \ on) on sdiff_disjoint
     (fun e h=>hs e (k5.mp h).1) (fun e h=>hs e (hon h))
    rw [c,s153,ha,card_union_of_disjoint a,k60] <;> first
     | ring
     | exact disjoint_union_right.mpr ⟨sdiff_disjoint,disjoint_sdiff_self_right.mono_left sdiff_subset⟩
     | exact fun e h=>hs e (k5.mp h).1
     | exact fun e h=>(k16.mp h).elim (fun h=>hs e (hon h)) (fun h=>he i e (k5.mp h).1)
   calc
    _≤μ.real (⋃ i∈F G,W i):=by
     apply probMono (μ:=μ) _ (measFinite _ _)
     rintro H ⟨hH,_,i,hi,hits⟩
     have d:=dep G H (by
      intro e h
      by_cases bit:e∈on
      · exact iff_of_true (hG.1 bit) (hH.1 bit)
      · exact iff_of_false (hG.2 _ (k5.mpr ⟨h,bit⟩)) (hH.2 _ (k5.mpr ⟨h,bit⟩)))
     exact k48.mpr ⟨i,d ▸ hi,hH,fun _ h=>hits (k5.mp h).1⟩
    _≤ ∑ i∈F G,μ.real (W i):=probUnionFin _ _
    _≤_:=by simp_rw [b]; rw [← mul_sum]; exact mulLeft budget probNonneg
 · rw [Set.not_nonempty_iff_eq_empty.mp hn,measureReal_empty]
   exact k67 probNonneg hε
end
section
open Finset
theorem s137 {p q:ℕ} {V:Type} (G:SGraph V) (Q:Set V)
 (s:Root p q) (c:Root p q→V) (hc:k53 c) (outside:c s∉Q):
 pathInside G Q c↔∃ w∈endpointSet G Q s (fun j=>c j.val),G.Adj (c s) w:=by
 constructor
 · rintro ⟨f,hi,hQ,hr,hp⟩
   refine ⟨f s.1,⟨f,rfl,hQ,?_,?_,fun j=>hr j.val,hp⟩,(hr s).symm⟩
   · intro i j eqn
     exact k52.inj (hi (show k50 c f (.inr i)=_ from eqn))
   · intro i j he
     cases hi (show k50 c f (.inr i)=k50 c f (.inl j.val) from he)
 · rintro ⟨_,⟨f,rfl,hQ,hi,sep,hr,hp⟩,adj⟩
   have a i j:f i≠c j:=by
    by_cases eqn:j=s
    · subst j; exact fun h=>outside (h ▸ hQ i)
    · exact sep i ⟨j,eqn⟩
   refine ⟨f,?_,hQ,?_,hp⟩
   · rintro (i|i) (j|j) h
     · exact k56 k51 (hc h)
     · exact k115 (a j i h.symm)
     · exact k115 (a i j h)
     · exact k56 k52 (hi h)
   · intro j
     by_cases eqn:j=s
     · subst j; exact adj.symm
     · exact hr ⟨j,eqn⟩
end
section
namespace Tower
open Finset MeasureTheory
theorem s20 {p q n:ℕ} (s t:Root p q)
 (a:Fin (fcard (Parameters s t))→Fin n) (ha:k53 a)
 (G:SGraph (Fin n)) (V P Q B S:FSet (Fin n))
 (hV:(V:Set _)⊆(k46 a)ᶜ)
 (U:Set (Fin n)) (vu:(V:Set _)⊆U) (qu:(Q:Set _)⊆U)
 (pq:k57 P Q) (pb:k57 P B) (unB:∀ z∈B,¬ named a z) (L:ℕ):
 let A:=(endpointSet G V t (levelRoots s t a)).toFinset∩P
 let c:=s193 s t a
 let W z:=(endpointSet G Q s (fun j=>c (s192 s t a) z j.val)).toFinset
 (∀ z∈B,(A.filter (fun v=>pathInside G U (c v z)∧¬ pathInside G Q (c v z))).card≤L) →
 (A.filter (fun v=>∀ z∈B,(∃ w∈W z,G.Adj v w)↔z∈S)).card ≤
  (((endpointSet G U t (levelRoots s t a)).toFinset).filter (fun v =>
   ∀ z∈B,pathInside G U (c v z)↔z∈S)).card+B.card*L:=by
 classical
 intro A c W lost
 have g:A⊆(endpointSet G U t (levelRoots s t a)).toFinset:=fun _ hv =>
  k47.mpr (s56 G vu _ _ (k47.mp (k125.mp hv).1))
 have b v (hv:v∈A) z (hz:z∈B):pathInside G Q (c v z)↔∃ w∈W z,G.Adj v w:=by
  have vp:=(k125.mp hv).2
  have vn:¬ named a v:=by
   obtain ⟨f,ho,hw,_⟩:=k47.mp (k125.mp hv).1
   exact fun ⟨i,hi⟩=>hV (hw t.1) ⟨i,(ho.trans hi).symm⟩
  have vz:v≠z:=fun eqn=>k25.mp pb vp (eqn ▸ hz)
  have d:c v z s=v:=by simp [c,s193]
  have rem:(fun j:s4 s=>c v z j.val) =
   (fun j:s4 s=>c (s192 s t a) z j.val):=by
   funext j
   simp [c,s193,j.property]
  have h:=s137 G Q s (c v z) (s194 s t a ha vz vn (unB _ hz))
   (by rw [d]; exact k25.mp pq vp)
  simpa only [W,k47,rem,d] using h
 have e:=s234 A B S (fun v z=>pathInside G Q (c v z))
  (fun v z=>pathInside G U (c v z)) L (fun _ _ _ _=> s139 G qu _) lost
 calc
  _≤(A.filter (fun v=>∀ z∈B,pathInside G Q (c v z)↔z∈S)).card:=by
   apply k3
   intro v hv
   obtain ⟨hv,hs⟩:=k0.mp hv
   exact k0.mpr ⟨hv,fun z hz=>(b v hv z hz).trans (hs z hz)⟩
  _≤(A.filter (fun v=>∀ z∈B,pathInside G U (c v z)↔z∈S)).card+B.card*L:=by
   convert e using 1 <;> congr 1 <;> first | rfl | congr 1 <;> ext v <;> simp
  _≤_:=by
   apply Nat.add_le_add_right
   apply k3
   intro v hv
   obtain ⟨hv,hs⟩:=k0.mp hv
   exact k0.mpr ⟨g hv,hs⟩
end Tower
end
section
open Finset
end
section
open Finset MeasureTheory EdgeBlocks
private theorem s101 {n:ℕ} (t:UnitI)
 (A B:Set (SGraph (Fin n))) (S T:FSet (Sym2 (Fin n))) (dis:k57 S T)
 (depA:∀ G H:SGraph (Fin n),(∀ e∈S,e∈G.edgeSet↔e∈H.edgeSet)→(G∈A↔H∈A))
 (depB:∀ G H:SGraph (Fin n),(∀ e∈T,e∈G.edgeSet↔e∈H.edgeSet)→(G∈B↔H∈B)):
 let μ:=k78 (Fin n) t
 μ.real (A∩B)=μ.real A*μ.real B:=by
 classical
 intro μ
 let a (i:Bool):=(univ:FSet (Edge n)).filter fun e=>e.val∈(if i then T else S)
 let b (i:Bool):=if i then B else A
 have hd:k87 ((univ:FSet Bool):Set _) a:=by
  intro i _ j _ h
  cases i <;> cases j <;> simp_all [a,Finset.disjoint_left]
  exact fun _ _ ht hs=>dis hs ht
 have d (X:FSet (Sym2 (Fin n))) (f g:Edge n→Bool)
  (ag:∀ e:Edge n,e.val∈X→f e=g e) (e) (hx:e∈X):
  e∈(u200 f).edgeSet↔e∈(u200 g).edgeSet:=by
  by_cases h:e.IsDiag
  · exact iff_of_false (fun he=>SimpleGraph.not_isDiag_of_mem_edgeSet _ he h)
      (fun he=>SimpleGraph.not_isDiag_of_mem_edgeSet _ he h)
  · have hb:=ag ⟨e,h⟩ hx
    rw [← s53 f,← s53 g] at hb
    simpa [u199] using hb
 have c:=u218 univ a hd (t:ℝ) (fun i f=>u200 f∈b i) (by
  intro i _ f g ag
  cases i
  · exact depA _ _ (d _ _ _ (fun e he=>ag e (by simpa [a] using he)))
  · exact depB _ _ (d _ _ _ (fun e he=>ag e (by simpa [a] using he))))
 have k (f:Edge n→Bool):(∀ i∈(univ:FSet Bool),u200 f∈b i)↔u200 f∈A∩B:=by
  simp [b,Bool.forall_bool]
 simp only [μ,s167,u212]
 simp_rw [k] at c
 simpa [b,Fintype.prod_bool,k63] using c
theorem s191 {n k I:ℕ} (t:UnitI)
 (seen:FSet (Sym2 (Fin n))) (C A:FSet (Fin n)) (F:FSet (FSet (Fin n)))
 (hF:F⊆A.powersetCard k) (hd:k57 C A)
 (free:∀ x∈C,∀ y∈A,s(x,y)∉seen) (D:Set (SGraph (Fin n)))
 (dep:∀ G H:SGraph (Fin n),(∀ e∈seen,e∈G.edgeSet↔e∈H.edgeSet)→(G∈D↔H∈D)):
 let μ:=k78 (Fin n) t
 let row:=F.card*(t:ℝ)^k*(1-(t:ℝ))^(A.card-k)
 (I:ℝ)≤ row*C.card/2 →
 μ.real {G | G∈D∧(@Finset.filter _ (fun v=>A.filter (G.Adj v)∈F)
  (fun _=>Classical.propDecidable _) C).card≤I} ≤
  μ.real D*k113 (-row*C.card/8):=by
 classical
 intro μ row small
 apply s82 μ D C (fun G v=>A.filter (G.Adj v)∈F) row
  (Tower.s89 hF t) _ I small
 intro P hP
 let b:={G:SGraph (Fin n) | ∀ v∈P,A.filter (G.Adj v)∉F}
 let a:=P.biUnion fun v=>A.image (fun w=> s(v,w))
 have f:k57 seen a:=by
  apply k25.mpr
  rintro e he h
  obtain ⟨v,hv,h⟩:=k8.mp h
  obtain ⟨w,hw,rfl⟩:=k1.mp h
  exact free v (hP hv) w hw he
 have c:=s101 t D b seen a f dep (by
  intro G H ag
  apply forall_congr'
  intro v
  apply forall_congr'
  intro hv
  have d:A.filter (G.Adj v)=A.filter (H.Adj v):=k129 fun w hw =>
   ag s(v,w) (k8.mpr ⟨v,hv,k6 _ hw⟩)
  rw [d])
 have pr:=s87 t P A (hd.mono_left hP) Set.univ
  (fun _ _ _=>Iff.rfl) F k hF
 have d:μ.real b=(1-row)^P.card:=by
  simpa [μ,b,row,Subtype.forall,measureReal_def] using pr
 exact c.trans (k56 (μ.real D * ·) d)
end
section
open Finset MeasureTheory
theorem s221 {p q:ℕ} (hp:0<p) (hpq:p≤q)
 (cop:p.Coprime q) (hα:0<(p:ℝ)/q) (s:Root p q) (k:ℕ):
 ∃ d M:ℕ,∀ m≥M,∀ l≤(zd (m-1))^9,
 let R:=2^(8*zd (m-1)^10)
 let n:=R^q
 let K:=2^l
 ∀ V:FSet (Fin n),n≤K*(V.card-k) →
  (sparseRG n ((p:ℝ)/q) hα).real {G |
   ∃ (b:Fin k→Fin n) (a:Root p q→Fin n),k53 a ∧
    (endpointSet G ((V:Set _) \ k46 b) s (fun j=>a j.val)).toFinset.card <
     (R/(2^d*K))^p}≤(n:ℝ)⁻¹:=by
 classical
 obtain ⟨d,M,lower⟩:=s220 hp hpq cop hα s (k+1)
 refine ⟨d,M,fun m hm l hl=>?_⟩
 intro R n K V room
 let μ:=sparseRG n ((p:ℝ)/q) hα
 have:ProbMeas μ:=by dsimp [μ,sparseRG]; infer_instance
 let e (b:Fin k→Fin n):={G:SGraph (Fin n) |
  ∃ a:Root p q→Fin n,k53 a ∧
   (endpointSet G ((V:Set _) \ k46 b) s (fun j=>a j.val)).toFinset.card<(R/(2^d*K))^p}
 have g (b):μ.real (e b)≤((n:ℝ)^(k+1))⁻¹:=by
  let c:=univ.image b
  have r:c.card≤k:=k11.trans (by simp)
  have o:=k3 (inter_subset_left:c∩V⊆c)
  have f:n≤K*(V \ c).card:=by
   rw [card_sdiff]
   exact room.trans (natMulL _ (by omega))
  have i:((V \ c:FSet _):Set (Fin n))=(V:Set _) \ k46 b:=by ext; simp [c]
  simpa only [e,← i] using lower m hm l hl (fun _=>V \ c) (fun _=>f)
 calc
  _≤μ.real (⋃ b∈(univ:FSet (Fin k→Fin n)),e b):=by
   apply probMono (μ:=μ) _ (measFinite _ _)
   rintro G ⟨b,h⟩
   exact k48.mpr ⟨b,k2 _,h⟩
  _≤ ∑ b,μ.real (e b):=probUnionFin _ _
  _≤ ∑ _b:Fin k→Fin n,((n:ℝ)^(k+1))⁻¹:=k4 fun b _=>g b
  _=_:=by
   have hn:(n:ℝ)≠0:=by dsimp [n,R]; positivity
   simp [k61]
   field_simp
theorem s8 {n:ℕ} {ι ω:Type*} [Fintype ι] [k58 ι]
 [k58 ω] (t:UnitI) (seen:FSet (Sym2 (Fin n)))
 (hs:∀ e∈seen,¬ e.IsDiag) (queries:SGraph (Fin n)→FSet ι)
 (dep:∀ G H:SGraph (Fin n),(∀ e∈seen,e∈G.edgeSet↔e∈H.edgeSet) →
  queries G=queries H) (b:ℕ) (size:∀ G,(queries G).card≤b)
 (A:ι→FSet ω) (E:ι→ω→FSet (Sym2 (Fin n)))
 (loop:∀ i w e,e∈E i w→¬ e.IsDiag) (l K:ℕ)
 (fresh:∀ i w,w∈A i→(E i w \ seen).card=l) (δ:ℝ)
 (tail:∀ i,(k78 (Fin n) t).real {G |
  K<((A i).filter fun w=>((E i w∩seen:FSet _):Set _)⊆G.edgeSet).card}≤δ):
 (k78 (Fin n) t).real {G |
  ∃ i∈queries G,∃ w∈A i,(E i w:Set _)⊆G.edgeSet} ≤
  fcard ι*δ+(b:ℝ)*K*(t:ℝ)^l:=by
 classical
 let μ:=k78 (Fin n) t
 let f (G:SGraph (Fin n)) i:=(A i).filter fun w=>((E i w∩seen:FSet _):Set _)⊆G.edgeSet
 let F (G:SGraph (Fin n)):=(queries G).biUnion fun i=>(f G i).image (Prod.mk i)
 let W (j:ι × ω):=E j.1 j.2
 let g:=(b:ℝ)*K*(t:ℝ)^l
 have he:0≤g:=k67 (by positivity) (k64 t.property.1 _)
 let c i:={G:SGraph (Fin n) | K<(f G i).card}
 let a:={G:SGraph (Fin n) |
  (∑ j∈F G,(t:ℝ)^(W j \ seen).card)≤g∧∃ j∈F G,(W j:Set _)⊆G.edgeSet}
 have d:μ.real a≤g:=s9 t seen hs F W
  (fun j=>loop j.1 j.2) g he (by
   intro G H ag
   apply biUnion_congr (dep G H ag)
   intro i _
   apply k56 (fun U:FSet ω=>U.image (Prod.mk i))
   apply k129
   intro w _
   exact ⟨fun inc e h=>(ag e (k125.mp h).2).1 (inc h),
    fun inc e h=>(ag e (k125.mp h).2).2 (inc h)⟩)
 have ub:μ.real (⋃ i∈(univ:FSet ι),c i)≤fcard ι*δ:=calc
  _≤ ∑ i,μ.real (c i):=probUnionFin _ _
  _≤ ∑ _i:ι,δ:=k4 fun i _=>tail i
  _=_:=by simp
 refine (probMono (μ:=μ) (s₂:=(⋃ i∈(univ:FSet ι),c i)∪a) ?_
  (measFinite _ _)).trans ((probUnion _ _).trans (k62 ub d))
 rintro G ⟨i,hi,w,hw,realized⟩
 by_cases big:∃ j,K<(f G j).card
 · obtain ⟨j,hj⟩:=big
   exact k80 (k48.mpr ⟨j,k2 _,hj⟩)
 push Not at big
 refine k81 ⟨?_,(i,w),k8.mpr ⟨i,hi,k6 _ (k0.mpr
  ⟨hw,fun _ h=>realized (k125.mp h).1⟩)⟩,realized⟩
 have k:(F G).card≤b*K:=calc
  _≤ ∑ j∈queries G,((f G j).image (Prod.mk j)).card:=k7
  _≤ ∑ _j∈queries G,K:=k4 fun j _=>k11.trans (big j)
  _≤_:=by simp [natMulR K (size G)]
 calc
  _ = ∑ _j∈F G,(t:ℝ)^l:=by
   apply k132 rfl
   intro j hj
   obtain ⟨i,_,hj⟩:=k8.mp hj
   obtain ⟨v,hv,rfl⟩:=k1.mp hj
   rw [show (W (i,v) \ seen).card=l from fresh i v (k0.mp hv).1]
  _≤_:=by
   rw [sum_const,nsmul_eq_mul]
   exact mulRight (by exact_mod_cast k) (k64 t.property.1 _)
end
section
theorem s116 {V:Type} {p q:ℕ} (old:SGraph V)
 (first last:Root p q) (different:first≠last) (hf:first.1.val=0)
 (base:s4 last→V) (center z:V) (U level primed:Set V)
 (newVertex:z∉level) (root:base ⟨first,different⟩∉primed)
 (neighbors:∀ v∈U,old.Adj v center→v∉level→v∈primed)
 (cut:∀ v∈U,∀ w∈insert (base ⟨first,different⟩) U,
  old.Adj v w→(v∈primed↔w∈primed)):
 ¬ (z∈endpointSet old U last base∧old.Adj z center):=by
 rintro ⟨⟨f,ho,inside,_,_,att,path⟩,adj⟩
 have b:=(cut _ (inside first.1) _ (k80 rfl) (att ⟨first,different⟩)).not.mpr root
 have a (i:ℕ) (hi:i<p):f ⟨i,hi⟩∉primed:=by
  induction i with
  | zero=> simpa only [show (⟨0,hi⟩:Fin p)=first.1 from k84 hf.symm] using b
  | succ i ih =>
    exact (cut _ (inside _) _ (k81 (inside _)) (path ⟨i,by omega⟩)).not.mp (ih (by omega))
 apply a _ last.1.isLt
 rw [ho]
 exact neighbors z (ho ▸ inside last.1) adj newVertex
end
section
namespace Tower
open Finset MeasureTheory
def HasIndexedChain {k n m:ℕ} (hm:0< m) (g:Gadgets k) (G:SGraph (Fin n)):Prop:=
 ∃ (a:Fin k→Fin n) (x:Fin m→Fin n) (w:{j:Fin m // 0< j.val}→Fin n),
  k53 a ∧
  (∀ y,inDom g G a y↔∃ j,y=x j) ∧
  (∀ y,inE g G a y↔∃ j,w j=y) ∧
  (∀ i j,Rrel g G a (x i) (w j)↔j.val≤ i) ∧
  (levelSet g G a (x ⟨0,hm⟩)).card=1 ∧
  ∀ i j:Fin m,j.val=i.val+1→∀ S⊆levelSet g G a (x i),
   ∃! v,v∈levelSet g G a (x j)∧∀ z∈levelSet g G a (x i),Rrel g G a v z↔z∈S
theorem s75 {p q:ℕ} (hp:0<p) (hpq:p<q)
 (cop:p.Coprime q) (hα:0<(p:ℝ)/q) (s t:Root p q) (hst:t≠s):
 ∃ M:ℕ,∀ m≥M,∀ hm:0< m,
  let g:=pathGadgets s t
  let n:=scale q m
  let μ:=sparseRG n ((p:ℝ)/q) hα
  μ.real {G | ¬ ∃ a,valid g G a}≤5*(n:ℝ)⁻¹+μ.real {G | ¬ HasIndexedChain hm g G}:=by
 obtain ⟨M,good⟩:=s24 hp hpq cop hα s t hst
 refine ⟨M,fun m hM hm=>?_⟩
 intro g n μ
 have:ProbMeas μ:=by dsimp [μ,sparseRG]; infer_instance
 let b:={G:SGraph (Fin n) | ¬ (u177 g m G∧s205 g m G)}
 refine (probMono (μ:=μ) (s₂:=b∪{G | ¬ HasIndexedChain hm g G}) ?_
  (measFinite _ _)).trans ((probUnion _ _).trans (k62 (good m hM) k72))
 intro G none
 by_cases ok:u177 g m G∧s205 g m G
 · right
   rintro ⟨a,x,w,ha,hx,hw,order,one,rep⟩
   apply none
   refine ⟨a,s250 ha hm ok.1 x w (fun i=>levelSet g G a (x i)) (Rrel g G a)
    hx hw order (fun _ _=>Iff.rfl) (fun _=>rfl) one rep (fun _ _ _ _ _ _ _=>Iff.rfl) ?_⟩
   exact fun i=>(s244 s t G ok.2).1 a ha (x i)
 · exact k80 ok
end Tower
end
section
namespace Tower
open Finset MeasureTheory
theorem s21 {p q n N L:ℕ} (s t:Root p q) (h:UnitI)
 (a:Fin (fcard (Parameters s t))→Fin n) (ha:k53 a)
 (V P Q B S:FSet (Fin n)) (pV:P⊆V) (vq:k57 V Q) (pb:k57 P B)
 (hV:(V:Set _)⊆(k46 a)ᶜ) (hQ:(Q:Set _)⊆(k46 a)ᶜ)
 (U:Set (Fin n)) (vu:(V:Set _)⊆U) (qu:(Q:Set _)⊆U)
 (unB:∀ z∈B,¬ named a z) (hS:S⊆B) (ε:ℝ) (hε:0≤ε):
 let c:=s193 s t a
 let A (G:SGraph (Fin n)):=(endpointSet G V t (levelRoots s t a)).toFinset∩P
 let W G z:=(endpointSet G Q s (fun j=>c (s192 s t a) z j.val)).toFinset
 let u G:=(1-(h:ℝ))^((B \ S).biUnion (W G)).card *
  ∏ z∈S,(1-(1-(h:ℝ))^(s156 B (W G) z).card)
 (k78 (Fin n) h).real {G |
  ((N+B.card*L:ℕ):ℝ)≤u G*(A G).card/2∧k113 (-u G*(A G).card/8)≤ε ∧
  (∀ z∈B,((A G).filter (fun v=>pathInside G U (c v z)∧¬ pathInside G Q (c v z))).card≤L) ∧
  (((endpointSet G U t (levelRoots s t a)).toFinset).filter (fun v =>
   B.filter (fun z=>pathInside G U (c v z))=S)).card≤N}≤ε:=by
 classical
 intro c A W u
 let b z (j:s4 s):=c (s192 s t a) z j.val
 have f z (hz:z∈B) j:b z j∉P:=by
  dsimp only [b,c,s193]
  split_ifs with hj ht
  · exact k115 (j.property hj)
  · exact fun hz'=>k25.mp pb hz' hz
  · exact fun hv=>hV (pV hv) ⟨_,rfl⟩
 have e:=s19 (I:=N+B.card*L) h P Q V (vq.mono_left pV) vq t s
  (levelRoots s t a) (fun _ hv=>hQ hv ⟨_,rfl⟩) B S hS b f ε hε
 refine (probMono (μ:=k78 (Fin n) h) ?_ (measFinite _ _)).trans e
 rintro G ⟨abundant,budget,lost,low⟩
 refine ⟨abundant,budget,?_⟩
 have d:=s20 s t a ha G V P Q B S hV U vu qu (vq.mono_left pV) pb unB L lost
 refine k68 ?_ (d.trans ?_)
 · apply k3
   intro v hv
   simpa only [k0,b,c] using hv
 apply Nat.add_le_add_right
 refine (k3 ?_).trans low
 intro v hv
 obtain ⟨hv,hs⟩:=k0.mp hv
 refine k0.mpr ⟨hv,?_⟩
 ext z
 exact ⟨fun hz=>(hs z (k0.mp hz).1).1 (k0.mp hz).2,
  fun hz=>k0.mpr ⟨hS hz,(hs z (hS hz)).2 hz⟩⟩
end Tower
end
section
open Finset
end
section
open Finset MeasureTheory
namespace Tower
end Tower
end
section
namespace Tower
open MeasureTheory Finset
theorem s217 {p q:ℕ} (hp:0<p) (hpq:p<q)
 (hα:0<(p:ℝ)/q) (k:ℕ):∃ m₀:ℕ,∀ m≥ m₀,
 let D:=zd (m-1)
 let e:=8*D^10
 let R:=2^e
 let n:=R^q
 let N:ℕ:=2^(e*p-D^4)
 let H:=4*R^p
 let M:=2^(4*D^10)
 let Z:=M*R^p
 let u:=sparseP n ((p:ℝ)/q) hα
 let ε:=(2:ℝ)⁻¹^((e*q)*(k+D+4))
 Z*M≤n∧k+zd (m-2)+p*H*(zd (m-2)+1)<Z ∧
  (∀ b≤zd (m-2),(1-((N:ℝ)*(u:ℝ))^(2^b)*(1-(u:ℝ))^H)^M≤ε) ∧
  ((n^k*((zd (m-2)+1)*n^(zd (m-2)))*Z:ℕ):ℝ)*ε≤(n:ℝ)⁻¹:=by
 obtain ⟨m₀,poly⟩:=s76
  (8*q*(k+5)+k+8*p+3) 11
 refine ⟨m₀+12,fun m hm=>?_⟩
 intro D e R n N H M Z u ε
 have mD:m≤D:=u78 m (by omega)
 have D1:1≤D:=by omega
 have d:2^zd (m-2)=D:=by
  change zd ((m-2)+1)=zd (m-1)
  congr 1; omega
 have bd:zd (m-2)≤D:=d ▸ (show _<_ from ltTwoPow).le
 have J:D≤D^10:=lePow (by decide) _
 have I:D≤D^11:=lePow (by decide) _
 have d4:D^4≤D^10:=natPowR D1 (by decide)
 have d5:D^4*D≤D^10:=by
  rw [← k61]
  exact natPowR D1 (by decide)
 have A:0<e:=by dsimp [e]; positivity
 have K:e≤e*p:=leMulR _ hp
 have t:D^4≤e*p:=by dsimp [e] at *; omega
 have i:0<n:=by dsimp [n,R]; positivity
 have rp:0<R^p:=by dsimp [R]; positivity
 have mp:0<M:=by dsimp [M]; positivity
 have rM:M*M=R:=by dsimp [M,R,e]; rw [← k60]; congr 1; omega
 have w:Z*M≤n:=calc
  _=R^p*(M*M):=by dsimp [Z]; ring
  _=R^(p+1):=by rw [rM,k61]
  _≤_:=natPowR (by dsimp [R]; positivity) hpq
 have r:=poly D (by omega)
 have h2:2^D≤M:=natPowR (by decide) (by omega:D≤4*D^10)
 have c:(k+8*p+3)*D≤M:=(natMul (by omega) I).trans (r.trans h2)
 have kD:k≤k*D:=leMulR _ D1
 have x:k+zd (m-2)+4*p*(zd (m-2)+1)<M:=by
  simp only [k30] at c
  nlinarith only [c,kD,bd,D1,natMulL (4*p) bd,leMulR (4*p) D1]
 have g:k+zd (m-2)+p*H*(zd (m-2)+1)<Z:=calc
  _≤(k+zd (m-2)+4*p*(zd (m-2)+1))*R^p:=by
   dsimp [H]; nlinarith only [leMulR (k+zd (m-2)) rp]
  _<_:=Nat.mul_lt_mul_of_pos_right x rp
 let T:=2^(e*p-1)
 have v:2*T=R^p:=by
  dsimp [T,R]; rw [← k59,← pow_succ',subAdd (k37 A hp)]
 have tn:(u:ℝ)=((R:ℝ)^p)⁻¹:=s212 R p q (by omega) hα
 have hT:(T:ℝ)*(u:ℝ)=1/2:=by
  rw [tn,← k27,← v,k36,k33]
  have:(T:ℝ)≠0:=by dsimp [T]; positivity
  field_simp
 have z:(1/2:ℝ)≤(1-(u:ℝ))^T:=by
  have h:=one_add_mul_le_pow (show (-2:ℝ)≤ -(u:ℝ) by linarith [u.property.2]) T
  rw [← sub_eq_add_neg,mul_neg,hT] at h
  linarith
 have j:(2:ℝ)⁻¹^8≤(1-(u:ℝ))^H:=by
  have h8:H=T*8:=by dsimp [H]; rw [← v]; omega
  rw [h8,k59]
  exact powLeft (by norm_num) (by simpa only [k138] using z) _
 have E:N*2^(D^4)=R^p:=by
  dsimp [N,R]; rw [← k59,← k60,subAdd t]
 have nu:(N:ℝ)*(u:ℝ)=(2:ℝ)⁻¹^(D^4):=by
  rw [tn,← k27,← E,k36,k27,k33,k145]
  have:(N:ℝ)≠0:=by dsimp [N]; positivity
  field_simp; norm_cast
 have C:e*q*(k+D+4)≤2^D:=calc
  _≤e*q*((k+5)*D):=natMulL _ (by nlinarith only [kD,D1])
  _=(8*q*(k+5))*D^11:=by dsimp [e]; ring
  _≤_:=(natMulR _ (by omega)).trans r
 have o:2^(D^4*D+8)*(e*q*(k+D+4))≤M:=calc
  _≤2^(D^4*D+8)*2^D:=natMulL _ C
  _=2^(D^4*D+8+D):=(k60 _ _ _).symm
  _≤_:=natPowR (by decide) (by omega:D^4*D+8+D≤4*D^10)
 refine ⟨w,g,?_,?_⟩
 · intro b hb
   have bb:2^b≤D:=(natPowR (by decide) hb).trans_eq d
   have a:0≤1-(u:ℝ):=k134.mpr u.property.2
   have F:(1-(u:ℝ))^H≤1:=k144 a (by linarith [u.property.1])
   rw [nu,← k59]
   have G:(2:ℝ)⁻¹^(D^4*D+8)≤(2:ℝ)⁻¹^(D^4*2^b)*(1-(u:ℝ))^H:=by
    rw [k60]
    exact mul_le_mul (powAnti (by norm_num) (by norm_num) (natMulL _ bb))
     j (by positivity) (by positivity)
   have f:=s121
    (by positivity:0<2^(D^4*D+8)) o
   push_cast at f
   rw [← k145] at f
   exact (powLeft (k134.mpr ((mul_le_mul
    (k144 (by norm_num:(0:ℝ)≤2⁻¹) (by norm_num)) F
    (k64 a _) zero_le_one).trans_eq (k150 _))) (sub_le_sub_left G _) M).trans f
 · have B:Z≤n:=(leMulR _ mp).trans w
   have dn:zd (m-2)+1≤n:=calc
    _≤D:=d ▸ ltTwoPow
    _≤2^D:=(show _<_ from ltTwoPow).le
    _≤M:=h2
    _≤Z:=leMulR _ rp
    _≤n:=B
   have y:n^k*((zd (m-2)+1)*n^(zd (m-2)))*Z≤n^(k+D+2):=calc
    _≤n^k*(n*n^D)*n:=natMul (natMulL _ (natMul dn
     (natPowR i bd))) B
    _=_:=by rw [k60,k60]; ring
   have ne:(n:ℝ)=(2:ℝ)^(e*q):=by simp [n,R,← k59]
   have ep:ε=((n:ℝ)^(k+D+4))⁻¹:=by dsimp [ε]; rw [ne,k145,k59]
   rw [ep,← div_eq_mul_inv]
   have nr:(0:ℝ)<n:=by exact_mod_cast i
   rw [k146 (k66 nr _),← div_eq_inv_mul,k147 nr]
   exact_mod_cast (show n^k*((zd (m-2)+1)*n^(zd (m-2)))*Z*n≤n^(k+D+4) from
    (natMulR n y).trans (by
     rw [← k61]; exact natPowR i (by omega)))
end Tower
end
section
namespace Tower
open Finset MeasureTheory
theorem s22 {p q n N L D H C lo overlap base:ℕ}
 (s t:Root p q) (h:UnitI)
 (a:Fin (fcard (Parameters s t))→Fin n) (ha:k53 a)
 (V P Q B S:FSet (Fin n)) (pV:P⊆V) (vq:k57 V Q) (pb:k57 P B)
 (hV:(V:Set _)⊆(k46 a)ᶜ) (hQ:(Q:Set _)⊆(k46 a)ᶜ)
 (U:Set (Fin n)) (vu:(V:Set _)⊆U) (qu:(Q:Set _)⊆U)
 (unB:∀ z∈B,¬ named a z) (hS:S⊆B) (hD:B.card≤D)
 (hH:0<H) (hC:0<C) (ht:(h:ℝ)=((2*H:ℕ):ℝ)⁻¹)
 (sizes:2*H≤(lo-D*overlap)*C) (good:Set (SGraph (Fin n))):
 let μ:=k78 (Fin n) h
 let c:=s193 s t a
 let A (G:SGraph (Fin n)):=(endpointSet G V t (levelRoots s t a)).toFinset∩P
 let W G z:=(endpointSet G Q s (fun j=>c (s192 s t a) z j.val)).toFinset
 let weight:=((256*((C:ℝ)+1))^D)⁻¹
 (∀ G∈good,base≤(A G).card∧(∀ z∈B,lo≤(W G z).card∧(W G z).card≤8*H) ∧
  (∀ i∈B,∀ j∈B,i≠j→(W G j∩W G i).card≤overlap) ∧
  ∀ z∈B,((A G).filter (fun v=>pathInside G U (c v z)∧¬ pathInside G Q (c v z))).card≤L) →
 ((N+D*L:ℕ):ℝ)≤weight*base/2 →
 μ.real {G | G∈good∧(((endpointSet G U t (levelRoots s t a)).toFinset).filter (fun v =>
  B.filter (fun z=>pathInside G U (c v z))=S)).card<N}≤k113 (-weight*base/8):=by
 classical
 intro μ c A W weight budgets size
 have d:=s21 (N:=N) (L:=L) s t h a ha V P Q B S pV vq pb hV hQ U vu qu unB hS
  (k113 (-weight*base/8)) (Real.exp_nonneg _)
 refine (probMono (μ:=μ) ?_ (measFinite _ _)).trans d
 rintro G ⟨hg,hbad⟩
 obtain ⟨ab,ends,shared,cross⟩:=budgets G hg
 let u:=(1-(h:ℝ))^((B \ S).biUnion (W G)).card *
  ∏ z∈S,(1-(1-(h:ℝ))^(s156 B (W G) z).card)
 have f:((B \ S).biUnion (W G)).card≤8*D*H:=calc
  _≤ ∑ j∈B \ S,(W G j).card:=k7
  _≤ ∑ _∈B \ S,8*H:=k4 fun j hj=>(ends j (k5.mp hj).1).2
  _≤_:=by
   simp only [sum_const,nsmul_eq_mul]
   have k:=(k3 (sdiff_subset:B \ S⊆B)).trans hD
   exact (natMulR (8*H) k).trans_eq (by ring)
 have g z (hz:z∈S):2*H≤(s156 B (W G) z).card*C:=by
  have w:=(ends z (hS hz)).1
  have r:=s159 B (W G) z overlap (fun i hi hij=> shared i hi z (hS hz) hij)
  have er:=natMulR overlap ((k3 (erase_subset z B)).trans hD)
  exact sizes.trans (natMulR C (by omega))
 have b:weight≤u:=by
  simpa only [u,weight,ht] using s214 S (fun z=>(s156 B (W G) z).card)
   _ H C D hH hC f ((k3 hS).trans hD) g
 have o:weight*base≤u*(A G).card:=mul_le_mul b (by exact_mod_cast ab)
  (castPos base) ((show 0≤weight by dsimp [weight]; positivity).trans b)
 refine ⟨?_,Real.exp_le_exp.mpr (by change -u*↑(A G).card/8≤_; linarith),cross,hbad.le⟩
 have e:=Nat.add_le_add_left (natMulR L hD) N
 exact (show ((N+B.card*L:ℕ):ℝ)≤((N+D*L:ℕ):ℝ) by exact_mod_cast e).trans (size.trans (by
  change weight*base/2≤u*↑(A G).card/2; linarith))
end Tower
end
section
open Finset MeasureTheory
theorem s40 {p q:ℕ} (hp:0<p) (hq:0<q) (k:ℕ):
 ∃ m₀:ℕ,∀ m≥ m₀,
 let D:=zd (m-1)
 let e:=8*D^10
 let R:=2^e
 let n:ℕ:=R^q
 let K:ℕ:=2^(2*D^2)
 let L:ℕ:=2^(D^2)
 let r:=e*q*(k+2)
 let H:=(4*r*q+2*q+3)^p
 let τ:ℕ:=2^(e*p-(2*p+1)*D^2)
 H^2*K^(p+1)≤R∧R^p=τ*K^p*L ∧
  ∀ v w prob:ℝ,0≤ v→0≤w→v*K≤n→w*K≤2*n →
  (τ:ℝ)^r*prob≤(v^p*((R:ℝ)^p)⁻¹^(q-1)*(p*w/n+H/R)+
   ((R:ℝ)^p/R)*H*H)^r→prob≤((n:ℝ)^(k+2))⁻¹:=by
 let c:=32*q*(k+2)*q+2*q+3
 obtain ⟨m₀,poly⟩:=s76 (c^(p*2)) (10*(p*2))
 refine ⟨m₀+4*p+10,fun m hm=>?_⟩
 intro D e R n K L r H τ
 have md:m≤D:=u78 m (by omega)
 have d1:1≤D:=by omega
 have x:1≤D^10:=onePow _ _ d1
 have y:D^2*D≤D^10:=by rw [← k61]; exact natPowR d1 (by decide)
 have d2:D≤D^2:=lePow (by decide) _
 have f:2*(p+1)≤D:=by omega
 have a:2*D^2*(p+1)≤D^10:=
  (show 2*D^2*(p+1)≤D^2*D by nlinarith only [natMulL (D^2) f]).trans y
 have u:4*r*q+2*q+3≤ c*D^10:=by
  dsimp [r,e,c]; nlinarith only [leMulR (2*q+3) x]
 have hb:H^2≤2^D:=calc
  _≤(c*D^10)^(p*2):=by dsimp [H]; rw [← k59]; exact Nat.pow_le_pow_left u _
  _=c^(p*2)*D^(10*(p*2)):=by rw [k137,← k59 D 10]
  _≤_:=poly D (by omega)
 have b:H^2*K^(p+1)≤R:=calc
  _≤2^D*K^(p+1):=natMulR _ hb
  _=2^(D+2*D^2*(p+1)):=by dsimp [K]; rw [← k59,k60]
  _≤_:=by
   apply natPowR (by decide)
   dsimp [e]
   have d:=lePow (by decide:10≠0) D
   omega
 have t:(2*p+1)*D^2≤e*p:=by
  have h:=leMulR e hp
  dsimp [e] at h ⊢; nlinarith only [h,a]
 have o:R^p=τ*K^p*L:=by
  dsimp [τ,K,L,R]; rw [← k59,← k59,← k60,← k60]
  congr 1; have eq:=subAdd t
  nlinarith only [eq]
 refine ⟨b,o,?_⟩
 intro v w prob hv hw vs ws moment
 have hR:(0:ℝ)<R:=by dsimp [R]; positivity
 have hK:1≤K:=onePow _ _ (by decide)
 have hL:(0:ℝ)<L:=by dsimp [L]; positivity
 have hH:1≤H:=onePow _ _ (by omega)
 have g:=s223 (p:=p) (r:=r) (K:=(K:ℝ)) (H:=(H:ℝ)) (τ:=(τ:ℝ)) (prob:=prob) hq hR
  (by exact_mod_cast hK) hL hv hw (by exact_mod_cast hH)
  (by simpa only [n,k27] using vs) (by simpa only [n,k27] using ws)
  (by exact_mod_cast b) (by exact_mod_cast o.le)
  (by simpa only [n,k27] using moment)
 have j:2*(2*p+2)≤L:=(show 2*(2*p+2)≤D^2 by omega).trans ((show D^2<2^(D^2) from ltTwoPow).le)
 have z:K=L*L:=by dsimp [K,L]; rw [← k60]; congr 1; omega
 have i':((2*(p:ℝ)+2)*L)/K≤(1:ℝ)/2:=by
  rw [div_le_div_iff₀ (by exact_mod_cast (show 0<K by omega)) (by norm_num),k150,z,k36]
  have sr:2*(2*(p:ℝ)+2)≤L:=by exact_mod_cast j
  nlinarith only [mulRight sr hL.le]
 have A:(2:ℝ)⁻¹^r=((n:ℝ)^(k+2))⁻¹:=by
  dsimp [n,R,r]; push_cast; rw [k145,k59,k59]
 exact g.trans ((powLeft (by positivity) (by simpa only [k138] using i') _).trans_eq A)
end
section
namespace Tower
open Finset MeasureTheory
private theorem s85 {p q n:ℕ} (s t:Root p q)
 (a:Fin (fcard (Parameters s t))→Fin n) (ha:k53 a):
 ∃ f:Root p q→Fin n,k53 f∧k46 f⊆k46 a ∧
  ∀ j:s4 t,f j.val=levelRoots s t a j:=by
 let c (j:Root p q):Parameters s t:=
  if h:j=t then .inr (.inr (.inr false)) else .inl ⟨j,h⟩
 let b:=k55 (Parameters s t)
 refine ⟨fun j=>a (b (c j)),?_,?_,?_⟩
 · apply ha.comp (b.injective.comp ?_)
   intro i j eqn
   dsimp only [c] at eqn
   split_ifs at eqn <;> first | subst_vars; rfl | contradiction | exact k56 k117 (k51.inj eqn)
 · rintro _ ⟨j,rfl⟩
   exact ⟨_,rfl⟩
 · intro j
   simp [c,b,levelRoots,j.property]
theorem s113 {p q R:ℕ} (hp:0<p) (hpq:p≤q)
 (cop:p.Coprime q) (hR:1≤R) (hα:0<(p:ℝ)/q)
 (s t:Root p q) (hs:s.1.val=0) (ht:t.1.val=p-1) (hst:t≠s)
 (a:Fin (fcard (Parameters s t))→Fin (R^q)) (ha:k53 a)
 (b:Fin (R^q)) (unb:¬ named a b) (V:FSet (Fin (R^q))) (r τ:ℕ):
 let U:=(k46 a)ᶜ
 let c:=s193 s t a
 let H:=(4*(r:ℝ)*q+2*q+3)^p
 let h:=((R:ℝ)^p)⁻¹
 let μ:=sparseRG (R^q) ((p:ℝ)/q) hα
 (τ:ℝ)^r*μ.real {G | τ≤(((endpointSet G ((V:Set _)∩U) t (levelRoots s t a)).toFinset).filter
  (fun z=>pathInside G U (c z b)∧¬ pathInside G (U \ (V:Set _)) (c z b))).card} ≤
  ((V.card:ℝ)^p*h^(q-1)*(p*V.card/(R:ℝ)^q+H/R)+((R:ℝ)^p/R)*H*H)^r:=by
 intro U c H h μ
 obtain ⟨f,inj,names,ag⟩:=s85 s t a ha
 have hb:b∉k46 f:=fun h=>by
  obtain ⟨i,hi⟩:=names h
  exact unb ⟨i,hi.symm⟩
 have e:(fun j:s4 t=>f j.val)=levelRoots s t a:=funext ag
 have d:=s41 hp hpq cop hR hα t s t hs ht f inj b hb
  (fun z=>c z b) (fun _=>by simp [c,s193]) (fun _=>by simp [c,s193,hst])
  (k46 a) names V V r τ
 rw [e] at d
 have:ProbMeas μ:=by dsimp [μ,sparseRG]; infer_instance
 refine (mulLeft (probMono (μ:=μ) ?_ (measFinite _ _))
  (k64 (castPos τ) r)).trans d
 intro G count
 refine count.trans (k3 (filter_subset_filter _ ?_))
 intro z hz
 apply k47.mpr
 refine s56 G ?_ t _ (k47.mp hz)
 intro v hv
 refine ⟨hv.1,fun eqn=>hv.2 ?_⟩
 rw [Set.mem_singleton_iff.mp eqn]
 exact names ⟨t,rfl⟩
theorem s243 {p q:ℕ} (hp:0<p) (hpq:p<q)
 (cop:p.Coprime q) (hα:0<(p:ℝ)/q) (s t:Root p q)
 (hs:s.1.val=0) (ht:t.1.val=p-1) (hst:t≠s):
 let k:=fcard (Parameters s t)
 ∃ m₀:ℕ,∀ m≥ m₀,
 let D:=zd (m-1)
 let e:=8*D^10
 let R:=2^e
 let n:=R^q
 let K:=2^(2*D^2)
 let τ:=2^(e*p-(2*p+1)*D^2)
 ∀ V:FSet (Fin n),V.card*K≤n →
 (sparseRG n ((p:ℝ)/q) hα).real {G |
  ∃ (a:Fin k→Fin n) (b:Fin n),k53 a∧¬ named a b ∧
   let U:=(k46 a)ᶜ
   let c:=s193 s t a
   τ≤(((endpointSet G ((V:Set _)∩U) t (levelRoots s t a)).toFinset).filter (fun z =>
    pathInside G U (c z b)∧¬ pathInside G (U \ (V:Set _)) (c z b))).card}≤(n:ℝ)⁻¹:=by
 classical
 intro k
 obtain ⟨m₀,est⟩:=s40 hp (hp.trans hpq) k
 refine ⟨m₀,fun m hm=>?_⟩
 intro D e R n K τ V thin
 let μ:=sparseRG n ((p:ℝ)/q) hα
 let r:=e*q*(k+2)
 let I:=(Fin k→Fin n) × Fin n
 let d (i:I):={G:SGraph (Fin n) | k53 i.1∧¬ named i.1 i.2 ∧
  let U:=(k46 i.1)ᶜ
  let c:=s193 s t i.1
  τ≤(((endpointSet G ((V:Set _)∩U) t (levelRoots s t i.1)).toFinset).filter (fun z =>
   pathInside G U (c z i.2)∧¬ pathInside G (U \ (V:Set _)) (c z i.2))).card}
 obtain ⟨_,_,arith⟩:=est m hm
 have nr:(0:ℝ)<n:=by dsimp [n,R]; positivity
 have f (i:I):μ.real (d i)≤((n:ℝ)^(k+2))⁻¹:=by
  by_cases ok:k53 i.1∧¬ named i.1 i.2
  · have h:=s113 (R:=R) hp hpq.le cop (onePow _ _ (by decide)) hα
      s t hs ht hst i.1 ok.1 i.2 ok.2 V r τ
    have ve:(V.card:ℝ)*K≤n:=by exact_mod_cast thin
    apply arith V.card V.card _ (by positivity) (by positivity) ve (by linarith)
    simpa only [d,ok.1,ok.2,not_false_eq_true,true_and,r,μ,n,τ,e,D,R,k27,Nat.cast_add,k36,k33]
     using h
  · have g:d i = ∅:=Set.eq_empty_iff_forall_notMem.mpr fun _ hh=>ok ⟨hh.1,hh.2.1⟩
    simp [g,show 0≤((n:ℝ)^(k+2))⁻¹ by positivity]
 have:ProbMeas μ:=by dsimp [μ,sparseRG]; infer_instance
 calc
  _≤μ.real (⋃ i∈(univ:FSet I),d i):=by
   refine probMono (μ:=μ) ?_ (measFinite _ _)
   rintro G ⟨a,b,h⟩
   exact k48.mpr ⟨(a,b),k2 _,h⟩
  _≤ ∑ i:I,μ.real (d i):=probUnionFin _ _
  _≤ ∑ _:I,((n:ℝ)^(k+2))⁻¹:=k4 fun i _=>f i
  _=_:=by simp [I,k61]; field_simp
end Tower
end
section
open Finset
theorem s235 {p q:ℕ} (hp:0<p) (d C k:ℕ):
 ∃ m₀:ℕ,∀ m≥ m₀,
 let D:=zd (m-1)
 let e:=8*D^10
 let R:=2^e
 let K:=2^(2*D^2)
 let τ:=2^(e*p-(2*p+1)*D^2)
 let N:=2^(e*p-D^4)
 let A:=(R/(2^d*(2*K)))^p
 N≤τ∧e*q*(k+2*D+6)≤τ∧16*(256*(C+1))^D*(D+1)*τ≤A:=by
 let w:=256*(C+1)
 obtain ⟨m₀,poly⟩:=s76 (8*q*(k+8)) 11
 refine ⟨m₀+w+(d+1)*p+2*p+20,fun m hm=>?_⟩
 intro D e R K τ N A
 have md:m≤D:=u78 m (by omega)
 have dp:0<D:=by omega
 have d2:D≤D^2:=lePow (by decide) _
 have d3:D^2*D≤D^4:=by rw [← k61]; exact natPowR dp (by decide)
 have d4:D^4≤D^10:=natPowR dp (by decide)
 have g:(2*p+1)*D^2≤D^4:=
  (natMulR (D^2) (by omega:2*p+1≤D)).trans (by simpa [k28] using d3)
 have ed:D^10≤e:=by dsimp [e]; omega
 have d1:D≤D^10:=lePow (by decide) _
 have ep:e≤e*p:=leMulR _ hp
 have τpos:0<τ:=by dsimp [τ]; positivity
 have τpow:2^D≤τ:=by
  apply natPowR (by decide)
  dsimp [e] at ep ⊢
  omega
 have b:e*q*(k+2*D+6)≤2^D:=calc
  _≤e*q*((k+8)*D):=natMulL _ (by nlinarith only [leMulR k dp,dp])
  _=8*q*(k+8)*D^11:=by dsimp [e]; ring
  _≤_:=poly D (by omega)
 refine ⟨natPowR (by decide) (Nat.sub_le_sub_left g _),b.trans τpow,?_⟩
 let a:=d+1+2*D^2
 have ad:a≤e:=by
  have dd:d+1≤D:=by
   have h:=leMulR (d+1) hp
   omega
  have d2':D^2≤D^10:=natPowR dp (by decide)
  dsimp [a,e]; omega
 have f:2^d*(2*K)=2^a:=by
  dsimp [a,K]; rw [k60,k61]; ring
 have i:A=2^((e-a)*p):=by
  dsimp [A,R]; rw [f,Nat.pow_div ad (by decide:0<2),← k59]
 have j:4+w*D+D+(e*p-(2*p+1)*D^2)≤(e-a)*p:=by
  have h1:=subAdd (g.trans (d4.trans (ed.trans ep)))
  have h2:=Nat.mul_sub_right_distrib e a p
  have h3:=subAdd (natMulR p ad)
  have h4:=natMulR D (by omega:w+2≤D)
  have h5:=leMulR ((d+1)*p+4) dp
  have h6:(d+1)*p+4≤D:=by omega
  dsimp [a] at *
  nlinarith only [h1,h2,h3,h4,h6]
 have c:w≤2^w:=ltTwoPow.le
 calc
  _≤2^4*(2^w)^D*2^D*τ:=natMulR τ (natMul
   (natMulL 16 (Nat.pow_le_pow_left c _)) ltTwoPow)
  _=2^(4+w*D+D+(e*p-(2*p+1)*D^2)):=by simp only [τ,k60,k59]
  _≤_:=i ▸ natPowR (by decide) j
end
section
namespace Tower
open Finset MeasureTheory
private theorem s210 {Ω:Type*} [MeasurableSpace Ω] (μ:Measure Ω) [IsFiniteMeasure μ]
 {A B C D E F:Set Ω} {ε:ℝ} (ha:μ.real A≤ε) (hb:μ.real B≤ε)
 (hc:μ.real C≤ε) (hd:μ.real D≤ε) (he:μ.real E≤ε) (hf:μ.real F≤ε):
 ∃ good:Set Ω,μ.real goodᶜ≤6*ε∧∀ x∈good,
  x∉A∧x∉B∧x∉C∧x∉D∧x∉E∧x∉F:=by
 refine ⟨(A∪(B∪(C∪(D∪(E∪F)))))ᶜ,?_,?_⟩
 · rw [compl_compl]
   have a {U V:Set Ω} {u v:ℝ} (hu:μ.real U≤u) (hv:μ.real V≤ v):
    μ.real (U∪V)≤u+v:=(probUnion _ _).trans (k62 hu hv)
   exact (a ha (a hb (a hc (a hd (a he hf))))).trans_eq (by ring)
 · simp only [Set.mem_compl_iff,Set.mem_union,not_or]
   exact fun _ h=>h
set_option maxHeartbeats 3000000 in
theorem s23 {p q:ℕ} (hp:0<p) (hpq:p<q)
 (cop:p.Coprime q) (hα:0<(p:ℝ)/q) (s t:Root p q)
 (hs:s.1.val=0) (ht:t.1.val=p-1) (hst:t≠s):
 ∃ m₀:ℕ,∀ m≥ m₀,
 let n:=scale q m
 let D:=zd (m-1)
 let N:=2^(8*D^10*p-D^4)
 ∀ J:FSet (Fin n),4*(J.card+fcard (Parameters s t))*2^(2*D^2)≤n →
 ∃ good:Set (SGraph (Fin n)),
  (sparseRG n ((p:ℝ)/q) hα).real goodᶜ≤6*(n:ℝ)⁻¹ ∧
  ∀ a:Fin (fcard (Parameters s t))→Fin n,k53 a →
  ∀ B:FSet (Fin n),B.card≤zd (m-2)→(∀ z∈B,¬ named a z) →
  ∀ S⊆B,
  let U:=(k46 a)ᶜ \ (J:Set (Fin n))
  (sparseRG n ((p:ℝ)/q) hα).real
   {G | G∈good∧(((endpointSet G U t (levelRoots s t a)).toFinset).filter
    (fun v=>B.filter (fun z=>pathInside G U (s193 s t a v z))=S)).card<N} ≤
   ((n:ℝ)^(fcard (Parameters s t)+2*D+6))⁻¹:=by
 classical
 let k:=fcard (Parameters s t)
 obtain ⟨d,m₁,lb⟩:=s221 hp hpq.le cop hα t k
 obtain ⟨f,m₂,lw⟩:=s221 hp hpq.le cop hα s k
 obtain ⟨m₃,ub⟩:=s67 hp hpq.le cop hα t
 obtain ⟨m₄,uw⟩:=s67 hp hpq.le cop hα s
 obtain ⟨m₅,ov⟩:=s239 hp hpq.le cop hα s t hst
 obtain ⟨m₆,cross⟩:=s243 hp hpq cop hα s t hs ht hst
 let c:=(2^f*4)^p
 let C:=2*c
 obtain ⟨m₈,margin⟩:=s235 (q:=q) hp d C k
 refine ⟨m₁+m₂+m₃+m₄+m₅+m₆+m₈+8*k+4*c+f+20,fun m hm=>?_⟩
 intro n D N
 let b:=zd (m-2)
 let e:=8*D^10
 let R:=2^e
 let K:=2^(2*D^2)
 let τ:=2^(e*p-(2*p+1)*D^2)
 let M:=2^(4*D^10)
 let H:=2^(e*p-1)
 let lower:=(R/(2^d*(2*K)))^p
 let lo:=(R/(2^f*4))^p
 let overlap:=M*R^(p-1)
 let h:=sparseP n ((p:ℝ)/q) hα
 let μ:=k78 (Fin n) h
 have hn:0<n:=by dsimp [n,scale]; positivity
 have nr:(0:ℝ)<n:=by exact_mod_cast hn
 have dp:1≤D:=zd_pos _
 have md:m≤D:=u78 m (by omega)
 have mr:M*M=R:=by dsimp [M,R,e]; rw [← k60]; congr 1; omega
 have dn:D≤D^10:=lePow (by decide) _
 have bD:b≤D:=by
  have eqn:2^b=D:=by change zd ((m-2)+1)=zd (m-1); congr 1; omega
  exact (show b<2^b from ltTwoPow).le.trans_eq eqn
 have kk:2*D^2+1≤D^9:=by
  have le:=natPowR dp (by decide:3≤9)
  rw [k61 D 2] at le
  nlinarith only [le,natMulL (D^2) (by omega:3≤D),onePow 2 D dp]
 have k2:2*D^2≤D^10:=by
  have le:=natPowR dp (by decide:9≤10)
  omega
 have hq:0<q:=by omega
 have em:e≤e*q:=leMulR e hq
 have nd:n=2^(e*q):=(k59 2 e q).symm
 let g:=2^(e*q-2*D^2)
 have E:n=K*g:=by
  rw [nd]; dsimp [K,g]; rw [← k60]; congr 1; dsimp [e] at em ⊢; omega
 have ck:2*k≤g:=calc
  _≤D:=by omega
  _≤2^D:=ltTwoPow.le
  _≤_:=natPowR (by decide) (by dsimp [e] at em ⊢; omega:D≤e*q-2*D^2)
 have kpos:1≤K:=onePow _ _ (by decide)
 have kl:2≤K:=Nat.le_of_dvd (by dsimp [K]; positivity) (dvd_pow_self 2 (by positivity))
 have countn:g≤n:=E ▸ leMulL _ kpos
 intro J fit
 change 4*(J.card+k)*K≤n at fit
 have spare:4*(J.card+k)≤g:=by
  exact Nat.le_of_mul_le_mul_right (fit.trans_eq (E.trans (k28 _ _))) kpos
 have js:J⊆(univ:FSet (Fin n)):=subset_univ _
 have jc:J.card≤g:=by omega
 obtain ⟨V,jV,_,vcard⟩:=exists_subsuperset_card_eq js jc (by simpa using countn)
 let V₀:=V \ J
 let Q₀:=univ \ V
 have qcard:Q₀.card=n-g:=by simp [Q₀,card_sdiff,vcard]
 have packV:n≤2^(2*D^2+1)*(V₀.card-k):=by
  conv_lhs=>rw [E]
  rw [k61,show V₀.card=V.card-J.card from card_sdiff_of_subset jV,vcard]
  change K*g≤K*2*(g-J.card-k)
  rw [k77]
  exact natMulL K (by omega)
 have packQ:n≤2^2*(Q₀.card-k):=by
  have twice:2*g≤n:=E ▸ natMulR g kl
  rw [qcard]; omega
 have:ProbMeas μ:=by dsimp [μ]; infer_instance
 obtain ⟨good,good_err,reg⟩:=s210 μ
  (lb m (by omega) _ kk V₀ packV) (lw m (by omega) 2 (by change 2≤D^9; exact (by omega:2≤D).trans (lePow (by decide) D)) Q₀ packQ)
  (ub m (by omega)) (uw m (by omega)) (ov m (by omega))
  (cross m (by omega) V (by change V.card*K≤n; rw [vcard,E,k28]))
 have rpos:0<R:=by dsimp [R]; positivity
 have twoH:2*H=R^p:=by
  dsimp [H,R]; rw [← k59,← pow_succ',subAdd (k37 (by dsimp [e]; positivity) hp)]
 have hu:(h:ℝ)=((2*H:ℕ):ℝ)⁻¹:=by
  rw [twoH,k27]; exact s212 R p q hq hα
 have ffit:f+2≤e:=by dsimp [e]; omega
 have loc:lo*c=R^p:=by
  have denom:2^f*4=2^(f+2):=by rw [k60]; norm_num
  dsimp [lo,c,R]; rw [denom,Nat.pow_div ffit (by decide:0<2),← k137,← k60,subAdd ffit]
 have ovfit:2*D*overlap≤lo:=by
  have cc:2*c≤D:=by omega
  have dd:D^2≤M:=calc
   _≤2^(D^2):=ltTwoPow.le
   _≤_:=natPowR (by decide) (by omega:D^2≤4*D^10)
  have small:2*D*c≤M:=(show 2*D*c≤D^2 by nlinarith only [natMulR D cc]).trans dd
  have cp:0< c:=by dsimp [c]; positivity
  refine Nat.le_of_mul_le_mul_right ?_ cp
  rw [loc]
  calc
   _=(2*D*c)*(M*R^(p-1)):=by dsimp [overlap]; ring
   _≤_:=natMulR _ small
   _=R^p:=by rw [← k77,mr,← pow_succ',subAdd hp]
 have sizes:2*H≤(lo-D*overlap)*C:=by
  rw [twoH,← loc]; dsimp [C]
  rw [k29] at ovfit
  exact (natMulR c (by omega:lo≤(lo-D*overlap)*2)).trans_eq (by ring)
 obtain ⟨nτ,ellτ,margin₀⟩:=margin m (by omega)
 let w:=256*(C+1)
 let O:=e*q*(k+2*D+6)
 change N≤τ at nτ
 change O≤τ at ellτ
 change 16*w^D*(D+1)*τ≤lower at margin₀
 let base:=lower-D
 have τp:0<τ:=by dsimp [τ]; positivity
 have wpos:0<w^D:=by dsimp [w]; positivity
 have big:8*w^D*(D+1)*τ≤base:=by
  have bigD:D≤w^D*(D+1)*τ:=by
   have:=leMulL (D+1) wpos
   have:=leMulR (w^D*(D+1)) τp
   omega
  dsimp [base]; nlinarith only [margin₀,bigD,subAdd (by nlinarith only [margin₀,bigD]:D≤lower)]
 let o:=((256*((C:ℝ)+1))^D)⁻¹
 have Z:o=((w^D:ℕ):ℝ)⁻¹:=by simp [o,w]
 have num:N+D*τ≤(D+1)*τ:=by nlinarith only [nτ]
 have req:((N+D*τ:ℕ):ℝ)≤o*base/2:=by
  rw [Z,← div_eq_inv_mul,div_div,k147 (by positivity)]
  exact_mod_cast (show (N+D*τ)*(w^D*2)≤base from
   (natMulR _ num).trans (by nlinarith only [big]))
 have expcut:k113 (-o*base/8)≤(2:ℝ)⁻¹^O:=by
  have ℓ:O*(w^D*8)≤base:=calc
   _≤τ*(w^D*8):=natMulR _ ellτ
   _≤_:=by nlinarith only [big,leMulR (8*w^D*τ) (Nat.succ_pos D)]
  have Y:(O:ℝ)≤o*base/8:=by
   rw [Z,← div_eq_inv_mul,div_div,k147 (by positivity)]; exact_mod_cast ℓ
  calc
   _≤k113 (-(O:ℝ)):=Real.exp_le_exp.mpr (by linarith)
   _=(k113 1)⁻¹^O:=by rw [Real.exp_neg,k145,← Real.exp_nat_mul]; simp
   _≤_:=powLeft (by positivity) (inv_anti₀ (by norm_num) (by linarith [Real.add_one_le_exp (1:ℝ)])) _
 let δ:=(2:ℝ)⁻¹^O
 refine ⟨good,good_err,?_⟩
 intro a ha B hB unB S hS
 let A:=(k46 a)ᶜ \ (J:Set (Fin n))
 let ev:={G:SGraph (Fin n) | (((endpointSet G A t (levelRoots s t a)).toFinset).filter
  (fun v=>B.filter (fun z=>pathInside G A (s193 s t a v z))=S)).card<N}
 have each:μ.real (good∩ev)≤δ:=by
  let X:=univ.image a
  let V':=V₀ \ X
  let Q:=Q₀ \ X
  let P:=V' \ B
  let U:=(k46 a)ᶜ
  let I:=s193 s t a
  have vsub:(V':Set (Fin n))⊆(V:Set _)∩U:=by
   intro v hv
   refine ⟨(k5.mp (k5.mp hv).1).1,?_⟩
   rintro ⟨i,rfl⟩
   exact (k5.mp hv).2 (k6 a (Finset.mem_univ i))
  have qEq:(Q:Set (Fin n))=U \ (V:Set _):=by ext; simp [Q,Q₀,X,U,and_comm]
  have vn:(V':Set _)⊆U:=fun _ hv=>(vsub hv).2
  have qn:(Q:Set _)⊆U:=qEq ▸ Set.sdiff_subset
  have vq:k57 V' Q:=k25.mpr fun v hv hq=>(k5.mp (k5.mp hq).1).2 (vsub hv).1
  have vr:(V':Set _)⊆A:=fun _ hv=>⟨vn hv,(k5.mp (k5.mp hv).1).2⟩
  have qr:(Q:Set _)⊆A:=by
   intro v hv
   have hvq:v∈U \ (V:Set _):=by rw [← qEq]; exact hv
   exact ⟨qn hv,fun h=>hvq.2 (jV h)⟩
  have small:=s22 (N:=N) (L:=τ) (D:=D) (H:=H) (C:=C)
   (lo:=lo) (overlap:=overlap) (base:=base) s t h a ha V' P Q B S sdiff_subset vq sdiff_disjoint
   vn qn A vr qr unB hS (hB.trans bD) (by dsimp [H]; positivity) (by dsimp [C,c]; positivity) hu sizes good
  refine k68 ?_ expcut
  refine (probMono (μ:=μ) ?_ (measFinite _ _)).trans (small ?_ req)
  · intro G hG
    exact hG
  intro G hg
  obtain ⟨lowV,lowQ,_,high,shared,cr⟩:=reg G hg
  obtain ⟨f,hf,_,eq⟩:=s85 s t a ha
  let u:=(endpointSet G V' t (levelRoots s t a)).toFinset
  have bLow:lower≤u.card:=by
   apply k74
   intro Y
   apply lowV
   refine ⟨a,f,hf,?_⟩
   have eV:((V₀:Set _) \ k46 a)=(V':Set _):=by ext; simp [V',X]
   change (endpointSet G ((V₀:Set (Fin n)) \ k46 a) t (fun j=>f j.val)).toFinset.card<_
   rw [eV,funext eq,show 2^(2*D^2+1)=2*K from pow_succ' 2 _]
   exact Y
  have x:u⊆V':=by
   intro z hz
   obtain ⟨f,hz,hf,_⟩:=k47.mp hz
   exact hz ▸ hf t.1
  have bsz:base≤(u∩P).card:=by
   have id:u∩P=u \ B:=by
    ext z
    simp only [P,k125,k5]
    exact ⟨fun h=>⟨h.1,h.2.2⟩,fun h=>⟨h.1,x h.1,h.2⟩⟩
   rw [id,card_sdiff]
   exact tsub_le_tsub bLow ((k3 (inter_subset_left:B∩u⊆B)).trans (hB.trans bD))
  let r z:=I (s192 s t a) z
  let W z:=(endpointSet G Q s (fun j=>r z j.val)).toFinset
  let T z:=(endpointSet G ({r z s}ᶜ) s (fun j=>r z j.val)).toFinset
  have F z (hz:z∈B):=s50 s t a ha z (unB z hz)
  have WT z:W z⊆T z:=by
   intro v hv
   apply k47.mpr
   refine s56 G ?_ s _ (k47.mp hv)
   intro y hy eqn
   have hn:=qn hy
   have hroot:r z s=s192 s t a:=by simp [r,I,s193]
   exact hn ⟨_,((Set.mem_singleton_iff.mp eqn).trans hroot).symm⟩
  refine ⟨bsz,?_,?_,?_⟩
  · intro z hz
    constructor
    · apply k74
      intro bad
      apply lowQ
      refine ⟨a,r z,F z hz,?_⟩
      have eQ:((Q₀:Set _) \ k46 a)=(Q:Set _):=by ext; simp [Q,X]
      change (endpointSet G ((Q₀:Set (Fin n)) \ k46 a) s (fun j=>r z j.val)).toFinset.card<_
      rw [eQ,show (2:ℕ)^2=4 by decide]
      exact bad
    · have hi:¬ 4*R^p≤(T z).card:=fun bad=>high ⟨r z,F z hz,bad⟩
      exact (k3 (WT z)).trans ((Nat.le_of_not_ge hi).trans (by rw [← twoH]; omega))
  · intro i hi j hj diff
    have no:¬ overlap≤(T j∩T i).card:=fun bad=> shared ⟨r j,r i,
     F j hj,F i hi,s49 s t hst a (unB i hi) diff,bad⟩
    exact (k3 (inter_subset_inter (WT j) (WT i))).trans (Nat.le_of_not_ge no)
  · intro z hz
    apply k74
    intro lost
    apply cr
    refine ⟨a,z,ha,unB z hz,?_⟩
    change τ≤(((endpointSet G ((V:Set _)∩U) t (levelRoots s t a)).toFinset).filter (fun v=>pathInside G U (I v z)∧¬ pathInside G (U \ (V:Set _)) (I v z))).card
    rw [← qEq]
    apply lost.le.trans
    apply k3
    intro v hv
    obtain ⟨hb,hpath,hno⟩:=k0.mp hv
    exact k0.mpr ⟨k47.mpr (s56 G vsub _ _
     (k47.mp (k125.mp hb).1)),s139 G Set.sdiff_subset _ hpath,hno⟩
 have den:(δ:ℝ)=((n:ℝ)^(k+2*D+6))⁻¹:=by
  dsimp [δ,O]; rw [nd,k27,k33,k145,k59]
 exact each.trans_eq den
theorem s207 {p q n D N:ℕ} (s t:Root p q)
 (hn:0<n) (μ:Measure (SGraph (Fin n))) [ProbMeas μ]
 (good:Set (SGraph (Fin n))) (δ:ℝ) (hδ:0≤δ)
 (count:(Fin (fcard (Parameters s t))→Fin n) →
  FSet (Fin n)→FSet (Fin n)→SGraph (Fin n)→ℕ)
 (each:∀ a,k53 a→∀ B:FSet (Fin n),B.card≤D →
  (∀ z∈B,¬ named a z)→∀ S⊆B,μ.real {G | G∈good∧count a B S G<N}≤δ):
 μ.real {G | ∃ a,k53 a∧∃ B:FSet (Fin n),B.card≤D ∧
  (∀ z∈B,¬ named a z)∧∃ S⊆B,count a B S G<N} ≤
  μ.real goodᶜ+((n^(fcard (Parameters s t))*((D+1)*n^D):ℕ):ℝ)*((2:ℝ)^D*δ):=by
 classical
 let k:=fcard (Parameters s t)
 let b:=univ.filter (fun B:FSet (Fin n)=>B.card≤D)
 let c (a:Fin k→Fin n) (B:FSet (Fin n)):={G:SGraph (Fin n) |
  G∈good∧k53 a∧(∀ z∈B,¬ named a z) ∧
  ∃ S⊆B,count a B S G<N}
 have g a B (hB:B∈b):μ.real (c a B)≤(2:ℝ)^D*δ:=by
  have d:=(k0.mp hB).2
  by_cases ok:k53 a∧∀ z∈B,¬ named a z
  · let E (S:FSet (Fin n)):={G:SGraph (Fin n) | G∈good ∧
      count a B S G<N}
    calc
     _≤μ.real (⋃ S∈B.powerset,E S):=by
      refine probMono (μ:=μ) ?_ (measFinite _ _)
      rintro G ⟨hg,_,_,S,hs,low⟩
      exact k48.mpr ⟨S,k133.mpr hs,hg,low⟩
     _≤ ∑ S∈B.powerset,μ.real (E S):=probUnionFin _ _
     _≤ ∑ _S∈B.powerset,δ:=k4 fun S hs=>each a ok.1 B d ok.2 S (k133.mp hs)
     _≤_:=by
      simp only [sum_const,nsmul_eq_mul,k127,k27,k33]
      exact mulRight (pow_le_pow_right₀ (by norm_num) d) hδ
  · have f:c a B = ∅:=Set.eq_empty_iff_forall_notMem.mpr fun _ h=>ok ⟨h.2.1,h.2.2.1⟩
    simp [f,show 0≤(2:ℝ)^D*δ by positivity]
 let J:=(univ:FSet (Fin k→Fin n)) ×ˢ b
 let E:=⋃ j∈J,c j.1 j.2
 have i:b.card≤(D+1)*n^D:=s211 n D hn
 have e:μ.real E≤((n^k*((D+1)*n^D):ℕ):ℝ)*((2:ℝ)^D*δ):=calc
  _≤ ∑ j∈J,μ.real (c j.1 j.2):=probUnionFin _ _
  _≤ ∑ _j∈J,(2:ℝ)^D*δ:=k4 fun j hj=>g _ _ (k13.mp hj).2
  _≤_:=by
   rw [sum_const,nsmul_eq_mul]
   apply mulRight _ (by positivity)
   exact_mod_cast (show J.card≤n^k*((D+1)*n^D) by
    simpa [J,card_product] using natMulL (n^k) i)
 refine (probMono (μ:=μ) (s₂:=goodᶜ∪E) ?_).trans
  ((probUnion _ _).trans (add_le_add_right e _))
 rintro G ⟨a,ha,B,hB,unnamed,S,hs,low⟩
 by_cases hg:G∈good
 · exact k81 (k48.mpr ⟨(a,B),k13.mpr
     ⟨k2 _,k0.mpr ⟨k2 _,hB⟩⟩,hg,ha,unnamed,S,hs,low⟩)
 · exact k80 hg
theorem u352 {p q:ℕ} (hp:0<p) (hpq:p<q)
 (cop:p.Coprime q) (hα:0<(p:ℝ)/q) (s t:Root p q)
 (hs:s.1.val=0) (ht:t.1.val=p-1) (hst:t≠s):
 ∃ m₀:ℕ,∀ m≥ m₀,
 let n:=scale q m
 let D:=zd (m-1)
 let N:=2^(8*D^10*p-D^4)
 ∀ J:FSet (Fin n),4*(J.card+fcard (Parameters s t))*2^(2*D^2)≤n →
 (sparseRG n ((p:ℝ)/q) hα).real {G |
  ∃ a:Fin (fcard (Parameters s t))→Fin n,k53 a ∧
  ∃ B:FSet (Fin n),B.card≤zd (m-2)∧(∀ z∈B,¬ named a z)∧∃ S⊆B,
  let U:=(k46 a)ᶜ \ (J:Set (Fin n))
  (((endpointSet G U t (levelRoots s t a)).toFinset).filter
   (fun v=>B.filter (fun z=>pathInside G U (s193 s t a v z))=S)).card<N} ≤
   7*(n:ℝ)⁻¹:=by
 classical
 obtain ⟨M,each⟩:=s23 hp hpq cop hα s t hs ht hst
 refine ⟨M+4,fun m hm=>?_⟩
 intro n D N J fit
 let k:=fcard (Parameters s t)
 let b:=zd (m-2)
 let μ:=sparseRG n ((p:ℝ)/q) hα
 have:ProbMeas μ:=by dsimp [μ,sparseRG]; infer_instance
 let e (a:Fin k→Fin n) (B S:FSet (Fin n)) (G:SGraph (Fin n)):=
  let U:=(k46 a)ᶜ \ (J:Set (Fin n))
  (((endpointSet G U t (levelRoots s t a)).toFinset).filter
   (fun v=>B.filter (fun z=>pathInside G U (s193 s t a v z))=S)).card
 have hq:0<q:=hp.trans hpq
 have ni:2≤n:=(by omega:2≤ m).trans (le_scale hq (by omega))
 have hn:0<n:=by omega
 have nr:(0:ℝ)<n:=by exact_mod_cast hn
 have bD:b≤D:=u77 (by omega)
 have bn:b+1≤n:=calc
  b+1≤2^b:=ltTwoPow
  _=D:=by change zd ((m-2)+1)=zd (m-1); congr 1; omega
  _≤n:=by
   change D≤(2^(8*D^10))^q
   exact (lePow (by decide:10≠0) D).trans
    ((leMulL _ (by decide:0<8)).trans
     (ltTwoPow.le.trans (lePow (Nat.ne_of_gt hq) _)))
 obtain ⟨good,err,row⟩:=each m (by omega) J fit
 let δ:=((n:ℝ)^(k+2*D+6))⁻¹
 have c:=s207 (D:=b) (N:=N) s t hn μ good δ (by dsimp [δ]; positivity) e row
 have f:((n^k*((b+1)*n^b):ℕ):ℝ)*((2:ℝ)^b*δ)≤(n:ℝ)⁻¹:=by
  rw [show δ=((n:ℝ)^(k+2*D+6))⁻¹ from rfl,← k77,← div_eq_mul_inv,
   k146 (k66 nr _),← div_eq_inv_mul,k147 nr]
  have d:n^k*((b+1)*n^b)*2^b*n≤n^(k+2*D+6):=calc
   _≤n^k*(n*n^D)*n^D*n:=by gcongr
   _=n^(k+2*D+2):=by rw [k60,k60,k28 2 D,k59]; ring
   _≤_:=natPowR hn (by omega)
  exact_mod_cast d
 refine c.trans ?_
 change μ.real goodᶜ≤6*(n:ℝ)⁻¹ at err
 linarith only [f,err]
end Tower
end
section
theorem u353 (p q k:ℕ) (hq:0<q):
 ∃ M:ℕ,∀ m≥M,
 let D:=zd (m-1)
 let R:=2^(8*D^10)
 let n:=R^q
 let K:=2^(D^6)
 let N:=2^(3*p*D^7)
 4*(2*m*(n/K)+2*N+2*k)*2^(2*D^2)≤n:=by
 refine ⟨3*p+k+16,fun m hm=>?_⟩
 intro D R n K N
 have md:m≤D:=u78 _ (by omega)
 have b:1≤D:=zd_pos _
 let B:=2^(2*D^2)
 have e:16*m*B≤K:=calc
  _≤2^(D^2)*B:=by
   apply natMulR
   exact (show 16*m≤D^2 by rw [k73]; exact natMul (by omega) md).trans
    ltTwoPow.le
  _=2^(D^2+2*D^2):=(k60 _ _ _).symm
  _≤K:=by
   apply natPowR (by decide)
   have le:=natPowR b (by decide:3≤6)
   rw [k61 D 2] at le
   have h:=natMulL (D^2) (by omega:3≤D)
   omega
 have f:N≤2^(D^8):=by
  apply natPowR (by decide)
  exact (natMulR (D^7) (by omega:3*p≤D)).trans_eq (by ring)
 have c:k≤2^(D^8):=(show k≤D by omega).trans
  ((lePow (by decide) D).trans ltTwoPow.le)
 have d2:=natPowR b (by decide:2≤10)
 have d8:=natPowR b (by decide:8≤10)
 have g:D≤D^10:=lePow (by decide) D
 have d:16*(N+k)*B≤n:=calc
  _≤16*(2^(D^8)+2^(D^8))*B:=by gcongr
  _=2^(5+D^8+2*D^2):=by dsimp [B]; rw [k60,k60]; ring
  _≤R:=natPowR (by decide) (by omega)
  _≤n:=lePow (Nat.ne_of_gt hq) _
 have a:=(natMulR (n/K) e).trans
  (by simpa [k28] using divMulLe n K:K*(n/K)≤n)
 change 4*(2*m*(n/K)+2*N+2*k)*B≤n
 nlinarith only [a,d]
end
section
namespace Tower
open MeasureTheory Finset
set_option maxHeartbeats 3000000 in
theorem s74 {p q:ℕ} (hp:0<p) (hpq:p<q)
 (cop:p.Coprime q) (hα:0<(p:ℝ)/q) (s t:Root p q)
 (hs:s.1.val=0) (ht:t.1.val=p-1) (hst:t≠s):
 ∃ m₀:ℕ,∀ m≥ m₀,
 let n:=scale q m
 (sparseRG n ((p:ℝ)/q) hα).real
  {G | ¬ u303 (pathGadgets s t) m G}≤10*(n:ℝ)⁻¹:=by
 classical
 let k:=fcard (Parameters s t)
 obtain ⟨m₁,bulk⟩:=u352 hp hpq cop hα s t hs ht hst
 obtain ⟨m₂,ub⟩:=s67 hp hpq.le cop hα t
 obtain ⟨m₃,succ⟩:=s217 hp hpq hα k
 obtain ⟨m₄,space⟩:=u353 p q k (hp.trans hpq)
 refine ⟨m₁+m₂+m₃+m₄+2,fun m hm=>?_⟩
 intro n
 let D:=zd (m-1)
 let b:=zd (m-2)
 let R:=2^(8*D^10)
 let N:=2^(8*D^10*p-D^4)
 let H:=4*R^p
 let M:=2^(4*D^10)
 let Z:=M*R^p
 let h:=sparseP n ((p:ℝ)/q) hα
 let μ:=k78 (Fin n) h
 let ε:=(2:ℝ)⁻¹^((8*D^10*q)*(k+D+4))
 let A (a:Fin k→Fin n) (G:SGraph (Fin n)):=
  (endpointSet G (k46 a)ᶜ t (levelRoots s t a)).toFinset
 let g:=pathGadgets s t
 let d:={G:SGraph (Fin n) | ∃ a:Fin k→Fin n,k53 a ∧
  ∃ B:FSet (Fin n),B.card≤b∧(∀ z∈B,¬ named a z)∧∃ S⊆B,
  ((A a G).filter (fun v=>B.filter (Rrel g G a v)=S)).card<N}
 have E:=space m (by omega)
 have I:4*((∅:FSet (Fin n)).card+k)*2^(2*D^2)≤n:=by
  simp only [card_empty,zero_add]
  refine k68 ?_ E
  apply natMulR
  apply natMulL
  omega
 have e:=bulk m (by omega) ∅ I
 have u:μ.real d≤7*(n:ℝ)⁻¹:=by
  have eq (G:SGraph (Fin n)) (a:Fin k→Fin n) (v z:Fin n):
   pathInside G (k46 a)ᶜ (s193 s t a v z)↔Rrel g G a v z:=
   (s138 G _ a).trans (s144 s t G a v z).symm
  refine (probMono (μ:=μ) ?_ (measFinite _ _)).trans e
  rintro G ⟨a,ha,B,hB,unnamed,S,hS,low⟩
  refine ⟨a,ha,B,hB,unnamed,S,hS,?_⟩
  simp only [coe_empty,Set.sdiff_empty]
  apply lt_of_le_of_lt (k3 ?_) low
  intro v hv
  obtain ⟨hb,hy⟩:=k0.mp hv
  exact k0.mpr ⟨hb,(k129 (fun z _=>(eq G a v z).symm)).trans hy⟩
 let i:={G:SGraph (Fin n) | ∃ f:Root p q→Fin n,k53 f ∧
  H≤(endpointSet G ({f t}ᶜ) t (fun j=>f j.val)).toFinset.card}
 have y:μ.real i≤(n:ℝ)⁻¹:=ub m (by omega)
 obtain ⟨pack,remaining,cost,total⟩:=succ m (by omega)
 have hn:0<n:=by dsimp [n,scale]; positivity
 have o:=s72 (N:=N) s t h hn pack ε (by dsimp [ε]; positivity) cost
 let c (G:SGraph (Fin n)):=∀ a,valid g G a→∀ x∈u140 g G a,
  let B:=levelSet g G a x
  B.card≤b→(A a G).card≤H∧k+B.card+p*H*(B.card+1)<Z ∧
   ∀ S⊆B,N≤((A a G).filter fun v=>B.filter (Rrel g G a v)=S).card
 let r:={G:SGraph (Fin n) | ¬ u303 g m G}
 have w:r⊆i∪(d∪{G | c G∧¬ u303 g m G}):=by
  intro G no
  by_cases hG:G∈i
  · exact k80 hG
  right
  by_cases hbad:G∈d
  · exact k80 hbad
  refine k81 ⟨?_,no⟩
  intro a va x hx
  let B:=levelSet g G a x
  dsimp only
  intro hB
  obtain ⟨f,hf,ran,eq⟩:=s85 s t a va.1
  have F:(A a G).card≤H:=by
   have J:¬ H≤(endpointSet G ({f t}ᶜ) t (fun j=>f j.val)).toFinset.card:=
    fun hh=>hG ⟨f,hf,hh⟩
   apply k68 (k3 ?_) (Nat.le_of_not_ge J)
   intro v hv
   rw [show (fun j:s4 t=>f j.val)=levelRoots s t a from funext eq]
   apply k47.mpr
   refine s56 G ?_ t _ (k47.mp hv)
   intro v hv he
   exact hv ((Set.mem_singleton_iff.mp he).symm ▸ ran ⟨t,rfl⟩)
  refine ⟨F,lt_of_le_of_lt (k94 (Nat.add_le_add_left hB _)
   (natMulL _ (Nat.add_le_add_right hB _))) remaining,?_⟩
  intro S sub
  exact k74 (fun low=>hbad ⟨a,va.1,B,hB,s142 s t G a x,S,sub,low⟩)
 have:ProbMeas μ:=by dsimp [μ]; infer_instance
 change μ.real r≤10*(n:ℝ)⁻¹
 have C:=(probMono (μ:=μ) w).trans ((probUnion _ _).trans
  (add_le_add_right (probUnion _ _) _))
 have K:μ.real {G | c G∧¬ u303 g m G}≤(n:ℝ)⁻¹:=o.trans total
 linarith only [C,y,u,K,inv_nonneg.mpr (castPos n:0≤(n:ℝ))]
end Tower
end
section
open Finset MeasureTheory
end
section
namespace Tower
open MeasureTheory
theorem rational_of_indexed_chain_probability
 (chains:∀ (p q:ℕ) (hp:2≤p) (hpq:p<q),p.Coprime q→∀ hα:0<(p:ℝ)/q,
  ∃ M:ℕ,∀ m≥M,∀ hm:0< m,
  let n:=scale q m
  let g:=pathGadgets (u154 p q hp hpq) (u155 p q hp hpq)
  (sparseRG n ((p:ℝ)/q) hα).real
   {G | ¬ HasIndexedChain hm g G}≤1/32):
 OMA.R_ShelahSpencerZeroOneLaw_zeroOne_rational_R1.H2:=by
 apply s163
 intro p q hp hpq cop hα
 let s:=u154 p q hp hpq
 let t:=u155 p q hp hpq
 have c:t≠s:=by
  intro eq
  have h:p-1=0:=k56 (fun j:Root p q=>j.1.val) eq
  omega
 obtain ⟨m₁,e3⟩:=s74 (by omega:0<p) hpq cop hα s t rfl rfl c
 obtain ⟨m₂,e4⟩:=s75 (by omega:0<p) hpq cop hα s t c
 obtain ⟨m₃,ht⟩:=chains p q hp hpq cop hα
 refine ⟨160+m₁+m₂+m₃,fun m hm=>⟨e3 m (by omega),?_⟩⟩
 have d:0< m:=by omega
 have hn:160≤ scale q m:=(show 160≤ m by omega).trans (le_scale (by omega) (by omega))
 have e:((scale q m:ℕ):ℝ)⁻¹≤160⁻¹:=inv_anti₀ (by norm_num) (by exact_mod_cast hn)
 have a:=e4 m (by omega) d
 have b:=ht m (by omega) d
 refine a.trans ?_
 dsimp only at b ⊢
 change (sparseRG (scale q m) ((p:ℝ)/q) hα).real
  {G | ¬ HasIndexedChain d (pathGadgets s t) G}≤1/32 at b
 linarith only [e,b]
end Tower
end
section
open Finset
end
section
open Finset MeasureTheory
theorem s6 {p q R:ℕ} {ι:Type*} [Fintype ι] [k58 ι]
 (hp:0<p) (hpq:p≤q) (cop:p.Coprime q) (hR:1≤R) (hα:0<(p:ℝ)/q)
 (seen:FSet (Sym2 (Fin (R^q)))) (hs:∀ e∈seen,¬ e.IsDiag)
 (queries:SGraph (Fin (R^q))→FSet ι)
 (dep:∀ G H:SGraph (Fin (R^q)),(∀ e∈seen,e∈G.edgeSet↔e∈H.edgeSet) →
  queries G=queries H) (b:ℕ) (size:∀ G,(queries G).card≤b)
 (A:ι→FSet (Fin p→Fin (R^q)))
 (label:ι→(Fin p→Fin (R^q))→u16→Fin (R^q))
 (slot:∀ i f,f∈A i→∀ j:Fin p,label i f (.inl j.val)=f j)
 (E:ι→(Fin p→Fin (R^q))→FSet (Sym2 (Fin (R^q))))
 (sub:∀ i f,f∈A i→E i f⊆(u25 p q (range p)).image (Sym2.map (label i f)))
 (card:∀ i f,f∈A i→(E i f).card=q)
 (loop:∀ i f e,e∈E i f→¬ e.IsDiag)
 (T:FSet (Fin (R^q))) (hit:∀ i f,f∈A i→∃ j,f j∈T)
 (unseen:∀ i f,f∈A i→¬ E i f⊆seen) (r:ℕ) (ε:ℝ) (pos:0<ε):
 let μ:=sparseRG (R^q) ((p:ℝ)/q) hα
 μ.real {G | ∃ i∈queries G,∃ f∈A i,(E i f:Set _)⊆G.edgeSet} ≤
  q*(fcard ι*((p*T.card/(R:ℝ)^q+(2*(r:ℝ)*q+1)^p/R)/ε)^r+b*ε):=by
 classical
 intro μ
 have:ProbMeas μ:=by dsimp [μ,sparseRG]; infer_instance
 let h:=((R:ℝ)^p)⁻¹
 have w:0<h:=by dsimp [h]; positivity
 let u:=sparseP (R^q) ((p:ℝ)/q) hα
 have x:(u:ℝ)=h:=s212 R p q (hp.trans_le hpq) hα
 let C:=p*T.card/(R:ℝ)^q+(2*(r:ℝ)*q+1)^p/R
 let B (l:ℕ) i:=(A i).filter fun f=>(E i f \ seen).card=l+1
 let n (l:ℕ):={G:SGraph (Fin (R^q)) | ∃ i∈queries G,∃ f∈B l i,
  (E i f:Set _)⊆G.edgeSet}
 have o (l:ℕ):μ.real (n l)≤fcard ι*(C/ε)^r+b*ε:=by
  let z:=h^(l+1)
  have zp:0<z:=k66 w _
  let K:=⌊ε/z⌋₊
  have y:(K:ℝ)*z≤ε:=(k147 zp).mp (Nat.floor_le (by positivity))
  have v:ε≤(K+1:ℝ)*z:=((div_lt_iff₀ zp).mp (Nat.lt_floor_add_one _)).le
  have a i f (hf:f∈B l i):=(k0.mp hf).1
  have d i f (hf:f∈B l i):=(k0.mp hf).2
  have c i:=s81 hp hpq cop hR hα (B l i) (label i)
   (fun f hf=> slot i f (a i f hf)) (E i) (fun f hf=> sub i f (a i f hf))
   (fun f hf=>card i f (a i f hf)) (fun f _=>loop i f) T
   (fun f hf=>hit i f (a i f hf)) seen (l+1) (by omega) (d i) r (K+1)
  have k i:μ.real {G | K<((B l i).filter fun f =>
   ((E i f∩seen:FSet _):Set _)⊆G.edgeSet).card}≤(C/ε)^r:=by
   let P (G:SGraph (Fin (R^q))) f:=((E i f∩seen:FSet _):Set _)⊆G.edgeSet
   have t (G:SGraph (Fin (R^q))):
    (univ.filter fun f:B l i=>P G f.val).card=((B l i).filter (P G)).card:=by
    change ((B l i).attach.filter _).card=_
    simpa only [card_map,card_attach] using k56 Finset.card (filter_attach (P G) (B l i))
   have D:{G | K+1≤(univ.filter fun f:B l i=>P G f.val).card} =
    {G | K<((B l i).filter (P G)).card}:=by
    ext G; change K+1≤_↔K<_; rw [t G]; rfl
   specialize c i
   change (((K+1:ℕ):ℝ)*z)^r*μ.real {G | K+1≤(univ.filter fun f:B l i=>P G f.val).card}≤C^r at c
   rw [D,Nat.cast_add_one] at c
   rw [div_pow,k147 (k66 pos _),k63]
   exact (mulRight (powLeft pos.le v r) (probNonneg)).trans c
  have g:=s8 u seen hs queries dep b size (B l) E loop (l+1) K
   d ((C/ε)^r) k
  rw [x,k77 (b:ℝ)] at g
  exact g.trans (add_le_add_right (mulLeft y (castPos _)) _)
 calc
  _≤μ.real (⋃ l∈range q,n l):=by
   apply probMono (μ:=μ) _ (measFinite _ _)
   rintro G ⟨i,hi,f,hf,he⟩
   have hl:=k3 (sdiff_subset:E i f \ seen⊆E i f)
   rw [card i f hf] at hl
   have hn:0<(E i f \ seen).card:=k21.mpr (sdiff_nonempty.mpr (unseen i f hf))
   exact k48.mpr ⟨_,k9.mpr (by omega:(E i f \ seen).card-1<q),
    i,hi,f,k0.mpr ⟨hf,by omega⟩,he⟩
  _≤ ∑ l∈range q,μ.real (n l):=probUnionFin _ _
  _≤ ∑ _l∈range q,(fcard ι*(C/ε)^r+b*ε):=k4 fun l _=>o l
  _=_:=by simp only [sum_const,nsmul_eq_mul,card_range,C]
theorem s7 {p q R:ℕ} {ι:Type*} [Fintype ι] [k58 ι]
 (hp:2≤p) (hpq:p≤q) (cop:p.Coprime q) (hR:1≤R) (hα:0<(p:ℝ)/q)
 (seen:FSet (Sym2 (Fin (R^q)))) (hs:∀ e∈seen,¬ e.IsDiag)
 (queries:SGraph (Fin (R^q))→FSet ι)
 (dep:∀ G H:SGraph (Fin (R^q)),(∀ e∈seen,e∈G.edgeSet↔e∈H.edgeSet) →
  queries G=queries H) (b:ℕ) (size:∀ G,(queries G).card≤b)
 (a:ι→Root p q→Fin (R^q)) (U:Set (Fin (R^q))) (T:FSet (Fin (R^q)))
 (away:∀ x∈U,∀ y∈U,s(x,y)∈seen→x∉T)
 (r:ℕ) (ε:ℝ) (pos:0<ε):
 let μ:=sparseRG (R^q) ((p:ℝ)/q) hα
 μ.real {G | ∃ i∈queries G,pathInside G U (a i)∧¬ pathInside G (U \ (T:Set _)) (a i)} ≤
  q*(fcard ι*((p*T.card/(R:ℝ)^q+(2*(r:ℝ)*q+1)^p/R)/ε)^r+b*ε):=by
 classical
 intro μ
 have pp:0<p:=by omega
 let A i:=univ.filter fun f:Fin p→Fin (R^q)=>k53 (k50 (a i) f) ∧
  (∀ j,f j∈U)∧∃ j,f j∈T
 let E i (f:Fin p→Fin (R^q)):=if h:k53 (k50 (a i) f)
  then u52 (s208 (a i) f h) (fun _=>0) else ∅
 let d:Fin (R^q):=⟨0,k66 (by omega) _⟩
 have c i f (hf:f∈A i):=(k0.mp hf).2
 have o i f (hf:f∈A i):E i f =
  u52 (s208 (a i) f (c i f hf).1) (fun _=>0):=dif_pos (c i f hf).1
 have n i f e (he:e∈E i f):¬ e.IsDiag:=by
  dsimp only [E] at he
  split at he
  · exact s145 _ _ he
  · simp at he
 have t i f (hf:f∈A i) (all:E i f⊆seen):False:=by
  let G:SGraph (Fin (R^q)):=SimpleGraph.fromEdgeSet (↑seen)
  have g:(E i f:Set _)⊆G.edgeSet:=by
   dsimp only [G]; rw [SimpleGraph.edgeSet_fromEdgeSet]
   exact fun e he=>⟨all he,n i f e he⟩
  rw [o i f hf] at g
  have v:∀ j k:Fin p,k.val=j.val+1→G.Adj (f j) (f k):=
   ((s146 _ _ _).mp g).2
  obtain ⟨j,hj⟩:=(c i f hf).2.2
  have jl:=j.isLt
  obtain ⟨k,edge⟩:∃ k,G.Adj (f j) (f k):=by
   by_cases z:j.val=0
   · exact ⟨⟨1,by omega⟩,v _ _ (by simp [z])⟩
   · exact ⟨⟨j.val-1,by omega⟩,G.adj_symm (v _ _ (by dsimp; omega))⟩
  exact away _ ((c i f hf).2.1 j) _ ((c i f hf).2.1 k)
   edge.1 hj
 have u:=s6 pp hpq cop hR hα seen hs queries dep b size A
  (fun i=>u161 d (a i)) (fun _ _ _ j=>by simp [u161,j.isLt]) E
  (fun i f hf=>le_of_eq ((o i f hf).trans (s209 pp hpq d _ _ _)))
  (fun i f hf=>(k56 Finset.card (o i f hf)).trans (u53 pp hpq _ _))
  n T (fun i f hf=>(c i f hf).2.2) t r ε pos
 have:ProbMeas μ:=by dsimp [μ,sparseRG]; infer_instance
 refine (probMono (μ:=μ) ?_ (measFinite _ _)).trans u
 rintro G ⟨i,hi,⟨f,inj,inside,attach,path⟩,no⟩
 have w:∃ j,f j∈T:=by
  by_contra! miss
  exact no ⟨f,inj,fun j=>⟨inside j,miss j⟩,attach,path⟩
 have hf:f∈A i:=k0.mpr ⟨k2 _,inj,inside,w⟩
 refine ⟨i,hi,f,hf,?_⟩
 rw [o i f hf]
 apply (s146 _ _ _).mpr
 refine ⟨attach,fun j k hk=>?_⟩
 have lt:j.val<p-1:=by have:=k.isLt; omega
 exact (show G.Adj (f j) (f ⟨j.val+1,by omega⟩) from path ⟨j.val,lt⟩) |>
  (fun h=>(show (⟨j.val+1,by omega⟩:Fin p)=k from k84 hk.symm) ▸ h)
end
section
theorem s90 {p q D:ℕ} (hq:0<q)
 (big:2000*q≤2^(D^10))
 (room:p*(2*2^(3*p*D^7))+(2*(8*q+2)*q+1)^p≤(2^(D^10))^2)
 (num:2*D^2≤2^(D^10)) (pool:2^(3*p*D^7)≤2^(D^10)):
 let R:ℝ:=2^(8*D^10)
 let S:ℝ:=2^(D^10)
 let ε:=(S^4)⁻¹
 let T:ℝ:=2^(3*p*D^7)
 T^2*(q*((R^q)^2*((p*(2*T)/R^q+(2*((8*q+2:ℕ):ℝ)*q+1)^p/R)/ε)^(8*q+2) +
  (2*(D:ℝ)^2)*ε))≤1/1000:=by
 intro R S ε T
 have sp:0<S:=by dsimp [S]; positivity
 have s1:1≤S:=one_le_pow₀ (by norm_num:(1:ℝ)≤2)
 have rp:R=S^8:=by dsimp [R,S]; rw [← k59,k28]
 have b:0<R:=by rw [rp]; positivity
 have r1:1≤R:=by rw [rp]; exact one_le_pow₀ s1
 have cp:(p:ℝ)*(2*T)+(2*((8*q+2:ℕ):ℝ)*q+1)^p≤S^2:=by dsimp [T,S]; exact_mod_cast room
 have sz:2*(D:ℝ)^2≤S:=by dsimp [S]; exact_mod_cast num
 have pt:T≤S:=by dsimp [S,T]; exact_mod_cast pool
 have tp:0≤T:=by dsimp [T]; positivity
 have c:(p:ℝ)*(2*T)/R^q+(2*((8*q+2:ℕ):ℝ)*q+1)^p/R≤S^2/R:=calc
  _≤(p:ℝ)*(2*T)/R+_:=by
   apply add_le_add_left
   apply div_le_div_of_nonneg_left (by positivity) b
   simpa using (pow_le_pow_right₀ r1 (show 1≤q from hq))
  _≤_:=by rw [← add_div]; gcongr
 have a:((p:ℝ)*(2*T)/R^q+(2*((8*q+2:ℕ):ℝ)*q+1)^p/R)/ε≤(S^2)⁻¹:=calc
  _≤(S^2/R)/ε:=div_le_div_of_nonneg_right c (by dsimp [ε]; positivity)
  _=_:=by dsimp [ε]; rw [rp]; field_simp
 have d:(R^q)^2*((p*(2*T)/R^q+(2*((8*q+2:ℕ):ℝ)*q+1)^p/R)/ε)^(8*q+2)≤ε:=calc
  _≤(R^q)^2*((S^2)⁻¹)^(8*q+2):=by
   apply mulLeft _ (by positivity)
   apply powLeft _ a
   dsimp [ε]; positivity
  _=_:=by
   rw [rp,← k59 S 8 q,← k59 S (8*q) 2,k145,← k59 S 2 (8*q+2)]
   rw [show 2*(8*q+2)=8*q*2+4 by omega,k60]
   dsimp [ε]; field_simp
 have qe:(2000:ℝ)*q≤S:=by dsimp [S]; exact_mod_cast big
 calc
  _≤S^2*(q*(ε+S*ε)):=by
   have ep:0≤ε:=by dsimp [ε]; positivity
   gcongr
  _≤S^2*(q*(S*ε+S*ε)):=by
   gcongr
   exact le_mul_of_one_le_left (by dsimp [ε]; positivity) s1
  _=2*q/S:=by dsimp [ε]; field_simp; ring
  _≤_:=by rw [k146 sp]; linarith
theorem s91 (p q:ℕ):∃ M,∀ m≥M,
 let D:=zd (m-1)
 let S:=2^(D^10)
 2000*q≤S∧p*(2*2^(3*p*D^7))+(2*(8*q+2)*q+1)^p≤S^2 ∧
 2*D^2≤S∧2^(3*p*D^7)≤S:=by
 let H:=(2*(8*q+2)*q+1)^p
 refine ⟨2000*q+4*p+H+4,fun m hm=>?_⟩
 intro D S
 have md:m≤D:=u78 m (by omega)
 have d2:2≤D:=by omega
 have c:D≤D^10:=lePow (by decide) _
 have ds:D≤S:=c.trans ltTwoPow.le
 have a:2^(3*p*D^7)≤S:=by
  apply natPowR (by decide)
  calc
   3*p*D^7≤D*D^7:=natMulR _ (by omega)
   _=D^8:=by ring
   _≤D^10:=natPowR (by omega) (by decide)
 have d:2*D^2≤S:=calc
  2*D^2≤D*D^2:=natMulR _ d2
  _=D^3:=by ring
  _≤D^10:=natPowR (by omega) (by decide)
  _≤S:=ltTwoPow.le
 change 2000*q≤S∧p*(2*2^(3*p*D^7))+H≤S^2∧_
 refine ⟨by omega,?_,d,a⟩
 have b:2*p+H≤S:=by omega
 have S1:1≤S:=by omega
 calc
  _≤(2*p)*S+H*S:=k94 (by simpa [k29,k28,Nat.mul_left_comm] using natMulL (2*p) a)
   (leMulR _ S1)
  _=(2*p+H)*S:=(k30 _ _ _).symm
  _≤S^2:=(natMulR S b).trans_eq (k73 S).symm
end
section
open Finset MeasureTheory
theorem final_pool_table_survival {p q:ℕ} (hp:2≤p) (hpq:p≤q) (cop:p.Coprime q)
 (hα:0<(p:ℝ)/q):∃ M,∀ m≥M,
 let D:=zd (m-1)
 let R:=2^(8*D^10)
 let n:=R^q
 let N:=2^(3*p*D^7)
 let V:=Fin n
 let I:=V × V
 ∀ (pairs:FSet I) (T:FSet V) (seen:I→FSet (Sym2 V))
  (queries:I→SGraph V→FSet I) (a:I→I→Root p q→V) (U:I→Set V),
 pairs.card≤N^2→T.card≤2*N →
 (∀ j∈pairs,∀ e∈seen j,¬ e.IsDiag) →
 (∀ j∈pairs,∀ G H:SGraph V,(∀ e∈seen j,e∈G.edgeSet↔e∈H.edgeSet) →
  queries j G=queries j H) →
 (∀ j∈pairs,∀ G,(queries j G).card≤2*D^2) →
 (∀ j∈pairs,∀ x∈U j,∀ y∈U j,s(x,y)∈seen j→x∉T) →
 (sparseRG n ((p:ℝ)/q) hα).real {G | ∃ j∈pairs,
  ∃ i∈queries j G,pathInside G (U j) (a j i)∧¬ pathInside G (U j \ (T:Set V)) (a j i)} ≤
  1/1000:=by
 obtain ⟨M,room⟩:=s91 p q
 refine ⟨M,fun m hm=>?_⟩
 intro D R n N V I pairs T seen queries a U count small nonloop dep size away
 obtain ⟨big,fit,cap,pool⟩:=room m hm
 have rq:0<q:=by omega
 let S:ℝ:=2^(D^10)
 let ε:=(S^4)⁻¹
 have c:0<ε:=by dsimp [ε,S]; positivity
 let r:=8*q+2
 let μ:=sparseRG n ((p:ℝ)/q) hα
 have:ProbMeas μ:=by dsimp [μ,sparseRG]; infer_instance
 let d j:={G:SGraph V | ∃ i∈queries j G,pathInside G (U j) (a j i) ∧
  ¬ pathInside G (U j \ (T:Set V)) (a j i)}
 let b:=(q:ℝ)*(((R:ℝ)^q)^2*((p*(2*(N:ℝ))/(R:ℝ)^q+(2*(r:ℝ)*q+1)^p/R)/ε)^r +
  (2*(D:ℝ)^2)*ε)
 have f j (hj:j∈pairs):μ.real (d j)≤b:=by
  have k:=s7 (R:=R) hp hpq cop (oneTwoPow) hα
   (seen j) (nonloop j hj) (queries j) (dep j hj) (2*D^2) (size j hj) (a j) (U j) T
   (away j hj) r ε c
  refine k.trans ?_
  have g:(fcard I:ℝ)=((R:ℝ)^q)^2:=by simp [I,V,n,k73]
  unfold b
  rw [g]
  rw [show ((2*D^2:ℕ):ℝ)=2*(D:ℝ)^2 by push_cast; rfl]
  have t:(T.card:ℝ)≤2*(N:ℝ):=by exact_mod_cast small
  gcongr
 have o:=s90 (p:=p) (q:=q) (D:=D) rq big fit cap pool
 calc
  _≤μ.real (⋃ j∈pairs,d j):=by
   apply probMono (μ:=μ) _ (measFinite _ _)
   rintro G ⟨j,hj,h⟩; exact k48.mpr ⟨j,hj,h⟩
  _≤ ∑ j∈pairs,μ.real (d j):=probUnionFin _ _
  _≤ ∑ _j∈pairs,b:=k4 f
  _=pairs.card*b:=by simp
  _≤(N:ℝ)^2*b:=mulRight (by exact_mod_cast count) (by dsimp [b]; positivity)
  _≤_:=by simpa only [N,R,b,r,ε,S,k27,k33] using o
theorem u361 {n k I:ℕ} (t:UnitI)
 (seen:FSet (Sym2 (Fin n)))
 (C A:SGraph (Fin n)→FSet (Fin n))
 (F:SGraph (Fin n)→FSet (FSet (Fin n)))
 (dep:∀ G H:SGraph (Fin n),(∀ e∈seen,e∈G.edgeSet↔e∈H.edgeSet) →
  C G=C H∧A G=A H∧F G=F H) (ε:ℝ) (hε:0≤ε):
 let row G:=(F G).card*(t:ℝ)^k*(1-(t:ℝ))^((A G).card-k)
 let hits (G:SGraph (Fin n)):=(C G).filter (fun v=>(A G).filter (G.Adj v)∈F G)
 (k78 (Fin n) t).real {G |
  F G⊆(A G).powersetCard k∧k57 (C G) (A G) ∧
  (∀ x∈C G,∀ y∈A G,s(x,y)∉seen) ∧
  (I:ℝ)≤ row G*(C G).card/2∧k113 (-row G*(C G).card/8)≤ε ∧
  (hits G).card≤I}≤ε:=by
 classical
 intro row hits
 let μ:=k78 (Fin n) t
 set event:={G:SGraph (Fin n) | _}
 apply s79 t seen
 intro on hon atom
 by_cases hn:(atom∩event).Nonempty
 · obtain ⟨G,hG,hF,hd,free,small,budget,_⟩:=hn
   have a (H J:SGraph (Fin n))
    (ag:∀ e∈seen,e∈H.edgeSet↔e∈J.edgeSet):H∈atom↔J∈atom:=by
    change (_∧_)↔(_∧_)
    constructor <;> rintro ⟨yes,no⟩
    · exact ⟨fun e he=>(ag e (hon he)).mp (yes he),
        fun e he hj=>no _ he ((ag e (k5.mp he).1).mpr hj)⟩
    · exact ⟨fun e he=>(ag e (hon he)).mpr (yes he),
        fun e he hj=>no _ he ((ag e (k5.mp he).1).mp hj)⟩
   have b:=s191 (I:=I) t seen (C G) (A G)
    (F G) hF hd free atom a small
   refine (probMono (μ:=μ) ?_ (measFinite _ _)).trans
    (b.trans (mulLeft budget probNonneg))
   rintro H ⟨hH,_,_,_,_,_,low⟩
   obtain ⟨ec,ea,ef⟩:=dep G H (by
    intro e he
    by_cases hy:e∈on
    · exact iff_of_true (hG.1 hy) (hH.1 hy)
    · exact iff_of_false (hG.2 _ (k5.mpr ⟨he,hy⟩)) (hH.2 _ (k5.mpr ⟨he,hy⟩)))
   exact ⟨hH,by simpa only [ec,ea,ef] using low⟩
 · rw [Set.not_nonempty_iff_eq_empty.mp hn,measureReal_empty]
   exact k67 probNonneg hε
theorem u362 {p q:ℕ} (hp:0<p) (hpq:p≤q)
 (cop:p.Coprime q) (hα:0<(p:ℝ)/q) (s:Root p q):∃ M:ℕ,∀ m≥M,
 let D:=zd (m-1)
 let R:=2^(8*D^10)
 let n:=R^q
 let N:=2^(8*D^10*p-D^4)
 (sparseRG n ((p:ℝ)/q) hα).real {G |
  ∃ a:Root p q→Fin n,k53 a ∧
  ∃ (U:Set (Fin n)) (C F:FSet (Fin n)),a s∉U∧F.card≤2*p*D ∧
  (C:Set _)⊆endpointSet G U s (fun j=>a j.val)∧N≤C.card ∧
  2*(C.filter (fun v=>v∈endpointSet G (U \ (F:Set _)) s (fun j=>a j.val))).card<N} ≤
  (n:ℝ)⁻¹:=by
 classical
 obtain ⟨M,cap⟩:=s229 hp hpq cop hα s
 refine ⟨M+p+4,fun m hm=>?_⟩
 intro D R n N
 have md:m≤D:=u78 m (by omega)
 have dp:1≤D:=zd_pos _
 have d4:D^4≤D^10:=natPowR dp (by decide)
 let L:=2^(4*D^10)*R^(p-1)
 have o:2*(2*p*D)*L≤N:=by
  have g:2*(2*p*D)≤2^(D^4):=calc
   _≤D*D*D:=by
    rw [show 2*(2*p*D)=4*p*D by ring]
    gcongr <;> omega
   _=D^3:=by ring
   _≤D^4:=natPowR dp (by decide)
   _≤_:=ltTwoPow.le
  refine (natMulR L g).trans ?_
  dsimp [L,N,R]
  rw [← Nat.pow_mul,← Nat.pow_add,← Nat.pow_add]
  apply natPowR (by decide)
  rw [Nat.mul_sub,Nat.mul_one]
  have:=leMulR (8*D^10) hp
  omega
 let μ:=sparseRG n ((p:ℝ)/q) hα
 have:ProbMeas μ:=by dsimp [μ,sparseRG]; infer_instance
 refine (probMono (μ:=μ) ?_ (measFinite _ _)).trans (cap m (by omega))
 rintro G ⟨a,ha,U,C,F,away,fit,base,large,low⟩
 by_contra none
 have k b (_hb:b∈F):(s228 G s a {b}).toFinset.card≤L:=
  Nat.le_of_not_ge (fun h=>none ⟨a,ha,b,h⟩)
 let c:=C.filter (fun v=>v∈endpointSet G (U \ (F:Set _)) s (fun j=>a j.val))
 have e:C \ c⊆(s228 G s a F).toFinset:=by
  intro v hv
  obtain ⟨hc,no⟩:=k5.mp hv
  obtain ⟨f,out,ins,inj,sep,att,path⟩:=base hc
  refine k47.mpr ⟨f,out,fun i eq=>away (eq ▸ ins i),inj,sep,att,path,?_⟩
  by_contra! miss
  exact no (k0.mpr ⟨hc,f,out,fun i=>⟨ins i,miss i⟩,inj,sep,att,path⟩)
 have r:=(k3 e).trans ((s231 G s a F L k).trans
  (natMulR L fit))
 have d:=card_sdiff_add_card_eq_card (filter_subset (s:=C)
  (fun v=>v∈endpointSet G (U \ (F:Set _)) s (fun j=>a j.val)))
 change (C \ c).card+c.card=C.card at d
 change 2*c.card<N at low
 rw [k29] at o
 omega
end
section
open Finset
theorem u363 {V ι:Type*} [k58 V] [k58 ι]
 (A:FSet V) (J:FSet ι) (label:V→ι) (K:ℕ)
 (ok:FSet V→Prop) (start:ok ∅)
 (extend:∀ I⊆J,∀ B⊆A,ok B→Set.InjOn label (B:Set V)→B.image label=I →
  ∀ j∈J \ I,K≤(A.filter (fun v=>label v=j∧ok (insert v B))).card):
 ∃ F⊆A.powersetCard J.card,K^J.card≤F.card ∧
  ∀ B∈F,ok B∧Set.InjOn label (B:Set V)∧B.image label=J:=by
 classical
 suffices aux:∀ I⊆J,∃ F⊆A.powersetCard I.card,K^I.card≤F.card ∧
  ∀ B∈F,ok B∧Set.InjOn label (B:Set V)∧B.image label=I from aux J Subset.rfl
 intro I
 induction I using Finset.induction_on with
 | empty =>
   intro _
   exact ⟨{∅},by simp,by simp,by simpa using And.intro start (Set.injOn_empty label)⟩
 | @insert j I hj ih =>
   intro sub
   have g:I⊆J:=(subset_insert j I).trans sub
   obtain ⟨F,hF,size,good⟩:=ih g
   let b B:=A.filter (fun v=>label v=j∧ok (insert v B))
   let f (B:FSet V):=(b B).image (fun v=>insert v B)
   have a B (hB:B∈F) v (hv:v∈B):label v≠j:=by
    intro eq
    exact hj ((good B hB).2.2 ▸ eq ▸ k6 label hv)
   have c B (hB:B∈F) v (hv:v∈b B):
    (insert v B).filter (fun w=>label w≠j)=B:=by
    ext w
    have eq:=(k0.mp hv).2.1
    simp only [k0,k12]
    exact ⟨fun ⟨h,ne⟩=>h.resolve_left (fun e=>ne (e ▸ eq)),
     fun h=>⟨k81 h,a B hB w h⟩⟩
   have d B (hB:B∈F) v (hv:v∈b B):v∉B:=
    fun hb=>a B hB v hb (k0.mp hv).2.1
   have n:(F:Set (FSet V)).PairwiseDisjoint f:=by
    intro B hB C hC ne
    apply k25.mpr
    intro S hs ht
    obtain ⟨v,hv,rfl⟩:=k1.mp hs
    obtain ⟨w,hw,eq⟩:=k1.mp ht
    exact ne ((c B hB v hv).symm.trans ((k56 (fun T:FSet V =>
     T.filter (fun y=>label y≠j)) eq.symm).trans (c C hC w hw)))
   refine ⟨F.biUnion f,?_,?_,?_⟩
   · intro S hs
     obtain ⟨B,hB,hn⟩:=k8.mp hs
     obtain ⟨v,hv,rfl⟩:=k1.mp hn
     obtain ⟨ba,bc⟩:=k19.mp (hF hB)
     exact k19.mpr ⟨insert_subset (k0.mp hv).1 ba,by simp [d B hB v hv,hj,bc]⟩
   · rw [card_biUnion n,card_insert_of_notMem hj,k61]
     calc
      _≤F.card*K:=natMulR _ size
      _ = ∑ _B∈F,K:=by simp
      _≤_:=k4 fun B hB=>by
       have ⟨ho,hi,he⟩:=good B hB
       have i:=extend I g B (k19.mp (hF hB)).1 ho hi he j
        (k5.mpr ⟨sub (mem_insert_self _ _),hj⟩)
       refine i.trans_eq (card_image_of_injOn ?_).symm
       intro v hv w hw eq
       have k:v∈insert w B:=by
        rw [← show insert v B=insert w B from eq]
        exact mem_insert_self _ _
       exact (k12.mp k).resolve_right (d B hB v hv)
   · intro S hs
     obtain ⟨B,hB,hn⟩:=k8.mp hs
     obtain ⟨v,hv,rfl⟩:=k1.mp hn
     obtain ⟨_,lv,hok⟩:=k0.mp hv
     obtain ⟨_,inj,img⟩:=good B hB
     refine ⟨hok,?_,by simp [lv,img]⟩
     intro u hu w hw eq
     rcases k12.mp hu with eu | bu <;> rcases k12.mp hw with ew | bw
     · exact eu.trans ew.symm
     · exact k115 (a B hB w bw (eq.symm.trans ((k56 label eu).trans lv)))
     · exact k115 (a B hB u bu (eq.trans ((k56 label ew).trans lv)))
     · exact inj bu bw eq
end
section
end
section
open Finset
theorem s236 {V ι:Type*} [k58 V] [k58 ι]
 (A reserved:FSet V) (J:FSet ι) (label:V→ι) (K p:ℕ)
 (witness:V→FSet V→Prop) (size:∀ v∈A,∀ T,witness v T→T.card≤p)
 (enough:∀ j∈J,∀ F:FSet V,F.card≤ reserved.card+p*J.card →
  K≤(A.filter (fun v=>label v=j∧∃ T,witness v T∧k57 T F)).card):
 ∃ F⊆A.powersetCard J.card,K^J.card≤F.card∧∀ B∈F,
  (∃ w:V→FSet V,(∀ v∈B,witness v (w v)∧k57 (w v) reserved) ∧
   k87 (B:Set V) w) ∧
  Set.InjOn label (B:Set V)∧B.image label=J:=by
 classical
 let ok (B:FSet V):=∃ w:V→FSet V,
  (∀ v∈B,witness v (w v)∧k57 (w v) reserved)∧k87 (B:Set V) w
 apply u363 A J label K ok
 · exact ⟨fun _=>∅,by simp,by simp⟩
 intro I sub B hB hGood inj eq j hj
 obtain ⟨w,hw,dis⟩:=hGood
 let a:=reserved∪B.biUnion w
 have g:B.card≤J.card:=by
  rw [← card_image_of_injOn inj,eq]
  exact k3 sub
 have e:a.card≤ reserved.card+p*J.card:=calc
  _≤ reserved.card+(B.biUnion w).card:=k22 _ _
  _≤ reserved.card+∑ v∈B,(w v).card:=Nat.add_le_add_left k7 _
  _≤ reserved.card+∑ _v∈B,p:=Nat.add_le_add_left
   (k4 fun v hv=> size v (hB hv) _ (hw v hv).1) _
  _≤_:=by simpa [k28] using Nat.add_le_add_left (natMulL p g) reserved.card
 refine (enough j (k5.mp hj).1 a e).trans (k3 ?_)
 intro v hv
 obtain ⟨ha,lv,T,wt,free⟩:=k0.mp hv
 have d:v∉B:=fun b=>(k5.mp hj).2 (eq ▸ lv ▸ k6 label b)
 let w' (u:V):=if u=v then T else w u
 have c u (hu:u∈B):w' u=w u:=by
  dsimp only [w']
  exact if_neg (fun h:u=v=>d (h ▸ hu))
 have f u (hu:u∈B):k57 T (w u):=free.mono_right
  (fun x hx=>k15 _ (k8.mpr ⟨u,hu,hx⟩))
 refine k0.mpr ⟨ha,lv,w',?_,?_⟩
 · intro u hu
   rcases k12.mp hu with rfl | h
   · rw [show w' u=T from if_pos rfl]
     exact ⟨wt,free.mono_right subset_union_left⟩
   · rw [c u h]; exact hw u h
 · intro u hu z hz ne
   change k57 (w' u) (w' z)
   rcases k12.mp hu with eu | bu <;> rcases k12.mp hz with ez | bz
   · exact k115 (ne (eu.trans ez.symm))
   · rw [eu,show w' v=T from if_pos rfl,c z bz]
     exact f z bz
   · rw [ez,show w' v=T from if_pos rfl,c u bu]
     exact (f u bu).symm
   · rw [c u bu,c z bz]; exact dis bu bz ne
end
section
open MeasureTheory Finset
theorem u365 {n:ℕ} {ι κ:Type*} (t:UnitI)
 (I:FSet ι) (choices:ι→FSet κ)
 (old:ι→FSet (Sym2 (Fin n))) (E:ι→κ→FSet (Sym2 (Fin n)))
 (nonloop:∀ i∈I,∀ j∈choices i,∀ e∈old i∪E i j,¬ e.IsDiag)
 (cost:ℝ) (rows:∀ i∈I,(∑ j∈choices i,(t:ℝ)^(E i j \ old i).card)≤ cost)
 (threshold:ℕ):
 let spoiled (G:SGraph (Fin n)) i:=(old i:Set _)⊆G.edgeSet ∧
  ∃ j∈choices i,(E i j:Set _)⊆G.edgeSet
 (threshold:ℝ)*(k78 (Fin n) t).real
  {G | threshold≤(I.filter (spoiled G)).card}≤(∑ i∈I,(t:ℝ)^(old i).card)*cost:=by
 classical
 intro spoiled
 let μ:=k78 (Fin n) t
 have b i (hi:i∈I):μ.real {G | spoiled G i}≤(t:ℝ)^(old i).card*cost:=by
  let a j:={G:SGraph (Fin n) | ((old i∪E i j:FSet _):Set _)⊆G.edgeSet}
  have row j (hj:j∈choices i):μ.real (a j)=(t:ℝ)^(old i).card*(t:ℝ)^(E i j \ old i).card:=by
   rw [show μ.real (a j)=(t:ℝ)^(old i∪E i j).card from
    s151 n t _ (nonloop i hi j hj),← k60]
   congr 1
   rw [Nat.add_comm,card_sdiff_add_card,union_comm]
  calc
   _≤μ.real (⋃ j∈choices i,a j):=by
    apply probMono (μ:=μ) _ (measFinite _ _)
    rintro G ⟨paid,j,hj,extra⟩
    exact k48.mpr ⟨j,hj,fun e he=>(k16.mp he).elim
     (fun h=>paid h) (fun h=>extra h)⟩
   _≤ ∑ j∈choices i,μ.real (a j):=probUnionFin _ _
   _=(t:ℝ)^(old i).card*∑ j∈choices i,(t:ℝ)^(E i j \ old i).card:=by
    rw [mul_sum]; exact k132 rfl row
   _≤_:=mulLeft (rows i hi) (k64 t.property.1 _)
 have c (G:SGraph (Fin n)):
  (if threshold≤(I.filter (spoiled G)).card then (threshold:ℝ)*μ.real {G} else 0) ≤
   ∑ i∈I,if spoiled G i then μ.real {G} else 0:=by
  rw [← sum_filter,sum_const,nsmul_eq_mul]
  split_ifs with h
  · exact mulRight (by exact_mod_cast h) probNonneg
  · exact k67 (castPos _) probNonneg
 change (threshold:ℝ)*μ.real {G | _}≤_
 rw [← atoms,mul_sum]
 calc
  _≤ ∑ G,∑ i∈I,if spoiled G i then μ.real {G} else 0:=by
   apply k4
   intro G _
   simpa only [mul_ite,mul_zero] using c G
  _ = ∑ i∈I,μ.real {G | spoiled G i}:=by
   rw [sum_comm]
   apply k132 rfl
   intro i _
   rw [← atoms μ (fun G=> spoiled G i)]
   apply k132 rfl
   intro G _
   by_cases yes:spoiled G i <;> simp only [yes,if_true,if_false]
  _≤ ∑ i∈I,(t:ℝ)^(old i).card*cost:=k4 b
  _=_:=(sum_mul _ _ _).symm
end
section
namespace Tower
open Finset MeasureTheory
noncomputable def separatedChoices {p q n:ℕ} (G:SGraph (Fin n))
 (U:Set (Fin n)) (t:Root p q) (base:s4 t→Fin n)
 (reserved B:FSet (Fin n)) (rel:Fin n→Fin n→Prop):FSet (FSet (Fin n)):=
 let A:=(endpointSet G U t base).toFinset
 let label:=fun v=>B.filter (rel v)
 (A.powersetCard B.powerset.card).filter fun L =>
  Set.InjOn label (L:Set _)∧L.image label=B.powerset ∧
  ∃ w:Fin n→FSet (Fin n),(∀ v∈L,(w v).card≤p∧k57 (w v) reserved ∧
   v∈endpointSet G (U∩(w v:Set _)) t base)∧k87 (L:Set _) w
theorem u367 {p q:ℕ} (hp:0<p) (hpq:p<q) (cop:p.Coprime q)
 (hα:0<(p:ℝ)/q) (s t:Root p q) (hs:s.1.val=0) (ht:t.1.val=p-1) (hst:t≠s) :
 ∃ M,∀ m≥M,
 let n:=scale q m
 let D:=zd (m-1)
 let N:=2^(8*D^10*p-D^4)
 ∀ J:FSet (Fin n),4*(J.card+fcard (Parameters s t))*2^(2*D^2)≤n →
 (sparseRG n ((p:ℝ)/q) hα).real {G |
  ∃ a:Fin (fcard (Parameters s t))→Fin n,k53 a ∧
  ∃ B F:FSet (Fin n),B.card≤zd (m-2)∧(∀ z∈B,¬ named a z) ∧
   F.card+p*B.powerset.card≤2*p*D ∧
   let U:=(k46 a)ᶜ \ (J:Set (Fin n))
   let rel:=fun v z=>pathInside G U (s193 s t a v z)
   (separatedChoices G U t (levelRoots s t a) F B rel).card<(N/2)^B.powerset.card} ≤
   8*(n:ℝ)⁻¹:=by
 classical
 obtain ⟨m₁,trace⟩:=u352 hp hpq cop hα s t hs ht hst
 obtain ⟨m₂,sep⟩:=u362 hp hpq.le cop hα t
 refine ⟨max m₁ m₂,fun m hm=>?_⟩
 intro n D N J fit
 let μ:=sparseRG n ((p:ℝ)/q) hα
 have:ProbMeas μ:=by dsimp [μ,sparseRG]; infer_instance
 have h₁:=trace m (by omega) J fit
 have h₂:=sep m (by omega)
 dsimp only at h₂
 refine (probMono (μ:=μ) (s₂:=_∪_) ?_ (measFinite _ _)).trans
  ((probUnion _ _).trans ((k62 h₁ h₂).trans (by change 7*(n:ℝ)⁻¹+(n:ℝ)⁻¹≤8*(n:ℝ)⁻¹; linarith)))
 rintro G ⟨a,ha,B,F,sz,away,room,low⟩
 change _∨_
 by_contra none
 have e:=not_or.mp none
 obtain ⟨f,hf,fr,fb⟩:=s85 s t a ha
 let U:=(k46 a)ᶜ \ (J:Set (Fin n))
 let A:=(endpointSet G U t (levelRoots s t a)).toFinset
 let rel:=fun v z=>pathInside G U (s193 s t a v z)
 let c:=fun v=>B.filter (rel v)
 let d (v:Fin n) (T:FSet (Fin n)):=
  T.card≤p∧v∈endpointSet G (U∩(T:Set _)) t (levelRoots s t a)
 have fe:(fun j:s4 t=>f j.val)=levelRoots s t a:=funext fb
 have b:f t∉U:=fun h=>h.1 (fr ⟨t,rfl⟩)
 obtain ⟨H,sub,num,legal⟩:=s236 A F B.powerset c (N/2) p d
  (fun _ _ _ h=>h.1) (by
   intro S hS X hX
   let C:=A.filter (fun v=>c v=S)
   have u:N≤C.card:=k74 fun bad =>
    e.1 ⟨a,ha,B,sz,away,S,k133.mp hS,bad⟩
   have o:(C:Set _)⊆endpointSet G U t (fun j=>f j.val):=by
    rw [fe]; exact fun _ h=>k47.mp (k0.mp h).1
   have k:N≤2*(C.filter (fun v=>v∈endpointSet G (U \ (X:Set _)) t
    (fun j=>f j.val))).card:=k74 fun bad =>
    e.2 ⟨f,hf,U,C,X,b,hX.trans room,o,u,bad⟩
   rw [fe] at k
   refine (show N/2≤(C.filter (fun v=>v∈endpointSet G (U \ (X:Set _)) t (levelRoots s t a))).card by omega).trans (k3 ?_)
   intro v hv
   obtain ⟨vc,g,out,inside,inj,off,atts,edges⟩:=k0.mp hv
   let T:=univ.image g
   have r (i:Fin p):g i∈T:=k6 _ (k2 _)
   simp only [k0]
   refine ⟨(k0.mp vc).1,(k0.mp vc).2,T,⟨?_,g,out,
    fun i=>⟨(inside i).1,r i⟩,inj,off,atts,edges⟩,?_⟩
   · exact k11.trans (by simp)
   · apply Finset.disjoint_left.mpr
     rintro _ hvx hx
     obtain ⟨i,_,rfl⟩:=k1.mp hvx
     exact (inside i).2 hx)
 exact low.not_ge (num.trans (k3 (by
  intro L hL
  obtain ⟨⟨w,hw,dis⟩,inj,all⟩:=legal L hL
  exact k0.mpr ⟨sub hL,inj,all,w,fun v hv =>
   ⟨(hw v hv).1.1,(hw v hv).2,(hw v hv).1.2⟩,dis⟩)))
end Tower
end
section
namespace Tower
open Finset MeasureTheory
theorem u368 {p q n m I:ℕ} (s t:Root p q) (ne:t≠s)
 (h:UnitI) (a:Fin (fcard (Parameters s t))→Fin n)
 (ha:k53 a) (primed:s4 t→Fin n) (P Q:FSet (Fin n))
 (pq:k57 P Q) (outside:∀ j,primed j∉Q)
 (unP:∀ v∈P,¬ named a v) (S:FSet (Fin m)) (ε:ℝ) (hε:0≤ε) :
 let c:=s193 s t a
 let b (x:Fin m→Fin n) i (j:s4 t):=c (x i) (s192 s t a) j.val
 let A (G:SGraph (Fin n)):=(endpointSet G P t primed).toFinset∩P
 let W (x:Fin m→Fin n) G i:=(endpointSet G Q t (b x i)).toFinset
 let u x G:=(1-(h:ℝ))^((univ \ S).biUnion (W x G)).card *
  ∏ i∈S,(1-(1-(h:ℝ))^(s156 univ (W x G) i).card)
 (k78 (Fin n) h).real {G |
  ∃ x:Fin m→Fin n,(∀ i,x i∉P∧¬ named a (x i)) ∧
   (I:ℝ)≤u x G*(A G).card/2∧k113 (-u x G*(A G).card/8)≤ε ∧
   ((A G).filter (fun v=>∀ i,pathInside G Q (c (x i) v)↔i∈S)).card≤I} ≤
  ((n:ℝ)^m)*ε:=by
 classical
 intro c b A W u
 let μ:=k78 (Fin n) h
 let g (x:Fin m→Fin n):={G:SGraph (Fin n) |
  (∀ i,x i∉P∧¬ named a (x i))∧(I:ℝ)≤u x G*(A G).card/2 ∧
  k113 (-u x G*(A G).card/8)≤ε ∧
  ((A G).filter (fun v=>∀ i,pathInside G Q (c (x i) v)↔i∈S)).card≤I}
 have r (x:Fin m→Fin n):μ.real (g x)≤ε:=by
  by_cases allowed:∀ i,x i∉P∧¬ named a (x i)
  · have y (i:Fin m) (_hi:i∈univ) (j:s4 t):b x i j∉P:=by
      dsimp only [b,c,s193]
      split_ifs with hs ht
      · exact (allowed i).1
      · exact k115 (j.property ht)
      · exact fun hv=>unP _ hv ⟨_,rfl⟩
    have o:=s19 (I:=I) h P Q P pq pq t t primed outside univ S (subset_univ S) (b x) y ε hε
    refine (probMono (μ:=μ) ?_ (measFinite _ _)).trans o
    rintro G ⟨_,large,small,low⟩
    refine ⟨large,small,k68 (k3 ?_) low⟩
    intro v hv
    simp only [k0] at hv
    obtain ⟨hv,table⟩:=hv
    have k:v∈P:=(k125.mp hv).2
    refine k0.mpr ⟨hv,fun i=>?_⟩
    have ct:c (x i) v t=v:=by simp [c,s193,ne]
    have w:(fun j:s4 t=>c (x i) v j.val)=b x i:=by
     funext j; have z:=j.property; dsimp only [b,c,s193]; split_ifs <;> rfl
    have f:=s137 G (Q:Set _) t (c (x i) v)
     (s194 s t a ha (fun e=>(allowed i).1 (e ▸ k)) (allowed i).2 (unP v k))
     (by rw [ct]; exact fun hvQ=>Finset.disjoint_left.mp pq k hvQ)
    rw [ct,w] at f
    exact f.trans (by simpa only [W,k47] using table i (k2 i))
  · have d:g x = ∅:=Set.eq_empty_iff_forall_notMem.mpr fun _ hg=>allowed hg.1
    simpa only [d,measureReal_empty] using hε
 calc
  _≤μ.real (⋃ x∈(univ:FSet (Fin m→Fin n)),g x):=by
   apply probMono (μ:=μ) _ (measFinite _ _)
   rintro G ⟨x,hx⟩
   exact k48.mpr ⟨x,k2 _,hx⟩
  _≤ ∑ x:Fin m→Fin n,μ.real (g x):=probUnionFin _ _
  _≤ ∑ _x:Fin m→Fin n,ε:=k4 fun i _=>r i
  _=_:=by simp
end Tower
end
section
open Finset
private theorem u369 {p q R:ℕ} (hp:0<p) (hpq:p≤q) (t:Root p q)
 (a:Root p q→Fin (R^q)) (w:Fin p→Fin (R^q))
 (hw:w∈(s102 hp hpq t a).paths) {e} (he:e∈(s102 hp hpq t a).E w) :
 (∃ i r,e=s(w i,a r))∨∃ i j,e=s(w i,w j):=by
 have hi:k53 (k50 a w):=(k0.mp hw).2
 have h:=(k17.mp he).2
 change e∈(u25 p q (range p)).image (Sym2.map (u161 (a t) a w)) at h
 rw [← s209 hp hpq (a t) a w hi] at h
 obtain ⟨d,hd,rfl⟩:=k124.mp h
 rcases (s112 _ _).mp hd with ⟨r,rfl⟩ | ⟨i,j,_,rfl⟩
 · exact k80 ⟨r.1,r,rfl⟩
 · exact k81 ⟨j,i,rfl⟩
theorem u370 {p q R a l:ℕ} (hp:0<p) (hpq:p≤q)
 (t:Root p q) (root:(Fin a ⊕ Fin l)→Root p q→Fin (R^q))
 (w:(Fin a ⊕ Fin l)→Fin p→Fin (R^q)) (parent:Fin l→Fin a)
 (legal:∀ i,w i∈(s102 hp hpq t (root i)).paths)
 (dis:k53 (k54 w))
 (away:∀ i j k r,w i j≠root k r) :
 let E i:=(s102 hp hpq t (root i)).E (w i)
 let star (k:Fin l):=s(w (.inl (parent k)) t.1,w (.inr k) t.1)
 ((univ.biUnion E)∪univ.image star).card=(q-1)*a+q*l:=by
 classical
 intro E star
 let d (v:Fin (R^q)):Option (Fin a ⊕ Fin l):=
  if h:∃ b,k54 w b=v then some h.choose.1 else none
 have g i j:d (w i j)=some i:=by
  have ex:∃ b,k54 w b=w i j:=⟨(i,j),rfl⟩
  dsimp only [d]
  rw [dif_pos ex]
  exact k56 (fun b=> some (k118 b)) (dis (a₂:=(i,j)) ex.choose_spec)
 have o i r:d (root i r)=none:=by
  exact dif_neg (by rintro ⟨⟨k,j⟩,h⟩; exact away k j i r h)
 have c i {e} (he:e∈E i) :
  Sym2.map d e=s(some i,none)∨Sym2.map d e=s(some i,some i):=by
  rcases u369 hp hpq t (root i) (w i) (legal i) he with
   ⟨j,r,rfl⟩ | ⟨j,k,rfl⟩ <;> simp [g,o]
 have f:((univ:FSet (Fin a ⊕ Fin l)):Set _).PairwiseDisjoint E:=by
  intro i _ j _ ne
  apply Finset.disjoint_left.mpr
  intro e hi hj
  rcases c i hi with h | h <;> rcases c j hj with k | k <;>
   have n:=Sym2.eq_iff.mp (h.symm.trans k) <;> simp_all
 have st k:Sym2.map d (star k)=s(some (.inl (parent k)),some (.inr k)):=by
  simp [star,g]
 have x:k57 (univ.biUnion E) (univ.image star):=by
  apply Finset.disjoint_left.mpr
  intro e he hs
  obtain ⟨i,_,hi⟩:=k8.mp he
  obtain ⟨k,_,rfl⟩:=k1.mp hs
  rcases c i hi with h | h <;> have n:=Sym2.eq_iff.mp (h.symm.trans (st k)) <;>
   cases i <;> simp_all
 have y:k53 star:=by
  intro j k n
  have eq:=(st j).symm.trans ((k56 (Sym2.map d) n).trans (st k))
  have u:parent j=parent k∧j=k:=by simpa using Sym2.eq_iff.mp eq
  exact u.2
 rw [card_union_of_disjoint x,card_biUnion f,k18 _ y]
 simp only [show ∀ i,(E i).card=q-1 from fun i=>(s102 hp hpq t (root i)).card _ (legal i),
  sum_const,k10,Fintype.card_sum,k92,nsmul_eq_mul]
 have eq:=subAdd (by omega:1≤q)
 change (a+l)*(q-1)+l=_
 calc
  _=(q-1)*a+((q-1)+1)*l:=by ring
  _=_:=by rw [eq]
end
section
open Finset
theorem u371 {p q R a l:ℕ} (hp:0<p) (hpq:p≤q)
 (first t:Root p q) (hf:first.1.val=0)
 (root:(Fin a ⊕ Fin l)→Root p q→Fin (R^q))
 (w:(Fin a ⊕ Fin l)→Fin p→Fin (R^q)) (parent:Fin l→Fin a)
 (legal:∀ i,w i∈(s102 hp hpq t (root i)).paths)
 (dis:k53 (k54 w))
 (away:∀ i j k r,w i j≠root k r)
 (U:Set (Fin (R^q))) (clean:∀ i j,root i j∉U)
 (d:Root p q→Fin (R^q)) (i j:Fin a ⊕ Fin l)
 (left:d first=w i t.1) (right:d t=w j t.1)
 (ne:k50 id parent i≠k50 id parent j)
 (old:SGraph (Fin (R^q)))
 (paid:old.edgeSet⊆↑(univ.biUnion (fun k=>(s102 hp hpq t (root k)).E (w k)) ∪
  univ.image (fun z=> s(w (.inl (parent z)) t.1,w (.inr z) t.1)) ) ) :
 ¬ pathInside old U d:=by
 classical
 let n (v:Fin (R^q)):Option (Fin a):=
  if h:∃ b,k54 w b=v then some (k50 id parent h.choose.1) else none
 have g k u:n (w k u)=some (k50 id parent k):=by
  have ex:∃ b,k54 w b=w k u:=⟨(k,u),rfl⟩
  dsimp only [n]
  rw [dif_pos ex]
  exact k56 (fun b=> some (k50 id parent (k118 b))) (dis (a₂:=(k,u)) ex.choose_spec)
 have f k r:root k r∉insert (d first) (insert (d t) U):=by
  rintro (h|h|h)
  · exact away i t.1 k r (h.trans left).symm
  · exact away j t.1 k r (h.trans right).symm
  · exact clean k r h
 apply s140 old U n first t hf d
 · simpa only [left,right,g,ne_eq,Option.some.injEq] using ne
 · intro u hu v hv adj
   rcases k16.mp (paid (show s(u,v)∈old.edgeSet from adj)) with e | e
   · obtain ⟨k,_,e⟩:=k8.mp e
     rcases u369 hp hpq t (root k) (w k) (legal k) e with
      ⟨z,r,h⟩ | ⟨b,c,h⟩
     · rcases Sym2.eq_iff.mp h with ⟨_,rfl⟩ | ⟨rfl,_⟩
       · exact k115 (f k r hv)
       · exact k115 (f k r hu)
     · rcases Sym2.eq_iff.mp h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> rw [g,g]
   · obtain ⟨k,_,h⟩:=k1.mp e
     rcases Sym2.eq_iff.mp h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> rw [g,g] <;> rfl
end
section
open Finset
theorem u372 {ι κ:Type*} [k58 ι] [k58 κ]
 (C:FSet ι) (raw kept:ι→FSet κ) (c₀ m₀:ℝ) (hm:0< m₀)
 (chains:c₀≤C.card) (markers:∀ i∈C,m₀≤(raw i).card)
 (sub:∀ i∈C,kept i⊆raw i)
 (loss:(∑ i∈C,((raw i \ kept i).card:ℝ))≤ c₀*m₀/8) :
 3*c₀/4≤(C.filter (fun i=> m₀/2≤(kept i).card)).card:=by
 classical
 let b:=C.filter (fun i=> m₀/2≤(kept i).card)
 have d (i) (hi:i∈C \ b):m₀/2≤((raw i \ kept i).card:ℝ):=by
  obtain ⟨mem,no⟩:=k5.mp hi
  have j:¬ m₀/2≤(kept i).card:=fun h=>no (k0.mpr ⟨mem,h⟩)
  have c:=card_sdiff_add_card_eq_card (sub i mem)
  have f:((raw i \ kept i).card:ℝ)+(kept i).card=(raw i).card:=by exact_mod_cast c
  linarith [markers i mem]
 have e:((C \ b).card:ℝ)*(m₀/2)≤ c₀*m₀/8:=calc
  _ = ∑ _i∈C \ b,m₀/2:=by simp
  _≤ ∑ i∈C \ b,((raw i \ kept i).card:ℝ):=k4 d
  _≤ ∑ i∈C,((raw i \ kept i).card:ℝ):=
   k24 sdiff_subset (fun _ _ _=>castPos _)
  _≤_:=loss
 have g:((C \ b).card:ℝ)≤ c₀/4:=by
  apply le_of_mul_le_mul_right (a:=m₀/2) _ (by positivity)
  linarith only [e]
 have c:=card_sdiff_add_card_eq_card (show b⊆C from filter_subset _ _)
 have f:((C \ b).card:ℝ)+b.card=C.card:=by exact_mod_cast c
 change 3*c₀/4≤(b.card:ℝ)
 linarith
theorem u373 (p q a l:ℕ) (hq:0<q) (R K:ℝ) (hr:0<R) (hk:0<K) :
 (R^q/K)^(p*a)*(R^q)^(p*l)*((R^p)⁻¹)^((q-1)*a+q*l)=(R^p/K^p)^a:=by
 have h:(R^q)^p=(R^p)^(q-1)*(R^p):=by
  rw [← k61,subAdd hq,← k59,← k59,k28]
 have b:(R^q/K)^p*((R^p)⁻¹)^(q-1)=R^p/K^p:=by
  rw [div_pow,h,k145]
  field_simp
 have c:(R^q)^p*((R^p)⁻¹)^q=1:=by
  rw [k145,← k59,← k59,k28 q p]
  field_simp
 calc
  _=((R^q/K)^p*((R^p)⁻¹)^(q-1))^a*((R^q)^p*((R^p)⁻¹)^q)^l:=by
   rw [k60,k59,k59,k59,k59,k137,k137]
   ring
  _=_:=by rw [b,c,one_pow,k141]
end
section
open Finset
theorem u374 {p q R a l:ℕ} (hp:0<p) (hpq:p≤q) (hR:0<R)
 (t:Root p q) (root:(Fin a ⊕ Fin l)→Root p q→Fin (R^q)) (parent:Fin l→Fin a)
 (B:Fin a→FSet (Fin (R^q))) (K:ℝ) (hK:0<K)
 (thin:∀ i,((B i).card:ℝ)≤(R:ℝ)^q/K)
 (I:FSet ((Fin a→Fin p→Fin (R^q)) × (Fin l→Fin p→Fin (R^q))))
 (inside:∀ f∈I,∀ i j,f.1 i j∈B i)
 (legal:∀ f∈I,∀ i,k50 f.1 f.2 i∈(s102 hp hpq t (root i)).paths)
 (dis:∀ f∈I,k53 (k54 (k50 f.1 f.2)))
 (away:∀ f∈I,∀ i j k r,k50 f.1 f.2 i j≠root k r) :
 let E (f:(Fin a→Fin p→Fin (R^q)) × (Fin l→Fin p→Fin (R^q))):=
  (univ.biUnion (fun i=>(s102 hp hpq t (root i)).E (k50 f.1 f.2 i))) ∪
   univ.image (fun k=> s(f.1 (parent k) t.1,f.2 k t.1))
 ∑ f∈I,((R:ℝ)^p)⁻¹^(E f).card≤((R:ℝ)^p/K^p)^a:=by
 classical
 intro E
 let X:=Fintype.piFinset (fun i:Fin a=>Fintype.piFinset (fun _:Fin p=>B i))
 have e:I⊆X ×ˢ univ:=fun f hf=>k13.mpr
  ⟨Fintype.mem_piFinset.mpr (fun i=>Fintype.mem_piFinset.mpr (inside f hf i)),k2 _⟩
 have g:(I.card:ℝ)≤((R:ℝ)^q/K)^(p*a)*((R:ℝ)^q)^(p*l):=by
  have c:=k3 e
  rw [card_product,k10,Fintype.card_fun,Fintype.card_fun,k92,
   k92,k92] at c
  have xc:X.card = ∏ i:Fin a,(B i).card^p:=by simp [X,Fintype.card_piFinset]
  rw [xc] at c
  have d:(I.card:ℝ)≤(∏ i:Fin a,((B i).card:ℝ)^p)*(((R:ℝ)^q)^p)^l:=by
   exact_mod_cast c
  have b:(∏ i:Fin a,((B i).card:ℝ)^p)≤ ∏ _i:Fin a,((R:ℝ)^q/K)^p:=by
   exact Finset.prod_le_prod (fun i _=>by positivity) (fun i _=>powLeft
    (castPos _) (thin i) p)
  simpa only [prod_const,k10,k92,k59] using
   d.trans (mulRight b (by positivity))
 have card (f) (hf:f∈I):(E f).card=(q-1)*a+q*l:=
  u370 hp hpq t root (k50 f.1 f.2) parent (legal f hf) (dis f hf) (away f hf)
 calc
  _=(I.card:ℝ)*((R:ℝ)^p)⁻¹^((q-1)*a+q*l):=by
   rw [← nsmul_eq_mul,← sum_const]
   exact k132 rfl fun f hf=>by rw [card f hf]
  _≤_:=(mulRight g (by positivity)).trans_eq
   (u373 p q a l (hp.trans_le hpq) R K (by exact_mod_cast hR) hK)
end
section
open Finset
noncomputable def u375 {V:Type*} [k58 V]
 (step:(i:ℕ)→(Fin i→V)→FSet V):(i:ℕ)→FSet (Fin i→V)
 | 0=>{k85}
 | i+1=>(u375 step i).biUnion fun x=>(step i x).image (k83 (α:=fun _=>V) x)
theorem u376 {V:Type*} [k58 V]
 (step:(i:ℕ)→(Fin i→V)→FSet V) (m:ℕ) (count:ℕ→ℕ)
 (enough:∀ i< m,∀ x∈u375 step i,count i≤(step i x).card) :
 ∏ i∈range m,count i≤(u375 step m).card:=by
 classical
 induction m with
 | zero=> simp [u375]
 | succ m ih =>
   have a:((u375 step m:FSet _):Set _).PairwiseDisjoint
    (fun x=>(step m x).image (k83 (α:=fun _=>V) x)):=by
    intro x _ y _ ne
    apply Finset.disjoint_left.mpr
    rintro z hx hy
    obtain ⟨u,_,rfl⟩:=k1.mp hx
    obtain ⟨v,_,eq⟩:=k1.mp hy
    apply ne
    simpa only [Fin.init_snoc] using (k56 Fin.init eq).symm
   have b (x:Fin m→V):k53 (k83 (α:=fun _=>V) x):=by
    intro u v eq
    simpa only [Fin.snoc_last] using congrFun eq (k82 m)
   rw [prod_range_succ,u375,card_biUnion a]
   calc
    _≤(u375 step m).card*count m:=natMulR _ (ih
     (fun i hi=>enough i (by omega)))
    _ = ∑ _∈u375 step m,count m:=by simp
    _≤_:=k4 fun x hx=>(enough m (by omega) x hx).trans_eq
     (k18 (step m x) (b x)).symm
theorem u377 {V ι:Type*} [Fintype ι] [k58 V]
 (P:ι→FSet V) (sep:Pairwise (fun i j=>k57 (P i) (P j)))
 (F:FSet (ι→V)) (legal:∀ x∈F,∀ i,x i∈P i) :
 (F.image (fun x=>univ.image x)).card=F.card:=by
 classical
 apply card_image_of_injOn
 intro x hx y hy eq
 funext i
 change univ.image x=univ.image y at eq
 have a:x i∈univ.image y:=eq ▸ k6 x (k2 i)
 obtain ⟨j,_,hit⟩:=k1.mp a
 obtain rfl:i=j:=by
  by_contra ne
  exact Finset.disjoint_left.mp (sep ne) (legal x hx i) (hit ▸ legal y hy j)
 exact hit.symm
end
section
open Finset
theorem separated_paid_extra {p q R a l:ℕ} (hp:0<p) (hpq:p≤q)
 (first t:Root p q) (diff:first≠t) (hf:first.1.val=0)
 (root:(Fin a ⊕ Fin l)→Root p q→Fin (R^q))
 (w:(Fin a ⊕ Fin l)→Fin p→Fin (R^q)) (parent:Fin l→Fin a)
 (legal:∀ i,w i∈(s102 hp hpq t (root i)).paths)
 (dis:k53 (k54 w))
 (away:∀ i j k r,w i j≠root k r) (i:Fin a) (base:s4 t→Fin (R^q))
 (other:∀ r,root (.inl i) r≠base ⟨first,diff⟩) (rootAway:∀ k j,w k j≠base ⟨first,diff⟩)
 (U:Set (Fin (R^q))) (clean:∀ k r,root k r∉U) (xc:w (.inl i) t.1∉U)
 (A:Set (Fin (R^q))) (lev:∀ k,parent k=i→w (.inr k) t.1∈A)
 (old:SGraph (Fin (R^q)))
 (paid:old.edgeSet⊆↑(univ.biUnion (fun k=>(s102 hp hpq t (root k)).E (w k)) ∪
  univ.image (fun z=> s(w (.inl (parent z)) t.1,w (.inr z) t.1))))
 (z:Fin (R^q)) (hz:z∉A) :
 ¬ (z∈endpointSet old U t base∧old.Adj z (w (.inl i) t.1)):=by
 classical
 let c:=base ⟨first,diff⟩
 let P:Set (Fin (R^q)):=k46 (w (.inl i))
 have f k j:w k j∈P↔k = .inl i:=by
  constructor
  · rintro ⟨u,h⟩
    exact (k56 k118 (dis (a₁:=(.inl i,u)) (a₂:=(k,j)) h)).symm
  · rintro rfl
    exact ⟨j,rfl⟩
 have g k r:root k r∉P:=by rintro ⟨u,h⟩; exact away _ u k r h
 have o:c∉P:=by rintro ⟨u,h⟩; exact rootAway _ u h
 have n:w (.inl i) t.1∈P:=⟨_,rfl⟩
 let V:=insert c U
 have cc:w (.inl i) t.1∉V:=fun h=>h.elim (rootAway _ _) xc
 have rc r:root (.inl i) r∉V:=fun h=>h.elim (other r) (clean _ r)
 apply s116 old first t diff hf base (w (.inl i) t.1) z U A P hz o
 · intro v hv h hA
   rcases k16.mp (paid (show s(v,w (.inl i) t.1)∈old.edgeSet from h)) with e | e
   · obtain ⟨k,_,h⟩:=k8.mp e
     rcases u369 hp hpq t (root k) (w k) (legal k) h with ⟨j,r,h⟩ | ⟨b,d,h⟩
     · rcases Sym2.eq_iff.mp h with ⟨_,h⟩ | ⟨h,_⟩
       · exact k115 (away _ _ k r h)
       · exact k115 (clean k r (h ▸ hv))
     · rcases Sym2.eq_iff.mp h with ⟨rfl,eq⟩ | ⟨rfl,eq⟩
       · exact (f k b).mpr ((f k d).mp (eq ▸ n))
       · exact (f k d).mpr ((f k b).mp (eq ▸ n))
   · obtain ⟨k,_,eq⟩:=k1.mp e
     rcases Sym2.eq_iff.mp eq with ⟨_,im⟩ | ⟨im,eq⟩
     · cases (f (.inr k) t.1).mp (im.symm ▸ n)
     · have x:=k51.inj ((f (.inl (parent k)) t.1).mp (im.symm ▸ n))
       exact k115 (hA (eq ▸ lev k x))
 · intro v hv u hu adj
   have hV:v∈V:=k81 hv
   have hU:u∈V:=hu
   rcases k16.mp (paid (show s(v,u)∈old.edgeSet from adj)) with e | e
   · obtain ⟨k,_,h⟩:=k8.mp e
     rcases u369 hp hpq t (root k) (w k) (legal k) h with ⟨j,r,h⟩ | ⟨b,d,h⟩
     · rcases Sym2.eq_iff.mp h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
       · exact iff_of_false (fun h=>rc r ((f k j).mp h ▸ hU)) (g k r)
       · exact iff_of_false (g k r) (fun h=>rc r ((f k j).mp h ▸ hV))
     · rcases Sym2.eq_iff.mp h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> rw [f,f]
   · obtain ⟨k,_,eq⟩:=k1.mp e
     rcases Sym2.eq_iff.mp eq with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
     · rw [f,f]
       exact iff_of_false (fun e=>cc (k51.inj e ▸ hV)) (by intro e; cases e)
     · rw [f,f]
       exact iff_of_false (by intro e; cases e) (fun e=>cc (k51.inj e ▸ hU))
end
section
namespace Tower
open Finset MeasureTheory
private theorem u379 {n:ℕ} (P Q:FSet (Fin n)) (G H:SGraph (Fin n))
 (seen:∀ e∈univ.filter (fun e:Sym2 (Fin n)=>¬ e.IsDiag ∧
  ∀ v∈P,∀ w∈Q,e≠s(v,w)),e∈G.edgeSet↔e∈H.edgeSet)
 (X:FSet (Fin n)) (side:X=P∨X=Q) :
 ∀ v∉X,∀ w∉X,G.Adj v w↔H.Adj v w:=by
 intro v hv w hw
 by_cases eqn:v=w
 · subst w; simp
 apply seen s(v,w) (k0.mpr ⟨k2 _,by simp [eqn],?_⟩)
 intro i hi j hj eqn
 rcases side with rfl | rfl <;> rcases Sym2.eq_iff.mp eqn with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> contradiction
theorem u380 {p q n I:ℕ} (h:UnitI)
 (P Q:FSet (Fin n)) (pq:k57 P Q) (t:Root p q)
 (base primed:s4 t→Fin n) (hb:∀ j,base j∉P) (hp:∀ j,primed j∉Q)
 (reserved B:FSet (Fin n)) (labels:Fin n→Fin n→Root p q→Fin n)
 (out:∀ v∈Q,∀ z∈B,∀ j,labels v z j∉P) (ε:ℝ) (hε:0≤ε) :
 let C (G:SGraph (Fin n)):=(endpointSet G P t primed).toFinset
 let A (G:SGraph (Fin n)):=(endpointSet G Q t base).toFinset
 let F (G:SGraph (Fin n)):=separatedChoices G Q t base reserved B
  (fun v z=>pathInside G Q (labels v z))
 let k:=B.powerset.card
 let row G:=(F G).card*(h:ℝ)^k*(1-(h:ℝ))^((A G).card-k)
 (k78 (Fin n) h).real {G |
  (I:ℝ)≤ row G*(C G).card/2∧k113 (-row G*(C G).card/8)≤ε ∧
  ((C G).filter (fun x=>(A G).filter (G.Adj x)∈F G)).card≤I}≤ε:=by
 classical
 intro C A F k row
 let c:=univ.filter (fun e:Sym2 (Fin n)=>¬ e.IsDiag∧∀ v∈P,∀ w∈Q,e≠s(v,w))
 have a (G:SGraph (Fin n)) (X:FSet (Fin n)) (b:s4 t→Fin n) :
  (endpointSet G X t b).toFinset⊆X:=by
  intro v hv
  obtain ⟨w,eq,ins,_⟩:=k47.mp hv
  exact eq ▸ ins t.1
 have r (G H:SGraph (Fin n)) (ag:∀ e∈c,e∈G.edgeSet↔e∈H.edgeSet) :
  C G=C H∧A G=A H∧F G=F H:=by
  have op:=u379 P Q G H ag P (k80 rfl)
  have oq:=u379 P Q G H ag Q (k81 rfl)
  have eC:=s55 G H (P:Set _) (Q:Set _) t primed hp oq
  rw [sdiff_eq_left.mpr (Finset.disjoint_coe.mpr pq)] at eC
  have ep (T:Set (Fin n)) (sub:T⊆(Q:Set _)):endpointSet G T t base=endpointSet H T t base:=by
   have e:=s55 G H T (P:Set _) t base hb op
   rwa [sdiff_eq_left.mpr ((Finset.disjoint_coe.mpr pq.symm).mono_left sub)] at e
  have eA:A G=A H:=k56 (fun T:Set (Fin n)=>T.toFinset) (ep _ Subset.rfl)
  refine ⟨k56 (fun T:Set (Fin n)=>T.toFinset) eC,eA,?_⟩
  have f v (hv:v∈Q):B.filter (fun z=>pathInside G Q (labels v z)) =
   B.filter (fun z=>pathInside H Q (labels v z)):=by
   apply k129
   intro z hz
   have i:=s136 G H (Q:Set _) P (labels v z) (out v hv z hz) op
   rwa [sdiff_eq_left.mpr (Finset.disjoint_coe.mpr pq.symm)] at i
  ext L
  simp only [F,separatedChoices,k0]
  change (L∈(A G).powersetCard _∧_)↔(L∈(A H).powersetCard _∧_)
  rw [← eA]
  apply and_congr_right
  intro mem
  have hL:=(k19.mp mem).1.trans (a G Q base)
  have o:=Set.EqOn.injOn_iff (fun {v} (hv:v∈L)=>f v (hL hv))
  have d:=image_congr (fun v hv=>f v (hL hv))
  rw [o,d]
  simp only [ep _ Set.inter_subset_left]
 have g:=u361 (k:=k) (I:=I) h c C A F r ε hε
 refine (probMono (μ:=k78 (Fin n) h) ?_ (measFinite _ _)).trans g
 rintro G ⟨size,budget,low⟩
 refine ⟨filter_subset _ _,pq.mono (a G P primed) (a G Q base),?_,size,budget,low⟩
 intro x hx y hy hxy
 exact (k0.mp hxy).2.2 x (a G P primed hx) y (a G Q base hy) rfl
end Tower
end
section
open Finset MeasureTheory
theorem two_pool_chain_sampling {n k l:ℕ} (t:UnitI) (P Q:FSet (Fin n))
 (sep:k57 P Q) (A:SGraph (Fin n)→FSet (Fin n))
 (F:SGraph (Fin n)→FSet (FSet (Fin n)))
 (M:SGraph (Fin n)→FSet (Fin n)→FSet (FSet (Fin n)))
 (out:∀ G,k57 Q (A G))
 (seenP:∀ G H:SGraph (Fin n),(∀ x∉P,∀ y∉P,G.Adj x y↔H.Adj x y) →
  A G=A H∧F G=F H)
 (seenQ:∀ G H:SGraph (Fin n),(∀ x∉Q,∀ y∉Q,G.Adj x y↔H.Adj x y) →
  A G=A H∧F G=F H∧M G=M H)
 (ε δ:ℝ) (he:0≤ε) (hd:0≤δ) :
 let N (G:SGraph (Fin n)) v:=(A G).filter (G.Adj v)
 (k78 (Fin n) t).real {G |
  k57 P (A G)∧F G⊆(A G).powersetCard k ∧
  (1-(F G).card*(t:ℝ)^k*(1-(t:ℝ))^((A G).card-k))^P.card≤ε ∧
  (∀ C∈F G,M G C⊆(A G).powersetCard l ∧
   (1-(M G C).card*(t:ℝ)^l*(1-(t:ℝ))^((A G).card-l))^Q.card≤δ) ∧
  ¬ ∃ v∈P,N G v∈F G∧∃ w∈Q,N G w∈M G (N G v)}≤ε+δ:=by
 classical
 intro N
 let μ:=k78 (Fin n) t
 let b (G:SGraph (Fin n)):=P.filter (fun v=>N G v∈F G)
 let a (G:SGraph (Fin n)):=if h:(b G).Nonempty then N G ((b G).min' h) else ∅
 have f G H (ag:∀ x∉Q,∀ y∉Q,G.Adj x y↔H.Adj x y) :
  A G=A H∧M G (a G)=M H (a H):=by
  obtain ⟨ea,ef,em⟩:=seenQ G H ag
  have e v (hv:v∈P):N G v=N H v:=by
   dsimp only [N]
   rw [← ea]
   apply k129
   intro w hw
   exact ag v (fun h=>k25.mp sep hv h) w (fun h=>k25.mp (out G) h hw)
  have c:b G=b H:=by
   apply k129
   intro v hv
   rw [e v hv,ef]
  refine ⟨ea,?_⟩
  rw [em]
  congr 1
  dsimp only [a]
  by_cases pos:(b G).Nonempty
  · have hn:=c ▸ pos
    rw [dif_pos pos,dif_pos hn]
    have eq:(b G).min' pos=(b H).min' hn:=by simp [c]
    rw [← eq]
    exact e _ (k0.mp (min'_mem _ pos)).1
  · rw [dif_neg pos,dif_neg (c ▸ pos)]
 have p:=u297 (k:=k) t P A F ε he seenP
 have q:=u297 (k:=l) t Q A (fun G=>M G (a G)) δ hd f
 refine (probMono (μ:=μ) (s₂:=_∪_) ?_ (measFinite _ _)).trans
  ((probUnion _ _).trans (k62 p q))
 rintro G ⟨pa,ff,fp,fm,miss⟩
 by_cases pos:(b G).Nonempty
 · right
   let v:=(b G).min' pos
   obtain ⟨inside,ok⟩:=k0.mp (min'_mem _ pos)
   have d:a G=N G v:=dif_pos pos
   change k57 Q (A G)∧M G (a G)⊆_∧_≤δ∧∀ w:Q,N G w∉M G (a G)
   rw [d]
   exact ⟨out G,(fm _ ok).1,(fm _ ok).2,fun w h=> miss ⟨v,inside,ok,w,w.property,h⟩⟩
 · left
   exact ⟨pa,ff,fp,fun v h=>pos ⟨v.val,k0.mpr ⟨v.property,h⟩⟩⟩
end
section
namespace Tower
open Finset
theorem final_sampling_cutoff {V:Type*} [k58 V] {p D k:ℕ}
 (hp:0<p) (hD:16≤D) (hk:k≤D) (t:UnitI)
 (A:FSet V) (F:FSet (FSet V)) (sub:F⊆A.powersetCard k) :
 let R:ℕ:=2^(8*D^10)
 let K:ℕ:=2^(D^6)
 let N:=2^(3*p*D^7)
 (t:ℝ)=((R:ℝ)^p)⁻¹→A.card≤4*R^p →
 (2:ℝ)⁻¹^(4*D^5+1)*((R:ℝ)^p/(K:ℝ)^p)^k≤F.card →
 (1-F.card*(t:ℝ)^k*(1-(t:ℝ))^(A.card-k))^N≤1/1000:=by
 intro R K N ht cap low
 let T:=2^(8*D^10*p-1)
 have eq:2*T=R^p:=by
  have e:0<8*D^10*p:=k37 (k37 (by decide) (k66 (by omega) _)) hp
  dsimp [R,T]; rw [← k59,← pow_succ',subAdd e]
 have tp:(T:ℝ)*(t:ℝ)=1/2:=by
  rw [ht,← k27,← eq,k36,k33]
  have:(T:ℝ)≠0:=by dsimp [T]; positivity
  field_simp
 have g:(1/2:ℝ)≤(1-(t:ℝ))^T:=by
  have h:=one_add_mul_le_pow (show -2≤ -(t:ℝ) by linarith [t.property.2]) T
  rw [← sub_eq_add_neg,mul_neg,tp] at h
  linarith
 have d:=k134.mpr t.property.2
 have i:(2:ℝ)⁻¹^8≤(1-(t:ℝ))^(A.card-k):=calc
  _≤((1-(t:ℝ))^T)^8:=powLeft (by norm_num) (by simpa only [k138] using g) _
  _≤_:=by
   rw [← k59]
   apply powAnti d (by linarith [t.property.1])
   rw [← eq] at cap; omega
 let e:=4*D^5+1+D^6*p*k+8
 have o:(R:ℝ)≠0:=by dsimp [R]; positivity
 have q:(K:ℝ)≠0:=by dsimp [K]; positivity
 have c:((R:ℝ)^p/(K:ℝ)^p)^k*(t:ℝ)^k=(2:ℝ)⁻¹^(D^6*p*k):=by
  rw [← k137,ht]
  have b:(R:ℝ)^p/(K:ℝ)^p*((R:ℝ)^p)⁻¹=((K:ℝ)^p)⁻¹:=by field_simp
  rw [b]
  simp [K,k59,k145]
 have n:((2^e:ℕ):ℝ)⁻¹≤F.card*(t:ℝ)^k*(1-(t:ℝ))^(A.card-k):=calc
  _=((2:ℝ)⁻¹^(4*D^5+1)*((R:ℝ)^p/(K:ℝ)^p)^k*(t:ℝ)^k)*(2:ℝ)⁻¹^8:=by
   rw [k77 _ _ ((t:ℝ)^k),c]; simp [e,k60,k145]; ring
  _≤_:=mul_le_mul (mulRight low (k64 t.property.1 _)) i
   (by positivity) (k67 (castPos _) (k64 t.property.1 _))
 have d5:1≤D^5:=onePow _ _ (by omega)
 have a:4*D^5+13≤D^7:=calc
  _≤(D+1)*D^5:=by nlinarith only [natMulR (D^5) hD,d5]
  _≤D^2*D^5:=natMulR _ (by nlinarith)
  _=_:=by ring
 have j:D^6*p*k≤p*D^7:=calc
  _≤D^6*p*D:=natMulL _ hk
  _=_:=by ring
 have f:2^e*10≤N:=calc
  _≤2^e*2^4:=natMulL _ (by decide)
  _=2^(e+4):=(k60 _ _ _).symm
  _≤_:=by
   apply natPowR (by decide)
   dsimp [e]
   calc
    _=(4*D^5+13)+(D^6*p*k):=by ring
    _≤D^7+p*D^7:=k94 a j
    _≤p*D^7+p*D^7:=Nat.add_le_add_right (leMulL _ hp) _
    _≤3*p*D^7:=by rw [k29]; omega
 exact (powLeft (k134.mpr (s89 sub t)) (sub_le_sub_left n _) N).trans
  ((s121 (by positivity:0<2^e) f).trans (by norm_num))
end Tower
end
section
namespace Tower
open Finset
noncomputable def bulkLevel {p q n:ℕ} (G:SGraph (Fin n)) (U:Set (Fin n))
 (t:Root p q) (base:s4 t→Fin n) (x:Fin n):=
 (endpointSet G U t base).toFinset.filter (G.Adj x)
def priorLevel {V:Type*} (A:V→FSet V):{r:ℕ}→(Fin r→V)→FSet V
 | 0,_=>∅
 | r+1,x=>A (x (k82 r))
inductive RawPrefix {p q n:ℕ} (G:SGraph (Fin n)) (U:Set (Fin n))
 (t:Root p q) (base primed:s4 t→Fin n) (blocks:ℕ→Set (Fin n))
 (rel:Fin n→Fin n→Prop):{r:ℕ}→(Fin r→Fin n)→FSet (Fin n)→Prop where
 | nil:RawPrefix G U t base primed blocks rel (r:=0) k85 ∅
 | snoc {r:ℕ} {x:Fin r→Fin n} {F:FSet (Fin n)} {y:Fin n}
   (old:RawPrefix G U t base primed blocks rel x F)
   (center:y∈endpointSet G (blocks r) t primed)
   (hits:bulkLevel G U t base y∈separatedChoices G U t base F
    (priorLevel (bulkLevel G U t base) x) rel)
   (w:Fin n→FSet (Fin n))
   (cert:∀ v∈bulkLevel G U t base y,(w v).card≤p∧k57 (w v) F ∧
    v∈endpointSet G (U∩(w v:Set _)) t base)
   (sep:k87 (bulkLevel G U t base y:Set _) w) :
   RawPrefix G U t base primed blocks rel (k83 x y) (F∪(bulkLevel G U t base y).biUnion w)
theorem RawPrefix.sizes {p q n r:ℕ} {G:SGraph (Fin n)} {U:Set (Fin n)}
 {t:Root p q} {base primed:s4 t→Fin n} {blocks:ℕ→Set (Fin n)}
 {rel:Fin n→Fin n→Prop} {x:Fin r→Fin n} {F:FSet (Fin n)}
 (hx:RawPrefix G U t base primed blocks rel x F) :
 (∀ i,(bulkLevel G U t base (x i)).card=zd i.val)∧F.card≤p*∑ i∈range r,zd i:=by
 induction hx with
 | nil=> simp
 | @snoc r x F y old _ hits w cert _ ih =>
   let A:=bulkLevel G U t base
   have size:(A y).card=zd r:=by
    have size:=(k19.mp (k0.mp hits).1).2
    change (A y).card=(priorLevel A x).powerset.card at size
    rw [k127] at size
    cases r with
    | zero=> simpa [priorLevel,zd] using size
    | succ r =>
      change (A y).card=2^(A (x (k82 r))).card at size
      rw [show (A (x (k82 r))).card=zd r from ih.1 _] at size
      exact size
   refine ⟨Fin.lastCases (by simpa [A] using size) (fun i=>by simpa using ih.1 i),?_⟩
   rw [sum_range_succ,Nat.mul_add]
   refine (k22 _ _).trans (k94 ih.2 ?_)
   calc
    _≤ ∑ v∈A y,(w v).card:=k7
    _≤ ∑ _v∈A y,p:=k4 fun v hv=>(cert v hv).1
    _=_:=by simp [size,k28]
theorem u386 {p q n:ℕ} (G:SGraph (Fin n)) (U:Set (Fin n))
 (t:Root p q) (base primed:s4 t→Fin n) (blocks:ℕ→Set (Fin n))
 (rel:Fin n→Fin n→Prop) (m:ℕ) (count:ℕ→ℕ) :
 let A:=bulkLevel G U t base
 let C r:=(endpointSet G (blocks r) t primed).toFinset
 let raw {r:ℕ} (x:Fin r→Fin n) (S:FSet (Fin n)):=RawPrefix G U t base primed blocks rel x S
 (∀ r< m,∀ (x:Fin r→Fin n) F,raw x F →
  count r≤((C r).filter (fun y=>A y∈separatedChoices G U t base F
   (priorLevel A x) rel)).card) →
 ∏ i∈range m,count i≤(univ.filter (fun x:Fin m→Fin n=>∃ F,raw x F)).card:=by
 classical
 intro A C raw enough
 let b (r:ℕ) (x:Fin r→Fin n):=(C r).filter (fun y =>
  ∃ F,raw x F∧A y∈separatedChoices G U t base F (priorLevel A x) rel)
 have a (r:ℕ) (x:Fin r→Fin n) (hx:x∈u375 b r):∃ F,raw x F:=by
  induction r with
  | zero =>
    have eq:x=k85:=Subsingleton.elim _ _
    exact eq ▸ ⟨_,RawPrefix.nil⟩
  | succ r _ =>
    obtain ⟨z,_,h⟩:=k8.mp hx
    obtain ⟨y,hy,rfl⟩:=k1.mp h
    obtain ⟨cy,F,hF,hits⟩:=k0.mp hy
    obtain ⟨_,_,_,w,hw,hs⟩:=k0.mp hits
    exact ⟨_,RawPrefix.snoc hF (k47.mp cy) hits w hw hs⟩
 refine (u376 b m count ?_).trans (k3
  (fun x hx=>k0.mpr ⟨k2 _,a m x hx⟩))
 intro r hr x hx
 obtain ⟨F,hF⟩:=a r x hx
 refine (enough r hr x F hF).trans (k3 ?_)
 intro y hy
 obtain ⟨cy,hits⟩:=k0.mp hy
 exact k0.mpr ⟨cy,F,hF,hits⟩
end Tower
end
section
namespace Tower
open Finset
noncomputable def primedRoots {p q n:ℕ} (s t:Root p q)
 (a:Fin (fcard (Parameters s t))→Fin n) (j:s4 t):=
 a (k55 (Parameters s t) (.inr (.inl j)))
noncomputable def poolName {p q n:ℕ} (s t:Root p q)
 (a:Fin (fcard (Parameters s t))→Fin n) (flag:Bool):=
 a (k55 (Parameters s t) (.inr (.inr (.inr flag))))
theorem pool_name_stars {p q n:ℕ} (s t:Root p q)
 (a:Fin (fcard (Parameters s t))→Fin n) (G:SGraph (Fin n))
 (flag:Bool) (z:Fin n) :
 (if flag then inE (pathGadgets s t) G a z else inDom (pathGadgets s t) G a z) ↔
  z∈endpointSet G (k46 a)ᶜ t (primedRoots s t a)∧G.Adj (poolName s t a flag) z:=by
 let v:=poolName s t a flag
 have d:v∈k46 a:=⟨_,rfl⟩
 have c:k46 (k50 (fun _:Unit=>v) a)=k46 a:=by
  apply Set.Subset.antisymm
  · rintro _ ⟨j,rfl⟩
    cases j with
    | inl=>exact d
    | inr j=>exact ⟨j,rfl⟩
  · rintro _ ⟨j,rfl⟩; exact ⟨.inr j,rfl⟩
 have b:(z∈endpointSet G (k46 (k50 (fun _:Unit=>v) a))ᶜ t (primedRoots s t a) ∧
  G.Adj z v∧∀ j,z≠a j)↔z∈endpointSet G (k46 a)ᶜ t (primedRoots s t a)∧G.Adj v z:=by
  rw [c]
  constructor
  · rintro ⟨hz,adj,_⟩; exact ⟨hz,adj.symm⟩
  · rintro ⟨hz,adj⟩
    refine ⟨hz,adj.symm,?_⟩
    obtain ⟨w,eq,inside,_⟩:=hz
    exact fun j h=>inside t.1 ⟨j,(eq.trans h).symm⟩
 cases flag <;> exact (s172 G _ _ _ _ _ _).trans b
theorem indexed_chain_of_pool_rows {p q n m:ℕ} (hm:0< m) (s t:Root p q)
 (a:Fin (fcard (Parameters s t))→Fin n) (ha:k53 a)
 (G:SGraph (Fin n)) (T:FSet (Fin n))
 (x:Fin m→Fin n) (w:{j:Fin m // 0< j.val}→Fin n) (L:Fin m→FSet (Fin n))
 (rel:Fin n→Fin n→Prop) :
 let U:=(k46 a)ᶜ
 let P:=endpointSet G (U \ (T:Set _)) t (primedRoots s t a)
 (endpointSet G U t (primedRoots s t a)=P) →
 P.toFinset.filter (G.Adj (poolName s t a false))=univ.image x →
 P.toFinset.filter (G.Adj (poolName s t a true))=univ.image w →
 (∀ i,levelSet (pathGadgets s t) G a (x i)=L i) →
 (L ⟨0,hm⟩).card=1 →
 (∀ i j,rel (x i) (w j)↔j.val≤ i) →
 (∀ i j:Fin m,j.val=i.val+1→∀ S⊆L i,
  ∃! v,v∈L j∧∀ z∈L i,rel v z↔z∈S) →
 (∀ e∈(univ.biUnion (fun i:Fin m=>univ.biUnion (fun j:Fin m =>
  if j.val=i.val+1 then L j ×ˢ L i else ∅)))∪((univ.image x) ×ˢ (univ.image w)),
  pathInside G U (s193 s t a e.1 e.2)↔rel e.1 e.2) →
 HasIndexedChain hm (pathGadgets s t) G:=by
 classical
 intro U P keep dom markers levels one order traces table
 have c (flag:Bool) z:(if flag then inE (pathGadgets s t) G a z else inDom (pathGadgets s t) G a z) ↔
  z∈P.toFinset.filter (G.Adj (poolName s t a flag)):=by
  rw [pool_name_stars,k0,k47]
  change (_∈endpointSet G U t _∧_)↔_
  rw [keep]
 have d u z:=(s138 G (s193 s t a u z) a).trans (s144 s t G a u z).symm
 refine ⟨a,x,w,ha,fun z=>?_,fun z=>?_,fun i j=>?_,(k56 Finset.card (levels _)).trans one,?_⟩
 · simpa only [Bool.false_eq_true,if_false,dom,k1,k2,true_and,eq_comm] using c false z
 · simpa only [if_true,markers,k1,k2,true_and] using c true z
 · exact (d _ _).symm.trans ((table (x i,w j) (k15 _ (k13.mpr
     ⟨k6 _ (k2 _),k6 _ (k2 _)⟩))).trans (order i j))
 · intro i j next S sub
   rw [levels i] at sub
   rw [levels j,levels i]
   obtain ⟨v,⟨mem,h⟩,uniq⟩:=traces i j next S sub
   have b u (hu:u∈L j) z (hz:z∈L i):=(d u z).symm.trans
    (table (u,z) (k14 _ (k8.mpr ⟨i,k2 _,k8.mpr
     ⟨j,k2 _,by simpa only [if_pos next] using k13.mpr ⟨hu,hz⟩⟩⟩)))
   refine ⟨v,⟨mem,fun z hz=>(b v mem z hz).trans (h z hz)⟩,?_⟩
   rintro y ⟨hy,h⟩
   exact uniq y ⟨hy,fun z hz=>(b y hy z hz).symm.trans (h z hz)⟩
end Tower
end
section
namespace Tower
open Finset
theorem RawPrefix.supports {p q n r:ℕ} {G:SGraph (Fin n)} {U:Set (Fin n)}
 {t:Root p q} {base primed:s4 t→Fin n} {blocks:ℕ→Set (Fin n)}
 {rel:Fin n→Fin n→Prop} {x:Fin r→Fin n} {F:FSet (Fin n)}
 (hx:RawPrefix G U t base primed blocks rel x F) :
 let A:=bulkLevel G U t base
 ∃ w:Fin r→Fin n→FSet (Fin n),
  (∀ i v,v∈A (x i)→w i v⊆F∧v∈endpointSet G (U∩(w i v:Set _)) t base) ∧
  ∀ i j v z,v∈A (x i)→z∈A (x j)→(i≠j∨v≠z)→k57 (w i v) (w j z):=by
 intro A
 induction hx with
 | nil=>exact ⟨k85,fun i=>i.elim0,fun i=>i.elim0⟩
 | @snoc r x F y old _ _ nw cert sep ih =>
   obtain ⟨ow,hb,dis⟩:=ih
   refine ⟨k83 ow nw,?_,?_⟩
   · apply Fin.lastCases
     · simp only [Fin.snoc_last]
       intro v hv
       exact ⟨fun u hu=>k15 _ (k8.mpr ⟨v,hv,hu⟩),(cert v hv).2.2⟩
     · intro i
       simp only [Fin.snoc_castSucc]
       intro v hv
       exact ⟨(hb i v hv).1.trans subset_union_left,(hb i v hv).2⟩
   · apply Fin.lastCases
     · apply Fin.lastCases
       · simp only [Fin.snoc_last,ne_self_iff_false,false_or]
         exact fun v z hv hz ne=> sep hv hz ne
       · intro j
         simp only [Fin.snoc_castSucc,Fin.snoc_last]
         exact fun v z hv hz _=>(cert _ hv).2.1.mono_right (hb j z hz).1
     · intro i
       apply Fin.lastCases
       · simp only [Fin.snoc_castSucc,Fin.snoc_last]
         exact fun v z hv hz _=>((cert _ hz).2.1.mono_right (hb i v hv).1).symm
       · intro j
         simp only [Fin.snoc_castSucc,ne_eq,Fin.castSucc_inj]
         exact dis i j
noncomputable def rawMarkers {p q n m:ℕ} (G:SGraph (Fin n)) (U:Set (Fin n))
 (s t:Root p q) (a:Fin (fcard (Parameters s t))→Fin n)
 (blocks:{j:Fin m // 0< j.val}→Set (Fin n)) (x:Fin m→Fin n):=
 Fintype.piFinset (fun j=>(endpointSet G (blocks j) t (primedRoots s t a)).toFinset.filter
  (fun w=>∀ i,pathInside G U (s193 s t a (x i) w)↔j.val≤ i))
theorem u392 {p q n m:ℕ} (G:SGraph (Fin n)) (U:Set (Fin n))
 (s t:Root p q) (a:Fin (fcard (Parameters s t))→Fin n)
 (blocks:{j:Fin m // 0< j.val}→Set (Fin n)) (x:Fin m→Fin n) (b:ℕ)
 (enough:∀ j,b≤((endpointSet G (blocks j) t (primedRoots s t a)).toFinset.filter
  (fun w=>∀ i,pathInside G U (s193 s t a (x i) w)↔j.val≤ i)).card) :
 b^(fcard {j:Fin m // 0< j.val})≤(rawMarkers G U s t a blocks x).card:=by
 classical
 rw [rawMarkers,Fintype.card_piFinset]
 simpa only [prod_const,k10] using
  (Finset.prod_le_prod' (s:=univ) fun i _=>enough i)
end Tower
end
section
open Finset
theorem u393 {p q:ℕ} (hp:0<p) :
 ∃ m₀,∀ m≥ m₀,
 let D:=zd (m-1)
 let R:ℕ:=2^(8*D^10)
 let n:=R^q
 let K:ℕ:=2^(D^6)
 ∀ b e u:ℕ,b≤3*D^2→e≤4*q*D→u*K≤2*m*n →
  (b:ℝ)*((p:ℝ)*u/n+(2*(e:ℝ)+1)^p/R)≤(1/8000)*(2:ℝ)⁻¹^(8*D^5):=by
 obtain ⟨a,poly⟩:=s76 ((8*q+1)^p) p
 obtain ⟨c,d⟩:=s76 (2*p+3) 2
 refine ⟨a+c+20,fun m hm=>?_⟩
 intro D R n K b e u hb he hu
 have md:m≤D:=u78 _ (by omega)
 have k:16≤D:=by omega
 have d1:1≤D:=by omega
 let S:ℕ:=2^D
 have o:(2*e+1)^p≤S:=calc
  _≤((8*q+1)*D)^p:=Nat.pow_le_pow_left (by nlinarith only [he,d1]) _
  _=(8*q+1)^p*D^p:=by rw [k137]
  _≤S:=poly _ (by omega)
 have d':(2*p+3)*D^2≤S:=d _ (by omega)
 have ds:D≤D^2:=lePow (by decide) _
 have bS:b≤S:=hb.trans ((natMulR (D^2) (by omega:3≤2*p+3)).trans d')
 have pm:2*p*m≤S:=(natMul (by omega:2*p≤2*p+3) (md.trans ds)).trans d'
 have d5:1≤D^5:=onePow _ _ d1
 have r:D≤D^5:=lePow (by decide) _
 have j:14+2*D+8*D^5≤D^6:=calc
  _≤16*D^5:=by omega
  _≤D*D^5:=natMulR _ k
  _=_:=by ring
 have f:16000*S^2*2^(8*D^5)≤K:=calc
  _≤2^14*S^2*2^(8*D^5):=natMulR _ (natMulR _ (by decide))
  _=2^(14+2*D+8*D^5):=by
   change 2^14*(2^D)^2*2^(8*D^5)=_
   rw [← k59,← k60,← k60,k28 D 2]
  _≤K:=natPowR (by decide) j
 have kr:K≤R:=natPowR (by decide)
  ((natPowR d1 (by decide:6≤10)).trans (leMulL _ (by decide)))
 have nr:(0:ℝ)<n:=by dsimp [n,R]; positivity
 have kp:(0:ℝ)<K:=by dsimp [K]; positivity
 have sp:(0:ℝ)≤S:=castPos _
 have g:(p:ℝ)*u/n≤S/K:=by
  rw [div_le_div_iff₀ nr kp]
  exact_mod_cast (show p*u*K≤S*n from calc
   _=p*(u*K):=by ring
   _≤p*(2*m*n):=natMulL _ hu
   _=(2*p*m)*n:=by ring
   _≤_:=natMulR _ pm)
 have i:(2*(e:ℝ)+1)^p/R≤S/K:=div_le_div₀ (by positivity) (by exact_mod_cast o)
  kp (by exact_mod_cast kr)
 calc
  _≤(S:ℝ)*(S/K+S/K):=mul_le_mul (by exact_mod_cast bS) (k62 g i)
   (by positivity) sp
  _=2*(S:ℝ)^2/K:=by ring
  _≤_:=by
   rw [k145,k146 kp]
   have h:16000*(S:ℝ)^2*(2:ℝ)^(8*D^5)≤K:=by exact_mod_cast f
   field_simp
   linarith
end
section
open Finset MeasureTheory
theorem u394 {p q R:ℕ} {ι κ:Type*} [k58 κ]
 (hp:0<p) (hpq:p≤q) (cop:p.Coprime q) (hR:0<R) (hα:0<(p:ℝ)/q)
 (I:FSet ι) (old:ι→FSet (Sym2 (Fin (R^q))))
 (loop:∀ i∈I,∀ e∈old i,¬ e.IsDiag) (queries:ι→FSet κ)
 (a:ι→κ→Root p q→Fin (R^q)) (T:FSet (Fin (R^q)))
 (allow:ι→κ→(Fin p→Fin (R^q))→Prop) (b e threshold:ℕ)
 (qs:∀ i∈I,(queries i).card≤b) (edges:∀ i∈I,(old i).card≤e) :
 let path (G:SGraph (Fin (R^q))) i j (f:Fin p→Fin (R^q)):=
  (∀ s,G.Adj (f s.1) (a i j s))∧∀ u v:Fin p,v.val=u.val+1→G.Adj (f u) (f v)
 (∀ i∈I,∀ j∈queries i,∀ f,k53 (k50 (a i j) f) →
  allow i j f→(∃ z,f z∈T)→¬ path (SimpleGraph.fromEdgeSet (old i:Set _)) i j f) →
 let spoiled (G:SGraph (Fin (R^q))) i:=(old i:Set _)⊆G.edgeSet ∧
  ∃ j∈queries i,∃ f,k53 (k50 (a i j) f) ∧
   allow i j f∧(∃ z,f z∈T)∧path G i j f
 (threshold:ℝ)*(sparseRG (R^q) ((p:ℝ)/q) hα).real
  {G | threshold≤(I.filter (spoiled G)).card} ≤
  (∑ i∈I,((R:ℝ)^p)⁻¹^(old i).card)*
   (b*((p:ℝ)*T.card/(R:ℝ)^q+(2*(e:ℝ)+1)^p/R)):=by
 classical
 intro path unpaid spoiled
 let u:=sparseP (R^q) ((p:ℝ)/q) hα
 have t:(u:ℝ)=((R:ℝ)^p)⁻¹:=s212 R p q (hp.trans_le hpq) hα
 let d:Fin (R^q):=⟨0,k66 hR _⟩
 let A i j:=univ.filter (fun f:Fin p→Fin (R^q)=>k53 (k50 (a i j) f) ∧
  allow i j f∧∃ z,f z∈T)
 let E i j (f:Fin p→Fin (R^q)):=(u25 p q (range p)).image (Sym2.map (u161 d (a i j) f))
 have c i j f (hf:f∈A i j):=(k0.mp hf).2
 have w i j f (hf:f∈A i j):E i j f=u52 (s208 (a i j) f (c i j f hf).1) (fun _=>0):=
  (s209 hp hpq d _ f _).symm
 have o i j f (hf:f∈A i j) x (hx:x∈E i j f):¬ x.IsDiag:=by
  rw [w i j f hf] at hx; exact s145 _ _ hx
 have r G i j f (hf:f∈A i j):(E i j f:Set _)⊆(G:SGraph _).edgeSet↔path G i j f:=by
  rw [w i j f hf]; exact s146 _ _ _
 let g:=(p:ℝ)*T.card/(R:ℝ)^q+(2*(e:ℝ)+1)^p/R
 have cp:0≤g:=by dsimp [g]; positivity
 have y i (hi:i∈I) j (hj:j∈queries i) :
  ∑ f∈A i j,(u:ℝ)^(E i j f \ old i).card≤g:=by
  rw [t]
  refine (u301 hp hpq cop hR (A i j) (u161 d (a i j))
   (fun _ _ k=>dif_pos k.isLt) (E i j) (fun _ _=>Subset.rfl)
   (fun f hf=>(k56 Finset.card (w i j f hf)).trans (u53 hp hpq _ _))
   (old i) ?_ T (fun f hf=>(c i j f hf).2.2)).trans ?_
  · intro f hf all
    apply unpaid i hi j hj f (c i j f hf).1 (c i j f hf).2.1 (c i j f hf).2.2
    apply (r _ i j f hf).mp
    rw [SimpleGraph.edgeSet_fromEdgeSet]
    exact fun x hx=>⟨all hx,o i j f hf x hx⟩
  · dsimp [g]; gcongr; exact_mod_cast edges i hi
 let h i:=(queries i).sigma (A i)
 have n:=u365 u I h old (fun i x=>E i x.1 x.2)
  (fun i hi x hx d hd=>(k16.mp hd).elim (loop i hi d)
   (o i x.1 x.2 (mem_sigma.mp hx).2 d)) (b*g) (by
   intro i hi
   rw [show h i=(queries i).sigma (A i) from rfl,sum_sigma]
   calc
    _≤ ∑ _j∈queries i,g:=k4 (y i hi)
    _≤_:=by
     rw [sum_const,nsmul_eq_mul]
     exact mulRight (by exact_mod_cast qs i hi) cp) threshold
 dsimp only at n
 rw [t] at n
 refine (mulLeft (probMono (μ:=k78 (Fin (R^q)) u)
  ?_ (measFinite _ _)) (castPos threshold)).trans n
 intro G low
 refine low.trans (k3 ?_)
 intro i hi
 obtain ⟨mem,present,j,hj,f,inj,allowed,hit,pth⟩:=k0.mp hi
 have hf:f∈A i j:=k0.mpr ⟨k2 _,inj,allowed,hit⟩
 exact k0.mpr ⟨mem,present,⟨j,f⟩,mem_sigma.mpr ⟨hj,hf⟩,(r G i j f hf).mpr pth⟩
end
section
namespace Tower
open Finset
theorem RawPrefix.basePlacements {p q R r:ℕ} (hp:0<p) (hpq:p≤q)
 {G:SGraph (Fin (R^q))} {U:Set (Fin (R^q))} {t:Root p q}
 (a:Root p q→Fin (R^q)) (ha:k53 a) (outside:a t∉U)
 {primed:s4 t→Fin (R^q)} {blocks:ℕ→Set (Fin (R^q))}
 {rel:Fin (R^q)→Fin (R^q)→Prop} {x:Fin r→Fin (R^q)} {F:FSet (Fin (R^q))}
 (hx:RawPrefix G U t (fun j=>a j.val) primed blocks rel x F) :
 let I:=(i:Fin r) × Fin (zd i.val)
 let A i:=bulkLevel G U t (fun j=>a j.val) (x i)
 ∃ w:I→Fin p→Fin (R^q),k53 (k54 w) ∧
  (∀ h u,w h u∈U∧w h u∈F) ∧
  (∀ i,univ.image (fun j=>w ⟨i,j⟩ t.1)=A i) ∧
  ∀ h,w h∈(s102 hp hpq t a).paths∧((s102 hp hpq t a).E (w h):Set _)⊆G.edgeSet:=by
 classical
 intro I A
 let d i:=(A i).orderIsoOfFin (hx.sizes.1 i)
 let v (h:I):Fin (R^q):=d h.1 h.2
 have g h:v h∈A h.1:=(d h.1 h.2).property
 obtain ⟨W,inside,apart⟩:=hx.supports
 have b (h:I):=(inside h.1 (v h) (g h)).2
 let w (h:I):=(b h).choose
 have out h:w h t.1=v h:=(b h).choose_spec.1
 have c h j:w h j∈U∧w h j∈W h.1 (v h):=(b h).choose_spec.2.1 j
 have n h:k53 (w h):=(b h).choose_spec.2.2.1
 have f (h k:I) (ne:h≠k):h.1≠k.1∨v h≠v k:=by
  rcases h with ⟨i,j⟩
  rcases k with ⟨u,z⟩
  by_cases eq:i=u
  · subst u
    right
    intro vv
    exact ne (k56 (fun z=>(⟨i,z⟩:I)) ((d i).injective (k116 vv)))
  · exact k80 eq
 refine ⟨w,?_,fun h j=>⟨(c h j).1,(inside _ _ (g h)).1 (c h j).2⟩,?_,?_⟩
 · rintro ⟨i,j⟩ ⟨k,z⟩ eq
   change w i j=w k z at eq
   by_cases same:i=k
   · subst k
     exact Prod.ext rfl (n i eq)
   · exact k115 (Finset.disjoint_left.mp (apart i.1 k.1 _ _ (g i) (g k) (f i k same))
       (c i j).2 (eq.symm ▸ (c k z).2))
 · intro i
   ext z
   constructor
   · rintro hz; obtain ⟨j,_,rfl⟩:=k1.mp hz
     rw [out]; exact g _
   · intro hz
     obtain ⟨j,eq⟩:=(d i).surjective ⟨z,hz⟩
     exact k1.mpr ⟨j,k2 _,(out ⟨i,j⟩).trans (k56 k117 eq)⟩
 · intro h
   obtain ⟨_,_,_,off,attach,path⟩:=(b h).choose_spec
   exact s104 hp hpq t a ha G (w h) (fun j e=>outside (e ▸ (c h j).1))
    (n h) off attach path
end Tower
end
section
open Finset
theorem u395 {m d:ℕ} (hm:d+16≤ m) (X:ℝ) (hX:0≤X) (count:ℕ→ℕ)
 (lower:∀ i< m,(2:ℝ)⁻¹^((zd (m-1)^4+1)*zd i+d)*X≤ count i) :
 (2:ℝ)⁻¹^(4*zd (m-1)^5)*X^m≤ ∏ i∈range m,(count i:ℝ):=by
 let D:=zd (m-1)
 have md:m≤D:=u78 _ (by omega)
 have hd:1≤D:=by omega
 have d5:D≤D^5:=lePow (by decide) _
 have e:D^2≤D^5:=natPowR hd (by decide)
 have c:∑ i∈range m,zd i≤2*D:=by
  rw [show m=m-1+1 by omega,sum_range_succ]
  exact (Nat.add_le_add_right (u305 _) _).trans_eq (two_mul _).symm
 let a i:=(D^4+1)*zd i+d
 have b:∑ i∈range m,a i≤4*D^5:=by
  simp only [a,sum_add_distrib,← mul_sum,sum_const,card_range,nsmul_eq_mul]
  have dc:m*d≤D*D:=natMul md (by omega)
  have dl:2*D≤D^2:=by
   rw [k73]; exact natMulR D (by omega)
  calc
   _≤(D^4+1)*(2*D)+D*D:=k94 (natMulL _ c) dc
   _=2*D^5+2*D+D^2:=by ring
   _≤_:=by omega
 calc
  _≤(2:ℝ)⁻¹^(∑ i∈range m,a i)*X^m:=mulRight
   (powAnti (by norm_num) (by norm_num) b) (k64 hX _)
  _ = ∏ i∈range m,((2:ℝ)⁻¹^(a i)*X):=by rw [prod_mul_distrib,prod_pow_eq_pow_sum]; simp
  _≤_:=prod_le_prod (fun _ _=>k67 (by positivity) hX)
   (fun i hi=>lower i (k9.mp hi))
end
section
namespace Tower
open Finset
theorem u396 {p q n m d:ℕ} (hm:d+16≤ m)
 (G:SGraph (Fin n)) (U:Set (Fin n)) (t:Root p q) (base primed:s4 t→Fin n)
 (blocks:ℕ→Set (Fin n)) (rel:Fin n→Fin n→Prop) (X:ℝ) (hX:0≤X) :
 let A:=bulkLevel G U t base
 let C r:=(endpointSet G (blocks r) t primed).toFinset
 let raw {r:ℕ} (x:Fin r→Fin n) (F:FSet (Fin n)):=RawPrefix G U t base primed blocks rel x F
 let w i:=(2:ℝ)⁻¹^((zd (m-1)^4+1)*zd i+d)*X
 (∀ r< m,∀ (x:Fin r→Fin n) F,raw x F→w r≤((C r).filter
  (fun y=>A y∈separatedChoices G U t base F (priorLevel A x) rel)).card) →
 (2:ℝ)⁻¹^(4*zd (m-1)^5)*X^m≤(univ.filter (fun x:Fin m→Fin n=>∃ F,raw x F)).card:=by
 intro A C raw w enough
 let b i:=⌈w i⌉₊
 have a:=u386 G U t base primed blocks rel m b
  (fun r hr x F cert=>Nat.ceil_le.mpr (enough r hr x F cert))
 have c:=u395 hm X hX b (fun i _=>Nat.le_ceil _)
 exact c.trans (by exact_mod_cast a)
end Tower
end
end ShelahSpencerH2
namespace ShelahSpencerH2
open Finset
theorem u397 {p q:ℕ} (hp:0<p) (c b:ℕ) :
 ∃ m₀, ∀ m≥ m₀,
 let D:=zd (m-1)
 let R:ℕ:=2^(8*D^10)
 let K:ℕ:=2^(D^6)
 ∀ loss:ℕ, loss≤(D^4+1)*D+c →
 ∀ mass:ℝ, (2:ℝ)⁻¹^loss*((R:ℝ)^p/(K:ℝ)^p)≤ mass →
 k113 (-mass/8)≤(((R^q:ℕ):ℝ)^(b*D))⁻¹:=by
 obtain ⟨m₁,poly⟩:=s76 (8*q*b) 11
 refine ⟨m₁+c+16,fun m hm=>?_⟩
 intro D R K loss hLoss mass low
 have md:m≤D:=u78 _ (by omega)
 have f:1≤D:=by omega
 have j:D≤D^10:=lePow (by decide) _
 have d5:D^5≤D^10:=natPowR f (by decide)
 have d6:D^6≤D^10:=natPowR f (by decide)
 have i:D^10≤D^10*p:=leMulR _ hp
 have e:loss≤D^5+D+c:=by
  simpa only [k30,k150,← k61] using hLoss
 have h:D+3+loss+D^6*p≤8*D^10*p:=by
  rw [k29]
  have:=natMulR p d6
  omega
 have d:(2:ℝ)^(D+3+loss+D^6*p)≤2^(8*D^10*p) :=
  pow_le_pow_right₀ (by norm_num) h
 have g:(2:ℝ)^D*8≤(2:ℝ)⁻¹^loss*((R:ℝ)^p/(K:ℝ)^p):=by
  simp only [R,K,k27,k33,← k59,k145,← div_eq_inv_mul]
  rw [k147 (by positivity),k147 (by positivity)]
  simpa only [k60,show (2:ℝ)^3=8 by norm_num,k77] using d
 let a:=8*D^10*q*(b*D)
 have en:a≤2^D:=by
  calc
   _=(8*q*b)*D^11:=by dsimp [a]; ring
   _≤_:=poly D (by omega)
 have en':(a:ℝ)≤(2:ℝ)^D:=by exact_mod_cast en
 calc
  _≤k113 (-(a:ℝ)):=Real.exp_le_exp.mpr (by linarith [g.trans low])
  _=(k113 1)⁻¹^a:=by rw [Real.exp_neg,k145,← Real.exp_nat_mul]; simp
  _≤(2:ℝ)⁻¹^a:=powLeft (by positivity)
   (inv_anti₀ (by norm_num) (by linarith [Real.add_one_le_exp (1:ℝ)])) _
  _=_:=by simp only [a,R,k27,k33,k59,k145]
theorem u398 {D p k a h c:ℕ} (split:a=D^4+1+h)
 (R K:ℝ) (rp:0<R) (kp:0<K) (entry:R^p=2^a)
 (F C:ℕ) (family:(2:ℝ)^(h*k)≤F)
 (centers:(2:ℝ)⁻¹^c*(R^p/K^p)≤C)
 (avoid:ℝ) (miss:(2:ℝ)⁻¹^8≤avoid) :
 (2:ℝ)⁻¹^((D^4+1)*k+8+c)*(R^p/K^p)≤F*(R^p)⁻¹^k*avoid*C:=by
 have b:(2:ℝ)^(h*k)*(R^p)⁻¹^k=(2:ℝ)⁻¹^((D^4+1)*k):=by
  rw [entry,split,k60]
  simp only [k59,k137,mul_inv,k145]
  field_simp
 calc
  _=((2:ℝ)^(h*k)*(R^p)⁻¹^k)*(2:ℝ)⁻¹^8*((2:ℝ)⁻¹^c*(R^p/K^p)):=by
   rw [b,k60,k60]; ring
  _≤_:=mul_le_mul (mul_le_mul (mulRight family (by positivity)) miss
   (by positivity) (by positivity)) centers (by positivity)
   (k67 (by positivity) (k68 (by positivity) miss))
end ShelahSpencerH2
namespace ShelahSpencerH2.Tower
open Finset
theorem RawPrefix.priorBounds {p q n r m:ℕ} {G:SGraph (Fin n)} {U:Set (Fin n)}
 {t:Root p q} {base primed:s4 t→Fin n} {blocks:ℕ→Set (Fin n)}
 {rel:Fin n→Fin n→Prop} {x:Fin r→Fin n} {F:FSet (Fin n)}
 (hx:RawPrefix G U t base primed blocks rel x F) (hr:r< m) :
 let B:=priorLevel (bulkLevel G U t base) x
 B.card≤zd (m-2)∧(B:Set _)⊆U ∧
  B.powerset.card=zd r∧F.card+p*B.powerset.card≤2*p*zd (m-1):=by
 intro B
 obtain ⟨sizes,res⟩:=hx.sizes
 have prior:B.card≤zd (m-2)∧(B:Set _)⊆U∧B.powerset.card=zd r:=by
  cases r with
  | zero=> simp [B,priorLevel,zd]
  | succ r =>
    have a:=sizes (k82 r)
    change B.card=zd r at a
    refine ⟨a.le.trans (u77 (by omega)),?_,?_⟩
    · intro z hz
      obtain ⟨w,eq,ins,_⟩:=k47.mp (k0.mp hz).1
      exact eq ▸ ins t.1
    · rw [k127,a]; rfl
 refine ⟨prior.1,prior.2.1,prior.2.2,?_⟩
 rw [prior.2.2]
 have b:=(u305 r).trans (u77 (show r≤ m-1 by omega))
 have c:=natMulL p (u77 (show r≤ m-1 by omega))
 have d:=res.trans (natMulL p b)
 rw [k29]; omega
theorem RawPrefix.center_mem {p q n r:ℕ} {G:SGraph (Fin n)} {U:Set (Fin n)}
 {t:Root p q} {base primed:s4 t→Fin n} {blocks:ℕ→Set (Fin n)}
 {rel:Fin n→Fin n→Prop} {x:Fin r→Fin n} {F:FSet (Fin n)}
 (hx:RawPrefix G U t base primed blocks rel x F) :
 ∀ i, x i∈endpointSet G (blocks i.val) t primed:=by
 induction hx with
 | nil=>exact fun i=>i.elim0
 | snoc _ hit _ _ _ _ ih =>
   exact Fin.lastCases (by simpa using hit) (fun i=>by simpa using ih i)
theorem u399 {p q R m:ℕ} (hp:0<p) (hpq:p≤q)
 (G:SGraph (Fin (R^q))) (U:Set (Fin (R^q))) (s t:Root p q)
 (a:Fin (fcard (Parameters s t))→Fin (R^q))
 (root:Root p q→Fin (R^q)) (hr:k53 root)
 (names:∀ j:s4 t, root j.val=primedRoots s t a j)
 (P:ℕ→Set (Fin (R^q))) (Q:{j:Fin m // 0< j.val}→Set (Fin (R^q)))
 (rel:Fin (R^q)→Fin (R^q)→Prop) (x:Fin m→Fin (R^q)) (F:FSet (Fin (R^q)))
 (hx:RawPrefix G U t (levelRoots s t a) (primedRoots s t a) P rel x F)
 (w:{j:Fin m // 0< j.val}→Fin (R^q)) (hw:w∈rawMarkers G U s t a Q x) :
 let block:=k50 (fun i:Fin m=>P i.val) Q
 let vertex:=k50 x w
 Pairwise (fun i j=>k57 (block i) (block j))→(∀ i, root t ∉ block i) →
 ∃ v:_→Fin p→Fin (R^q), k53 (k54 v) ∧
  (∀ i, v i t.1=vertex i)∧(∀ i u, v i u∈block i) ∧
  ∀ i, v i∈(s102 hp hpq t root).paths∧((s102 hp hpq t root).E (v i):Set _)⊆G.edgeSet:=by
 intro block vertex dis off
 have c (i):vertex i∈endpointSet G (block i) t (fun j=>root j.val):=by
  have eq:=funext names
  rw [eq]
  cases i with
  | inl j=>exact hx.center_mem j
  | inr j=>exact k47.mp (k0.mp (Fintype.mem_piFinset.mp hw j)).1
 let v i:=(c i).choose
 have b i:=(c i).choose_spec
 refine ⟨v,?_,fun i=>(b i).1,fun i=>(b i).2.1,?_⟩
 · rintro ⟨i,u⟩ ⟨j,z⟩ eq
   change v i u=v j z at eq
   by_cases same:i=j
   · subst j
     exact Prod.ext rfl ((b i).2.2.1 eq)
   · have h1:v i u∈block i:=(b i).2.1 u
     have h2:v j z∈block j:=(b j).2.1 z
     rw [eq] at h1
     exact k115 (k49.mp (dis same) h1 h2)
 · intro i
   obtain ⟨_,ins,inj,sep,attach,path⟩:=b i
   exact s104 hp hpq t root hr G (v i) (fun j e=>off i (e ▸ ins j)) inj sep attach path
open Finset MeasureTheory
theorem u400 {p q n m b f:ℕ} (hn:0<n) (h:UnitI)
 (P:Fin m→FSet (Fin n)) (Q:FSet (Fin n)) (t:Root p q)
 (base primed:s4 t→Fin n) (sep:∀ i, k57 (P i) Q)
 (hb:∀ i j, base j ∉ P i) (hp:∀ j, primed j ∉ Q)
 (labels:Fin n→Fin n→Root p q→Fin n)
 (out:∀ i, ∀ v∈Q, ∀ z∈Q, ∀ j, labels v z j ∉ P i)
 (I:Fin m→FSet (Fin n)→ℕ) (ε:ℝ) (hε:0≤ε) :
 let C (i:Fin m) (G:SGraph (Fin n)):=(endpointSet G (P i) t primed).toFinset
 let A (G:SGraph (Fin n)):=(endpointSet G Q t base).toFinset
 let choices G F B:=separatedChoices G Q t base F B (fun v z=>pathInside G Q (labels v z))
 let row G F (B:FSet (Fin n)):=(choices G F B).card*(h:ℝ)^B.powerset.card*
  (1-(h:ℝ))^((A G).card-B.powerset.card)
 (k78 (Fin n) h).real {G | ∃ i B F, B⊆Q∧B.card≤b∧F.card≤f ∧
  (I i B:ℝ)≤ row G F B*(C i G).card/2∧k113 (-row G F B*(C i G).card/8)≤ε ∧
  ((C i G).filter (fun y=>(A G).filter (G.Adj y)∈choices G F B)).card≤I i B} ≤
  (m*((b+1)*n^b)*((f+1)*n^f):ℕ)*ε:=by
 classical
 intro C A choices row
 let Bs:=univ.filter (fun B:FSet (Fin n)=>B.card≤b)
 let Fs:=univ.filter (fun F:FSet (Fin n)=>F.card≤f)
 let a:=(univ:FSet (Fin m)) ×ˢ (Bs ×ˢ Fs)
 let d (j:Fin m × FSet (Fin n) × FSet (Fin n)):={G:SGraph (Fin n) |
  j.2.1⊆Q∧(I j.1 j.2.1:ℝ)≤ row G j.2.2 j.2.1*(C j.1 G).card/2 ∧
  k113 (-row G j.2.2 j.2.1*(C j.1 G).card/8)≤ε ∧
  ((C j.1 G).filter (fun y=>(A G).filter (G.Adj y)∈choices G j.2.2 j.2.1)).card≤I j.1 j.2.1}
 let μ:=k78 (Fin n) h
 have e (j) (_:j∈a):μ.real (d j)≤ε:=by
  by_cases sub:j.2.1⊆Q
  · exact (probMono (μ:=μ) (fun G hg=>hg.2) (measFinite _ _)).trans
      (u380 (I:=I j.1 j.2.1) h (P j.1) Q (sep _) t base primed
       (hb _) hp j.2.2 j.2.1 labels (fun v hv z hz=>out _ v hv z (sub hz)) ε hε)
  · have c:d j = ∅:=Set.eq_empty_iff_forall_notMem.mpr (fun _ hg=> sub hg.1)
    rwa [c,measureReal_empty]
 have card:a.card≤ m*((b+1)*n^b)*((f+1)*n^f):=by
  simp only [a,card_product,k10,k92]
  rw [k29 m]
  exact natMulL _ (natMul (s211 n b hn) (s211 n f hn))
 calc
  _≤μ.real (⋃ j∈a,d j):=by
   apply probMono (μ:=μ) _ (measFinite _ _)
   rintro G ⟨i,B,F,sub,bcard,fcard,large,small,few⟩
   exact k48.mpr ⟨(i,B,F),k13.mpr ⟨k2 _,k13.mpr
    ⟨k0.mpr ⟨k2 _,bcard⟩,k0.mpr ⟨k2 _,fcard⟩⟩⟩,sub,large,small,few⟩
  _≤ ∑ j∈a, μ.real (d j):=probUnionFin _ _
  _≤ ∑ _j∈a, ε:=k4 e
  _=a.card*ε:=by simp
  _≤_:=mulRight (by exact_mod_cast card) hε
end ShelahSpencerH2.Tower
namespace ShelahSpencerH2
open Finset
theorem u401 {a A:ℕ} (ha:0<a) (cap:A≤4*2^a) :
 (2:ℝ)⁻¹^8≤(1-((2:ℝ)^a)⁻¹)^A:=by
 let T:ℕ:=2^(a-1)
 have b:2*T=2^a:=by dsimp [T]; rw [← pow_succ',subAdd (by omega)]
 have eq:(T:ℝ)*((2:ℝ)^a)⁻¹=1/2:=by
  have c:2*(T:ℝ)=2^a:=by exact_mod_cast b
  rw [← c]; have:(T:ℝ)≠0:=by dsimp [T]; positivity
  field_simp
 have e:((2:ℝ)^a)⁻¹≤1:=inv_le_one_of_one_le₀ (one_le_pow₀ (by norm_num))
 have d:(2:ℝ)⁻¹≤(1-((2:ℝ)^a)⁻¹)^T:=by
  have h:=one_add_mul_le_pow (show -2≤ -((2:ℝ)^a)⁻¹ by linarith) T
  rw [← sub_eq_add_neg,mul_neg,eq] at h
  linarith
 calc
  _≤((1-((2:ℝ)^a)⁻¹)^T)^8:=powLeft (by norm_num) d _
  _≤_:=by
   rw [← k59]
   exact powAnti (by linarith) (sub_le_self _ (by positivity))
    (by rw [← b] at cap; omega)
theorem u402 {e p l d:ℕ} (fit:d+1+l≤e) :
 (2:ℝ)⁻¹^((d+1)*p)*((2:ℝ)^(e*p)/(2:ℝ)^(l*p)) =
  (((2^e/(2^d*2^(l+1)))^p:ℕ):ℝ):=by
 have de:e=(e-(d+1+l))+(d+(l+1)):=by omega
 let u:=e-(d+1+l)
 have eq:(2:ℕ)^e=2^u*(2^d*2^(l+1)):=by
  conv_lhs=>rw [de,k60,k60 2 d]
 rw [eq,Nat.mul_div_cancel _ (by positivity)]
 have a:(2:ℝ)^e=2^u*(2^d*2^(l+1)):=by exact_mod_cast eq
 simp only [k59,k27,k33,a,k61,k145,k137]
 field_simp
end ShelahSpencerH2
namespace ShelahSpencerH2
open Finset
theorem u403 {p q:ℕ} (hp:0<p) (d b:ℕ) :
 ∃ M, ∀ m≥M,
 let D:=zd (m-1)
 let e:=8*D^10
 let R:ℕ:=2^e
 let K:ℕ:=2^(D^6)
 let n:=R^q
 let N:ℕ:=2^(e*p-D^4)
 let h:=((R:ℝ)^p)⁻¹
 ∀ k≤D, ∀ A C F:ℕ, A≤4*R^p→(N/2)^k≤F →
  (R/(2^d*(2*K)))^p≤C →
 let mass:=(F:ℝ)*h^k*(1-h)^(A-k)*C
 (2:ℝ)⁻¹^((D^4+1)*k+(d+1)*p+9)*((R:ℝ)^p/(K:ℝ)^p)≤ mass/2 ∧
  k113 (-mass/8)≤((n:ℝ)^(b*D))⁻¹:=by
 obtain ⟨M,tail⟩:=u397 (q:=q) hp (8+(d+1)*p) b
 refine ⟨M+d+16,fun m hm=>?_⟩
 intro D e R K n N h k hk A C F cap fam cen mass
 have md:m≤D:=u78 _ (by omega)
 have r:1≤D:=by omega
 have w:D≤D^10:=lePow (by decide) _
 have y:=natPowR r (by decide:4≤10)
 have x:=natPowR r (by decide:6≤10)
 have ep:e≤e*p:=leMulR _ hp
 have v:d+1+D^6≤e:=by dsimp [e]; omega
 have i:e*p=D^4+1+(e*p-D^4-1):=by dsimp [e] at ep ⊢; omega
 have rp:R^p=2^(e*p):=(k59 _ _ _).symm
 have er:(R:ℝ)^p=(2:ℝ)^(e*p):=by exact_mod_cast rp
 have j:N/2=2^(e*p-D^4-1):=by
  have o:0<e*p-D^4:=by omega
  have eq:N=2^(e*p-D^4-1)*2:=by dsimp [N]; rw [← k61,subAdd o]
  rw [eq,Nat.mul_div_cancel _ (by decide)]
 have f:(2:ℝ)^((e*p-D^4-1)*k)≤F:=by rw [j] at fam; rw [k59]; exact_mod_cast fam
 have c:(2:ℝ)⁻¹^((d+1)*p)*((R:ℝ)^p/(K:ℝ)^p)≤C:=by
  have g:=u402 (p:=p) v
  rw [show 2^(D^6+1)=2*K from pow_succ' _ _] at g
  have kr:(K:ℝ)^p=(2:ℝ)^(D^6*p):=by simp [K,k59]
  rw [er,kr,g]; exact_mod_cast cen
 have t:(2:ℝ)⁻¹^8≤(1-h)^(A-k):=by
  dsimp only [h]; rw [er]
  exact u401 (by omega) ((Nat.sub_le _ _).trans (rp ▸ cap))
 let a:=(D^4+1)*k+8+(d+1)*p
 have u:(2:ℝ)⁻¹^a*((R:ℝ)^p/(K:ℝ)^p)≤ mass :=
  u398 i (R:ℝ) (K:ℝ) (by dsimp [R]; positivity) (by dsimp [K]; positivity)
   er F C f c _ t
 refine ⟨?_,tail m (by omega) a (by change (D^4+1)*k+8+(d+1)*p≤(D^4+1)*D+(8+(d+1)*p); have:=natMulL (D^4+1) hk; omega) _ u⟩
 rw [show (D^4+1)*k+(d+1)*p+9=a+1 by dsimp [a]; omega,k61]
 linarith
end ShelahSpencerH2
namespace ShelahSpencerH2.Tower
open Finset MeasureTheory
theorem u404 {p q:ℕ} (hp:0<p) (hq:0<q) (d:ℕ) :
 ∃ M, ∀ m≥M,
 let n:=scale q m
 let D:=zd (m-1)
 let R:ℕ:=2^(8*D^10)
 let K:ℕ:=2^(D^6)
 let N:ℕ:=2^(8*D^10*p-D^4)
 let X:=(R:ℝ)^p/(K:ℝ)^p
 ∀ (h:UnitI), (h:ℝ)=((R:ℝ)^p)⁻¹ →
 ∀ (P:ℕ→FSet (Fin n)) (Q:FSet (Fin n)) (t:Root p q)
  (base primed:s4 t→Fin n) (labels:Fin n→Fin n→Root p q→Fin n),
 (∀ i< m, k57 (P i) Q)→(∀ i< m, ∀ j, base j ∉ P i)→(∀ j, primed j ∉ Q) →
 (∀ i< m, ∀ v∈Q, ∀ z∈Q, ∀ j, labels v z j ∉ P i) →
 let A (G:SGraph (Fin n)):=(endpointSet G Q t base).toFinset
 let C (G:SGraph (Fin n)) i:=(endpointSet G (P i) t primed).toFinset
 let rel (G:SGraph (Fin n)) v z:=pathInside G Q (labels v z)
 let raw G (x:Fin m→Fin n):=∃ F, RawPrefix G Q t base primed (fun r=>↑(P r)) (rel G) x F
 (k78 (Fin n) h).real {G | (A G).card≤4*R^p ∧
  (∀ i< m, (R/(2^d*(2*K)))^p≤(C G i).card) ∧
  (∀ B F:FSet (Fin n), B⊆Q→B.card≤zd (m-2)→F.card+p*B.powerset.card≤2*p*D →
   (N/2)^B.powerset.card≤(separatedChoices G Q t base F B (rel G)).card) ∧
  ((univ.filter (raw G)).card:ℝ)<(2:ℝ)⁻¹^(4*D^5)*X^m}≤(n:ℝ)⁻¹:=by
 let b:=2*p+8
 let c:=(d+1)*p+9
 obtain ⟨M,cut⟩:=u403 (q:=q) hp d b
 refine ⟨M+c+2*p+18,fun m hm=>?_⟩
 intro n D R K N X h probability P Q t base primed labels sep hb ht out A C rel raw
 have md:m≤D:=u78 m (by omega)
 have hn:0<n:=by dsimp [n,scale]; positivity
 have dp:1≤D:=by omega
 have u:D^2+1≤n:=by
  have a:=natPowR dp (by decide:2≤10)
  have w:D^2<8*D^10:=by have:=onePow 10 D dp; omega
  exact (show D^2+1≤8*D^10 by omega).trans
   (ltTwoPow.le.trans (lePow hq.ne' _))
 let f:=2*p*D
 let e:=((n:ℝ)^(b*D))⁻¹
 let g (B:FSet (Fin n)):=⌊(2:ℝ)⁻¹^((D^4+1)*B.powerset.card+c)*X⌋₊
 have k:=u400 (m:=m) (b:=D) (f:=f) hn h (fun i=>P i.val) Q t
  base primed (fun i=> sep i.val i.isLt) (fun i=>hb i.val i.isLt) ht labels
  (fun i=>out i.val i.isLt) (fun _=>g) e (by dsimp [e]; positivity)
 refine (probMono (μ:=k78 (Fin n) h) ?_ (measFinite _ _)).trans
  (k.trans ?_)
 · rintro G ⟨cap,cc,choices,low⟩
   by_contra! no
   apply low.not_ge
   apply u396 (d:=c) (by omega) G Q t base primed (fun r=>↑(P r)) (rel G) X
    (by dsimp [X]; positivity)
   intro r hr x F hx
   let B:=priorLevel (bulkLevel G Q t base) x
   obtain ⟨size,sub,power,reserve⟩:=hx.priorBounds hr
   change B.card≤zd (m-2) at size
   change B⊆Q at sub
   change B.powerset.card=zd r at power
   have kD:B.powerset.card≤D:=by rw [power]; exact u77 (by omega)
   have cf:=choices B F sub size reserve
   obtain ⟨large,a⟩:=cut m (by omega) B.powerset.card kD (A G).card
    (C G r).card _ cap cf (cc r hr)
   rw [← probability] at large a
   change (2:ℝ)⁻¹^((D^4+1)*zd r+c)*X≤_
   rw [← power]
   by_contra! few
   apply no
   change F.card+p*B.powerset.card≤f at reserve
   refine ⟨⟨r,hr⟩,B,F,sub,size.trans (u77 (show m-2≤ m-1 by omega)),by omega,?_,?_,?_⟩
   · apply (Nat.floor_le (by dsimp [X]; positivity)).trans
     simpa only [c,Nat.add_assoc] using large
   · change k113 (-((separatedChoices G Q t base F B (rel G)).card*(h:ℝ)^B.powerset.card*
       (1-(h:ℝ))^((A G).card-B.powerset.card))*(C G r).card/8)≤e
     rw [neg_mul]; exact a
   · exact Nat.le_floor few.le
 · have d2:D≤D^2:=lePow (by decide) _
   have f2:f≤D^2:=by rw [k73]; exact natMulR D (by omega)
   have o:m*((D+1)*n^D)*((f+1)*n^f)*n≤n^(b*D):=calc
    _≤n*((n)*n^D)*(n*n^f)*n:=by gcongr <;> omega
    _=n^(D+f+4):=by rw [k60,k60]; ring
    _≤_:=natPowR hn (by dsimp [f,b]; rw [k30]; omega)
   dsimp [e]
   rw [← div_eq_mul_inv,← k138,div_le_div_iff₀ (by positivity) (by positivity),k150]
   exact_mod_cast o
open Finset MeasureTheory
theorem primed_extension {p q n:ℕ} (s t:Root p q)
 (a:Fin (fcard (Parameters s t))→Fin n) (ha:k53 a) :
 ∃ f:Root p q→Fin n, k53 f∧k46 f⊆k46 a ∧
  (∀ i j, f i ≠ levelRoots s t a j) ∧ ∀ j:s4 t, f j.val=primedRoots s t a j:=by
 let c:=k55 (Parameters s t)
 let b (j:Root p q):Parameters s t :=
  if h:j=t then .inr (.inr (.inr false)) else .inr (.inl ⟨j,h⟩)
 refine ⟨fun j=>a (c (b j)),ha.comp (c.injective.comp ?_),?_,?_,?_⟩
 · intro i j eq
   dsimp only [b] at eq
   split_ifs at eq <;> simp_all
 · rintro _ ⟨j,rfl⟩; exact ⟨_,rfl⟩
 · intro i j e
   have eq := c.injective (ha e)
   change b i=k51 j at eq
   dsimp only [b] at eq; split_ifs at eq
 · intro j; simp [b,j.property,c,primedRoots]
theorem raw_chains_on_blocks {p q:ℕ} (hp:0<p) (hpq:p<q) (cop:p.Coprime q)
 (hα:0<(p:ℝ)/q) (s t:Root p q) (hs:s.1.val=0) (ht:t.1.val=p-1) (ne:t≠s) :
 ∃ M, ∀ m≥M,
 let D:=zd (m-1)
 let R:ℕ:=2^(8*D^10)
 let n:=scale q m
 let K:ℕ:=2^(D^6)
 let k:=fcard (Parameters s t)
 ∀ (a:Fin k→Fin n), k53 a→∀ (J:FSet (Fin n)) (P:ℕ→FSet (Fin n)),
 4*(J.card+k)*2^(2*D^2)≤n →
 (∀ i< m, P i⊆J∧(∀ j, a j ∉ P i)∧n≤(2*K)*(P i).card) →
 let U:=(k46 a)ᶜ \ (J:Set (Fin n))
 let raw G (x:Fin m→Fin n):=∃ F, RawPrefix G U t (levelRoots s t a) (primedRoots s t a)
  (fun i=>↑(P i)) (fun v z=>pathInside G U (s193 s t a v z)) x F
 (sparseRG n ((p:ℝ)/q) hα).real {G |
  ((univ.filter (raw G)).card:ℝ)<(2:ℝ)⁻¹^(4*D^5)*((R:ℝ)^p/(K:ℝ)^p)^m} ≤
  (m+10)*(n:ℝ)⁻¹:=by
 obtain ⟨d,m₁,centers⟩:=s221 hp hpq.le cop hα t 0
 obtain ⟨m₂,cap⟩:=s67 hp hpq.le cop hα t
 obtain ⟨m₃,traces⟩:=u367 hp hpq cop hα s t hs ht ne
 obtain ⟨m₄,rows⟩:=u404 (q:=q) hp (hp.trans hpq) d
 refine ⟨m₁+m₂+m₃+m₄+16,fun m hm=>?_⟩
 intro D R n K k a ha J P fit room U raw
 let Q:=U.toFinset
 let h:=sparseP n ((p:ℝ)/q) hα
 let μ:=k78 (Fin n) h
 have y:(Q:Set (Fin n))=U:=Set.coe_toFinset _
 have nr:(h:ℝ)=((R:ℝ)^p)⁻¹:=s212 R p q (hp.trans hpq) hα
 have md:m≤D:=u78 _ (by omega)
 have dq:D^6+1≤D^9:=by
  have le:=natPowR (show 1≤D by omega) (by decide:7≤9)
  rw [k61 D 6] at le
  have a:=natMulL (D^6) (show 2≤D by omega)
  have nz:=onePow 6 D (by omega)
  omega
 have w i (hi:i< m):k57 (P i) Q :=
  k25.mpr fun _ hv hu=>(k47.mp hu).2 ((room i hi).1 hv)
 have prim j:primedRoots s t a j ∉ Q:=fun hv=>(k47.mp hv).1 ⟨_,rfl⟩
 have H i (hi:i< m) v (hv:v∈Q) z (hz:z∈Q) j:s193 s t a v z j ∉ P i:=by
  dsimp only [s193]
  split_ifs
  · exact fun h=>k25.mp (w _ hi) h hv
  · exact fun h=>k25.mp (w _ hi) h hz
  · exact (room i hi).2.1 _
 have u:=rows m (by omega) h nr P Q t (levelRoots s t a) (primedRoots s t a) (s193 s t a)
  w (fun i hi j=>(room i hi).2.1 _) prim H
 dsimp only at u
 rw [y] at u
 let A (G:SGraph (Fin n)):=(endpointSet G U t (levelRoots s t a)).toFinset
 let C (G:SGraph (Fin n)) i:=(endpointSet G (P i) t (primedRoots s t a)).toFinset
 let c (i:Fin m):={G:SGraph (Fin n) | (C G i.val).card<(R/(2^d*(2*K)))^p}
 obtain ⟨g,inj,inside,_,bind⟩:=primed_extension s t a ha
 have E (i:Fin m):μ.real (c i)≤(n:ℝ)⁻¹:=by
  have e:=centers m (by omega) (D^6+1) dq (P i.val) (by
   change n≤2^(D^6+1)*((P i.val).card-0)
   rw [pow_succ',Nat.sub_zero]; exact (room i.val i.isLt).2.2)
  refine (probMono (μ:=μ) ?_ (measFinite _ _)).trans e
  rintro G hG
  refine ⟨k85,g,inj,?_⟩
  simp only [Set.range_eq_empty,Set.sdiff_empty,funext bind,pow_succ' 2 (D^6)]
  change (C G i.val).card<(R/(2^d*(2*K)))^p
  exact hG
 have b:μ.real (⋃ i:Fin m, c i)≤ m*(n:ℝ)⁻¹:=calc
  _≤ ∑ i, μ.real (c i):=measureReal_iUnion_fintype_le _
  _≤ ∑ _i:Fin m, (n:ℝ)⁻¹:=k4 fun i _=>E i
  _=_:=by simp
 have ub:=cap m (by omega)
 have tr:=traces m (by omega) J fit
 obtain ⟨f,finj,rangeF,fb⟩:=s85 s t a ha
 let o:={G:SGraph (Fin n) | 4*R^p<(A G).card}
 have ub':μ.real o≤(n:ℝ)⁻¹:=by
  refine (probMono (μ:=μ) ?_ (measFinite _ _)).trans ub
  rintro G hg
  refine ⟨f,finj,?_⟩
  rw [funext fb]
  have r:U⊆({f t}ᶜ:Set (Fin n)):=by
   intro v hv h
   have eq:v=f t:=h
   exact hv.1 (eq ▸ rangeF ⟨t,rfl⟩)
  exact (le_of_lt hg).trans (k3 (Set.toFinset_subset_toFinset.mpr (s56 G r t _)))
 refine (probMono (μ:=μ) (s₂:=o∪((⋃ i, c i)∪(_∪_))) ?_ (measFinite _ _)).trans
  ((probUnion _ _).trans ((k62 ub' ((probUnion _ _).trans
   (k62 b ((probUnion _ _).trans (k62 tr u))))).trans ?_))
 · rintro G low
   change _∨_∨_∨_
   by_contra! avoid
   apply avoid.2.2.2
   refine ⟨k74 avoid.1,?_,?_,low⟩
   · intro i hi
     by_contra! bad
     exact avoid.2.1 (k86.mpr ⟨⟨i,hi⟩,bad⟩)
   · intro B F r size res
     by_contra! bad
     exact avoid.2.2.1 ⟨a,ha,B,F,size,fun z hz ⟨j,eq⟩ =>
      (k47.mp (r hz)).1 ⟨j,eq.symm⟩,res,bad⟩
 · change (n:ℝ)⁻¹+(m*(n:ℝ)⁻¹+(8*(n:ℝ)⁻¹+(n:ℝ)⁻¹))≤_
   linarith
open Finset MeasureTheory
theorem u407 {p q n:ℕ} (s t:Root p q)
 (a:Fin (fcard (Parameters s t))→Fin n) (ha:k53 a)
 {x:Fin n} (unnamed:¬ named a x):k53 (s193 s t a x (s192 s t a)):=by
 have f k:x≠a k:=fun e=>unnamed ⟨k,e⟩
 let d:=k55 (Parameters s t)
 let g (i:{j:Root p q // j≠s∧j≠t}):=a (d (.inr (.inr (.inl i))))
 have c i:s192 s t a≠g i:=by
  intro e
  have b:=k52.inj (k52.inj (d.injective (ha e)))
  contradiction
 intro i j h
 dsimp only [s193] at h
 split_ifs at h <;> first
  | subst_vars; rfl
  | contradiction
  | exact k115 (f _ h)
  | exact k115 (f _ h.symm)
  | exact k115 (c _ h)
  | exact k115 (c _ h.symm)
  | exact k56 k117 (k51.inj (k52.inj (k52.inj (d.injective (ha h)))))
theorem marker_profiles {p q:ℕ} (hp:0<p) (hpq:p<q) (cop:p.Coprime q)
 (hα:0<(p:ℝ)/q) (s t:Root p q) (ne:t≠s) :
 ∃ w M:ℕ, ∀ m≥M,
 let D:=zd (m-1)
 let R:ℕ:=2^(8*D^10)
 let n:=R^q
 let h:=sparseP n ((p:ℝ)/q) hα
 ∀ (a:Fin (fcard (Parameters s t))→Fin n), k53 a →
 ∀ Q:FSet (Fin n), n≤2*Q.card→(∀ j, a j ∉ Q) →
 ∃ good:Set (SGraph (Fin n)), (k78 (Fin n) h).real goodᶜ≤3*(n:ℝ)⁻¹ ∧
 ∀ G∈good, ∀ x:Fin m→Fin n, k53 x→(∀ i, ¬ named a (x i)) →
 ∀ S:FSet (Fin m),
 let W i:=(endpointSet G Q t (fun j=> s193 s t a (x i) (s192 s t a) j.val)).toFinset
 (2:ℝ)⁻¹^(w*m)≤(1-(h:ℝ))^((univ \ S).biUnion W).card*
  ∏ i∈S, (1-(1-(h:ℝ))^(s156 univ W i).card):=by
 obtain ⟨f,m₁,lb⟩:=s221 hp hpq.le cop hα t 0
 obtain ⟨m₂,ub⟩:=s67 hp hpq.le cop hα t
 obtain ⟨m₃,ov⟩:=s239 hp hpq.le cop hα t s ne.symm
 let c:=(2^f*2)^p
 let C:=2*c
 let w:=256*(C+1)
 refine ⟨w,m₁+m₂+m₃+2*c+f+16,fun m hm=>?_⟩
 intro D R n h a ha Q room off
 let μ:=k78 (Fin n) h
 let e:=8*D^10
 let H:=2^(e*p-1)
 let lo:=(R/(2^f*2))^p
 let M:=2^(4*D^10)
 let b:=M*R^(p-1)
 have md:m≤D:=u78 _ (by omega)
 have D1:1≤D:=by omega
 have d10:D≤D^10:=lePow (by decide) _
 have hi:=ub m (by omega)
 have K:=ov m (by omega)
 have E:=lb m (by omega) 1 (onePow _ _ D1) Q (by change n≤2^1*(Q.card-0); simpa only [pow_one,Nat.sub_zero] using room)
 let J:={G:SGraph (Fin n) | ∃ r:Root p q→Fin n, k53 r ∧
  (endpointSet G Q t (fun j=>r j.val)).toFinset.card<lo}
 have E':μ.real J≤(n:ℝ)⁻¹:=by
  refine (probMono (μ:=μ) ?_ (measFinite _ _)).trans E
  rintro G ⟨r,A,fail⟩
  refine ⟨k85,r,A,?_⟩
  simp only [Set.range_eq_empty,Set.sdiff_empty,pow_one]
  exact fail
 let g (G:SGraph (Fin n)) (r:Root p q→Fin n) :=
  (endpointSet G ({r t}ᶜ) t (fun j=>r j.val)).toFinset
 let I:={G | ∃ r, k53 r∧4*R^p≤(g G r).card}
 let d:={G | ∃ r u, k53 r∧k53 u∧u s ∉ k46 r ∧
  b≤(g G r∩g G u).card}
 change μ.real I≤(n:ℝ)⁻¹ at hi
 change μ.real d≤(n:ℝ)⁻¹ at K
 refine ⟨(J∪(I∪d))ᶜ,?_,?_⟩
 · rw [compl_compl]
   exact (probUnion _ _).trans ((k62 E' ((probUnion _ _).trans
    (k62 hi K))).trans (by change (n:ℝ)⁻¹+((n:ℝ)⁻¹+(n:ℝ)⁻¹)≤_; linarith))
 intro G good x hx un S W
 change ¬ (_∨_∨_) at good
 let r i:=s193 s t a (x i) (s192 s t a)
 let T i:=(endpointSet G ({r i t}ᶜ) t (fun j=>r i j.val)).toFinset
 have A i:k53 (r i):=u407 s t a ha (un i)
 have o i:W i⊆T i:=Set.toFinset_subset_toFinset.mpr (s56 G (by
  intro v hv eq
  have et:r i t=s192 s t a:=by simp [r,s193,ne]
  exact off _ (et ▸ (Set.mem_singleton_iff.mp eq ▸ hv))) t _)
 have B:2*H=R^p:=by
  dsimp [H,R,e]; rw [← k59,← pow_succ',subAdd (k37 (by positivity) hp)]
 have L i:lo≤(W i).card:=k74 (fun h=>good (.inl ⟨r i,A i,h⟩))
 have P i:(W i).card≤8*H:=by
  have no:¬ 4*R^p≤(T i).card:=fun h=>good (.inr (.inl ⟨r i,A i,h⟩))
  rw [← B] at no; have:=k3 (o i); omega
 have F i j (diff:i≠j):(W i∩W j).card≤b:=by
  have X:r j s ∉ k46 (r i):=by
   rintro ⟨k,eq⟩
   simp only [r,s193] at eq
   split_ifs at eq <;> first | exact diff (hx eq) | exact un j ⟨_,eq.symm⟩
  have no:¬ b≤(T i∩T j).card:=fun h=>good (.inr (.inr ⟨r i,r j,A i,A j,X,h⟩))
  exact (k3 (inter_subset_inter (o i) (o j))).trans (Nat.le_of_not_ge no)
 have Y:lo*c=R^p:=by
  dsimp [lo,c,R]
  rw [← k61, Nat.pow_div (by omega:f+1≤8*D^10) (by decide:0<2),
   ← k137,← k60,subAdd (by omega)]
 have mr:M*M=R:=by dsimp [M,R]; rw [← k60]; congr 1; omega
 have Z:2*m*b≤lo:=by
  have N:2*m*c≤M:=calc
   _≤D^2:=by rw [k73]; nlinarith only [natMul md (show 2*c≤D by omega)]
   _≤2^(D^2):=ltTwoPow.le
   _≤_:=natPowR (by decide) (by
    have:=natPowR D1 (by decide:2≤10); omega)
  refine Nat.le_of_mul_le_mul_right ?_ (show 0< c by dsimp [c]; positivity)
  rw [Y]
  calc
   _=(2*m*c)*(M*R^(p-1)):=by dsimp [b]; ring
   _≤_:=natMulR _ N
   _=R^p:=by rw [← k77,mr,← pow_succ',subAdd hp]
 have z i (_:i∈S):2*H≤(s156 univ W i).card*C:=by
  have hsz:=s159 univ W i b (fun j _ ne=>F i j ne.symm)
  have V:(univ.erase i).card≤ m:=by simp
  have:=natMulR b V
  have ll:=L i
  have O:lo≤(s156 univ W i).card*2:=by rw [k29] at Z; omega
  rw [B,← Y]; exact (natMulR c O).trans_eq (k29 _ _ _)
 have neg:((univ \ S).biUnion W).card≤8*m*H:=calc
  _≤ ∑ j∈univ \ S,(W j).card:=k7
  _≤ ∑ _j∈univ \ S,8*H:=k4 fun i _=>P i
  _≤_:=by
   simp only [sum_const,nsmul_eq_mul]
   have sz:(univ \ S).card≤ m:=by simpa using k3 (sdiff_subset (s:=univ) (t:=S))
   exact (natMulR (8*H) sz).trans_eq (by ring)
 have y:(h:ℝ)=((2*H:ℕ):ℝ)⁻¹:=by rw [B,k27]; exact s212 _ _ _ (hp.trans hpq) _
 have est:=s214 S (fun i=>(s156 univ W i).card) _ H C m (by dsimp [H]; positivity)
  (by dsimp [C,c]; positivity) neg (by simpa using S.card_le_univ) z
 have U:((w:ℝ)^m)⁻¹≤(1-(h:ℝ))^((univ \ S).biUnion W).card*
  ∏ i∈S, (1-(1-(h:ℝ))^(s156 univ W i).card):=by
  rw [y]
  simpa only [w,k36,Nat.cast_add,Nat.cast_one,k33] using est
 refine k68 ?_ U
 rw [k145,k59]
 apply inv_anti₀ (by dsimp [w]; positivity)
 exact powLeft (castPos _) (by exact_mod_cast (ltTwoPow (n:=w)).le) m
open Finset MeasureTheory
theorem bulk_marker_block {p q:ℕ} (hp:0<p) (hpq:p<q) (cop:p.Coprime q)
 (hα:0<(p:ℝ)/q) (s t:Root p q) (ne:t≠s) :
 ∃ w c M:ℕ, ∀ m≥M,
 let D:=zd (m-1)
 let R:ℕ:=2^(8*D^10)
 let n:=R^q
 let K:ℕ:=2^(D^6)
 let X:=(R:ℝ)^p/(K:ℝ)^p
 ∀ (a:Fin (fcard (Parameters s t))→Fin n), k53 a →
 ∀ P Q:FSet (Fin n), k57 P Q→n≤2*Q.card→n≤(2*K)*P.card →
 (∀ j, a j ∉ Q)→(∀ j, a j ∉ P)→∀ S:FSet (Fin m),
 (sparseRG n ((p:ℝ)/q) hα).real {G | ∃ x:Fin m→Fin n,
  k53 x∧(∀ i, x i ∉ P∧¬ named a (x i)) ∧
  (((endpointSet G P t (primedRoots s t a)).toFinset.filter
   (fun v=>∀ i, pathInside G Q (s193 s t a (x i) v)↔i∈S)).card:ℝ) <
   (2:ℝ)⁻¹^(w*m+c+1)*X}≤5*(n:ℝ)⁻¹:=by
 obtain ⟨w,m₁,profile⟩:=marker_profiles hp hpq cop hα s t ne
 obtain ⟨d,m₂,lb⟩:=s221 hp hpq.le cop hα t 0
 let c:=(d+1)*p
 obtain ⟨m₃,tail⟩:=u397 (q:=q) hp c 2
 refine ⟨w,c,m₁+m₂+m₃+w+d+16,fun m hm=>?_⟩
 intro D R n K X a ha P Q dis roomQ roomP offQ offP S
 let h:=sparseP n ((p:ℝ)/q) hα
 let μ:=k78 (Fin n) h
 let e:=w*m+c
 let k:=(2:ℝ)⁻¹^(e+1)*X
 let o:=((n:ℝ)^(2*D))⁻¹
 let A (G:SGraph (Fin n)):=(endpointSet G P t (primedRoots s t a)).toFinset
 obtain ⟨good,hgood,reg⟩:=profile m (by omega) a ha Q roomQ offQ
 have md:m≤D:=u78 _ (by omega)
 have dp:1≤D:=by omega
 have J:D≤D^10:=lePow (by decide) _
 have H:d+1+D^6≤8*D^10:=by have:=natPowR dp (by decide:6≤10); omega
 have dq:D^6+1≤D^9:=by
  have le:=natPowR dp (by decide:7≤9)
  rw [k61 D 6] at le
  have:=natMulL (D^6) (show 2≤D by omega)
  have:=onePow 6 D dp
  omega
 let b:=(R/(2^d*(2*K)))^p
 have f:=lb m (by omega) (D^6+1) dq P (by
  change n≤2^(D^6+1)*(P.card-0); rw [pow_succ',Nat.sub_zero]; exact roomP)
 obtain ⟨g,inj,_,_,bind⟩:=primed_extension s t a ha
 have f':μ.real {G | (A G).card<b}≤(n:ℝ)⁻¹:=by
  refine (probMono (μ:=μ) ?_ (measFinite _ _)).trans f
  intro G fail
  refine ⟨k85,g,inj,?_⟩
  simp only [Set.range_eq_empty,Set.sdiff_empty,funext bind,pow_succ' 2 (D^6)]
  exact fail
 have F:∀ j, primedRoots s t a j ∉ Q:=fun _=>offQ _
 have y:∀ v∈P, ¬ named a v:=fun _ hv ⟨j,eq⟩=>offP j (eq ▸ hv)
 have B:=u368 (I:=⌊k⌋₊) s t ne h a ha (primedRoots s t a) P Q
  dis F y S o (by dsimp [o]; positivity)
 dsimp only at B
 have wt:(2:ℝ)⁻¹^c*X=b:=by
  have v:=u402 (p:=p) H
  simpa only [c,X,R,K,b,k27,k33,← k59,pow_succ' 2 (D^6)] using v
 refine (probMono (μ:=μ) (s₂:=goodᶜ∪({G | (A G).card<b}∪_)) ?_ (measFinite _ _)).trans
  ((probUnion _ _).trans ((k62 hgood ((probUnion _ _).trans (k62 f' B))).trans ?_))
 · rintro G ⟨x,ix,site,few⟩
   change _∨_∨_
   by_contra! no
   have ok:G∈good:=by simpa only [Set.notMem_compl_iff] using no.1
   let C:=A G∩P
   have eq:C=A G:=inter_eq_left.mpr (by
    intro v hv
    obtain ⟨u,eq,inside,_⟩:=k47.mp hv
    exact eq ▸ inside t.1)
   have ac:(2:ℝ)⁻¹^c*X≤C.card:=by
    rw [eq,wt]; exact_mod_cast (k74 no.2.1:b≤(A G).card)
   have r:=reg G ok x ix (fun i=>(site i).2) S
   let W i:=(endpointSet G Q t (fun j:s4 t=> s193 s t a (x i) (s192 s t a) j.val)).toFinset
   let u:=(1-(h:ℝ))^((univ \ S).biUnion W).card*∏ i∈S,(1-(1-(h:ℝ))^(s156 univ W i).card)
   change (2:ℝ)⁻¹^(w*m)≤u at r
   have r0:0≤u:=(show 0≤(2:ℝ)⁻¹^(w*m) by positivity).trans r
   have E:(2:ℝ)⁻¹^e*X≤u*C.card:=by
    dsimp [e]; rw [k60,k77]
    exact mul_le_mul r ac (by dsimp [X]; positivity) r0
   have sz:e≤(D^4+1)*D+c:=by
    dsimp [e]; have d4:D≤D^4:=lePow (by decide) _
    exact Nat.add_le_add_right (natMul (by omega) md) _
   have z:=tail m (by omega) e sz _ E
   apply no.2.2
   refine ⟨x,site,?_,?_,?_⟩
   · apply (Nat.floor_le (by dsimp [k,X]; positivity)).trans
     change (2:ℝ)⁻¹^(e+1)*X≤u*C.card/2
     rw [k61]; linarith
   · change k113 (-u*C.card/8)≤o
     rw [neg_mul]; exact z
   · apply Nat.le_floor
     change (((C.filter _).card):ℝ)≤k
     rw [eq]; exact few.le
 · have hn:1≤(n:ℝ):=by exact_mod_cast (onePow q R oneTwoPow)
   have L:(n:ℝ)^m*o≤(n:ℝ)⁻¹:=by
    dsimp [o]
    rw [← div_eq_mul_inv,← k138,div_le_div_iff₀ (by positivity) (by positivity),k150,← k61]
    exact pow_le_pow_right₀ hn (by omega)
   change 3*(n:ℝ)⁻¹+((n:ℝ)⁻¹+(n:ℝ)^m*o)≤_
   linarith
open Finset MeasureTheory
theorem raw_families_on_blocks {p q:ℕ} (hp:0<p) (hpq:p<q) (cop:p.Coprime q)
 (hα:0<(p:ℝ)/q) (s t:Root p q) (hs:s.1.val=0) (ht:t.1.val=p-1) (ne:t≠s) :
 ∃ M, ∀ m≥M,
 let D:=zd (m-1)
 let R:ℕ:=2^(8*D^10)
 let n:=R^q
 let K:ℕ:=2^(D^6)
 let X:=(R:ℝ)^p/(K:ℝ)^p
 let k:=fcard (Parameters s t)
 let I:={j:Fin m // 0< j.val}
 ∀ (a:Fin k→Fin n), k53 a→∀ (J:FSet (Fin n))
  (P:ℕ→FSet (Fin n)) (B:I→FSet (Fin n)),
 4*(J.card+k)*2^(2*D^2)≤n →
 (∀ i< m, P i⊆J∧(∀ j, a j ∉ P i)∧n≤(2*K)*(P i).card) →
 (∀ i, B i⊆J∧(∀ j, a j ∉ B i)∧n≤(2*K)*(B i).card) →
 (Pairwise fun i j:Fin m=>k57 (P i.val) (P j.val)) →
 (∀ (i:Fin m) j, k57 (P i.val) (B j)) →
 let U:=(k46 a)ᶜ \ (J:Set (Fin n))
 let raw G (x:Fin m→Fin n):=∃ F, RawPrefix G U t (levelRoots s t a) (primedRoots s t a)
  (fun i=>↑(P i)) (fun v z=>pathInside G U (s193 s t a v z)) x F
 (sparseRG n ((p:ℝ)/q) hα).real {G |
  ((univ.filter (raw G)).card:ℝ)<(2:ℝ)⁻¹^(4*D^5)*X^m ∨
  ∃ x, raw G x∧((rawMarkers G U s t a (fun j=>↑(B j)) x).card:ℝ) <
   (2:ℝ)⁻¹^(4*D^5)*X^(fcard I)}≤1/100:=by
 obtain ⟨m₁,chains⟩:=raw_chains_on_blocks hp hpq cop hα s t hs ht ne
 obtain ⟨w,c,m₂,markers⟩:=bulk_marker_block hp hpq cop hα s t ne
 refine ⟨m₁+m₂+w+c+1600,fun m hm=>?_⟩
 intro D R n K X k I a ha J P B fit proom broom dis cross U raw
 let Q:=U.toFinset
 have qe:(Q:Set (Fin n))=U:=Set.coe_toFinset _
 let μ:=sparseRG n ((p:ℝ)/q) hα
 have:ProbMeas μ:=by dsimp [μ,sparseRG]; infer_instance
 have md:m≤D:=u78 _ (by omega)
 have dp:1≤D:=by omega
 let b:=fcard I
 have A:b≤ m:=by
  change fcard {j:Fin m // 0< j.val}≤ m
  simpa using Fintype.card_le_of_injective (fun j:{j:Fin m // 0< j.val}=>j.val) Subtype.val_injective
 have H:n≤2*Q.card:=by
  let E:=J∪univ.image a
  have W:Q=univ \ E:=by ext z; simp [Q,U,E,and_comm]
  have Y:E.card≤J.card+k:=(k22 _ _).trans
   (Nat.add_le_add_left ((k11).trans (by simp)) _)
  have h:=leMulR (4*(J.card+k)) (k40 (2*D^2))
  rw [W,card_sdiff_of_subset (subset_univ _),k10,k92]
  omega
 have o j:a j ∉ Q:=fun h=>(k47.mp h).1 ⟨j,rfl⟩
 let v:=(2:ℝ)⁻¹^(w*m+c+1)*X
 let u (j:I):={G:SGraph (Fin n) | ∃ x:Fin m→Fin n,
  k53 x∧(∀ i, x i ∉ B j∧¬ named a (x i)) ∧
  (((endpointSet G (B j) t (primedRoots s t a)).toFinset.filter
   (fun z=>∀ i, pathInside G U (s193 s t a (x i) z)↔j.val≤ i)).card:ℝ)< v}
 have S (j:I):μ.real (u j)≤5*(n:ℝ)⁻¹:=by
  have O:k57 (B j) Q:=k25.mpr fun _ hv hu=>(k47.mp hu).2 ((broom j).1 hv)
  have e:=markers m (by omega) a ha (B j) Q O H (broom j).2.2 o (broom j).2.1
   (univ.filter (fun i:Fin m=>j.val≤ i))
  simpa only [qe,k0,k2,true_and] using e
 have f:=chains m (by omega) a ha J P fit proom
 have y:μ.real (⋃ j, u j)≤b*(5*(n:ℝ)⁻¹):=calc
  _≤ ∑ j, μ.real (u j):=measureReal_iUnion_fintype_le _
  _≤ ∑ _j:I, 5*(n:ℝ)⁻¹:=k4 fun j _=>S j
  _=_:=by simp [b]
 have V:0≤X:=by dsimp [X]; positivity
 have N:(2:ℝ)⁻¹^(4*D^5)*X^b≤ v^b:=by
  have wm:w*m≤D^2:=by rw [k73]; exact natMul (by omega) md
  have d2:D≤D^2:=lePow (by decide) _
  have T:(w*m+c+1)*b≤4*D^5:=calc
   _≤(3*D^2)*D:=natMul (by omega) (A.trans md)
   _=3*D^3:=by ring
   _≤_:=by have:=natPowR dp (by decide:3≤5); omega
  dsimp [v]; rw [k137,← k59]
  exact mulRight (powAnti (by norm_num) (by norm_num) T) (k64 V _)
 refine (probMono (μ:=μ) (s₂:=_∪⋃ j, u j) ?_ (measFinite _ _)).trans
  ((probUnion _ _).trans ((k62 f y).trans ?_))
 · intro G fail
   rcases fail with ch | ⟨x,⟨F,hx⟩,low⟩
   · exact k80 ch
   right
   by_contra no
   have d (i:Fin m):x i∈P i.val:=by
    obtain ⟨z,eq,h,_⟩:=hx.center_mem i
    exact eq ▸ h t.1
   have ix:k53 x:=by
    intro i j eq
    by_contra diff
    exact k25.mp (dis diff) (eq ▸ d i) (d j)
   have C j:v≤(((endpointSet G (B j) t (primedRoots s t a)).toFinset.filter
    (fun z=>∀ i, pathInside G U (s193 s t a (x i) z)↔j.val≤ i)).card:ℝ):=by
    apply k74
    intro few
    apply no (k86.mpr ⟨j,x,ix,?_,few⟩)
    intro i
    exact ⟨fun h=>k25.mp (cross i j) (d i) h,fun ⟨z,eq⟩ =>
     (proom i.val i.isLt).2.1 z (eq ▸ d i)⟩
   have L:=u392 G U s t a (fun j=>↑(B j)) x ⌈v⌉₊
    (fun j=>Nat.ceil_le.mpr (C j))
   exact low.not_ge (N.trans ((powLeft (by dsimp [v]; positivity) (Nat.le_ceil _) b).trans
    (by exact_mod_cast L)))
 · have d2:D^2≤n:=calc
     _≤2^(8*D^10):=ltTwoPow.le.trans (natPowR (by decide)
      (by have:=natPowR dp (by decide:2≤10); omega))
     _≤_:=lePow (Nat.ne_of_gt (hp.trans hpq)) _
   have r:100*(m+10+b*5)≤n:=by
    have g:=natMulR D (show 1600≤D by omega)
    rw [k73] at d2; omega
   have nr:0<(n:ℝ):=by dsimp [n,R]; positivity
   change ((m:ℝ)+10)*(n:ℝ)⁻¹+b*(5*(n:ℝ)⁻¹)≤_
   rw [show ((m:ℝ)+10)*(n:ℝ)⁻¹+b*(5*(n:ℝ)⁻¹)=(m+10+b*5)/n by ring,
    div_le_div_iff₀ nr (by norm_num),k150]
   exact_mod_cast (by simpa [k28 100] using r:(m+10+b*5)*100≤n)
open Finset
structure Construction {p q n m:ℕ} (s t:Root p q) (size N:ℕ) where
 names:Fin (fcard (Parameters s t))→Fin n
 injective:k53 names
 thin:Bool × Fin m→FSet (Fin n)
 pools:Bool→FSet (Fin n)
 thin_size:∀ i, (thin i).card=size
 pool_size:∀ i, (pools i).card=N
 thin_apart:Pairwise fun i j=>k57 (thin i) (thin j)
 pools_apart:k57 (pools false) (pools true)
 apart:∀ i j, k57 (thin i) (pools j)
 names_out:∀ i j, names j ∉ thin i
 pool_names:∀ j b, names j∈pools b↔j=k55 (Parameters s t) (.inr (.inr (.inr b)))
theorem u412 {p q m n size N:ℕ} (s t:Root p q) (pos:0<N)
 (fit:fcard (Parameters s t)+2*m*size+2*N≤n) :
 Nonempty (Construction (m:=m) (n:=n) s t size N):=by
 let k:=fcard (Parameters s t)
 let A:=Fin k ⊕ (((Bool × Fin m) × Fin size) ⊕ (Bool × Fin N))
 have B:fcard A≤fcard (Fin n):=by
  simpa only [A,k,Fintype.card_sum,Fintype.card_prod,Fintype.card_bool,k92,Nat.add_assoc] using fit
 obtain ⟨f⟩:=Function.Embedding.nonempty_of_card_le B
 let c (b:Bool):=k55 (Parameters s t) (.inr (.inr (.inr b)))
 have g:c false≠c true:=fun e=>Bool.noConfusion
  (k52.inj (k52.inj (k52.inj ((k55 _).injective e))))
 let r (j:Fin k):A:=if j=c false then .inr (.inr (false,⟨0,pos⟩))
  else if j=c true then .inr (.inr (true,⟨0,pos⟩)) else .inl j
 let d:A→Option (Fin k):=k50 some (k50 (fun _=>none) (fun a=> some (c a.1)))
 have o j:d (r j)=some j:=by dsimp [r]; split_ifs <;> simp_all [d]
 let x i:=univ.image (fun z:Fin size=>f (.inr (.inl (i,z))))
 let v i:=univ.image (fun z:Fin N=>f (.inr (.inr (i,z))))
 refine ⟨⟨fun j=>f (r j),f.injective.comp (fun i j e=>Option.some.inj ((o i).symm.trans
  ((k56 d e).trans (o j)))),x,v,?_,?_,?_,?_,?_,?_,?_⟩⟩
 · intro i
   dsimp only [x]
   rw [k18 _ (fun u z e=>k56 k119
    (k51.inj (k52.inj (f.injective e))))]
   simp
 · intro i
   dsimp only [v]
   rw [k18 _ (fun u z e=>k56 k119
    (k52.inj (k52.inj (f.injective e))))]
   simp
 · intro i j ne
   apply k25.mpr
   rintro _ hv hz
   obtain ⟨a,_,rfl⟩:=k1.mp hv
   obtain ⟨b,_,e⟩:=k1.mp hz
   exact ne (k56 k118 (k51.inj (k52.inj (f.injective e)))).symm
 · apply k25.mpr
   intro y hy hz
   obtain ⟨a,_,rfl⟩:=k1.mp hy
   obtain ⟨b,_,e⟩:=k1.mp hz
   exact Bool.noConfusion (k56 k118 (k52.inj (k52.inj (f.injective e))))
 · intro i j
   apply k25.mpr
   intro y hy hz
   obtain ⟨a,_,rfl⟩:=k1.mp hy
   obtain ⟨b,_,e⟩:=k1.mp hz
   have w:=k52.inj (f.injective e)
   contradiction
 · intro i j h
   obtain ⟨z,_,e⟩:=k1.mp h
   have C:=(k56 d (f.injective e)).trans (o j)
   contradiction
 · intro j b
   constructor
   · intro h
     obtain ⟨z,_,e⟩:=k1.mp h
     exact (Option.some.inj ((k56 d (f.injective e)).trans (o j))).symm
   · intro eq
     change j=c b at eq
     subst j
     apply k1.mpr
     exact ⟨⟨0,pos⟩,k2 _,by cases b <;> simp [r,g.symm]⟩
open Finset MeasureTheory
noncomputable def Construction.thinRegion {p q n m size N:ℕ} {s t:Root p q}
 (b:Construction (n:=n) (m:=m) s t size N):=univ.biUnion b.thin
noncomputable def Construction.omitted {p q n m size N:ℕ} {s t:Root p q}
 (b:Construction (n:=n) (m:=m) s t size N):=b.thinRegion∪(b.pools false∪b.pools true)
def Construction.centerBlock {p q n m size N:ℕ} {s t:Root p q}
 (b:Construction (n:=n) (m:=m) s t size N) (r:ℕ):FSet (Fin n) :=
 if h:r< m then b.thin (false,⟨r,h⟩) else ∅
theorem bulk_construction {p q:ℕ} (hp:0<p) (hpq:p<q) (cop:p.Coprime q)
 (hα:0<(p:ℝ)/q) (s t:Root p q) (hs:s.1.val=0) (ht:t.1.val=p-1) (ne:t≠s) :
 ∃ M, ∀ m≥M,
 let D:=zd (m-1)
 let R:ℕ:=2^(8*D^10)
 let n:=R^q
 let K:ℕ:=2^(D^6)
 let N:ℕ:=2^(3*p*D^7)
 let X:=(R:ℝ)^p/(K:ℝ)^p
 let I:={j:Fin m // 0< j.val}
 ∃ b:Construction (n:=n) (m:=m) s t (n/K) N,
 b.thinRegion.card*K≤2*m*n ∧
 let U:=(k46 b.names)ᶜ \ (b.omitted:Set (Fin n))
 let rel G v z:=pathInside G U (s193 s t b.names v z)
 let raw G (x:Fin m→Fin n):=∃ F, RawPrefix G U t (levelRoots s t b.names) (primedRoots s t b.names)
  (fun i=>↑(b.centerBlock i)) (rel G) x F
 (sparseRG n ((p:ℝ)/q) hα).real {G |
  ((univ.filter (raw G)).card:ℝ)<(2:ℝ)⁻¹^(4*D^5)*X^m ∨
  ∃ x, raw G x∧((rawMarkers G U s t b.names (fun j=>↑(b.thin (true,j.val))) x).card:ℝ) <
   (2:ℝ)⁻¹^(4*D^5)*X^(fcard I)}≤1/100:=by
 let k:=fcard (Parameters s t)
 obtain ⟨M₁,room⟩:=u353 p q k (hp.trans hpq)
 obtain ⟨M₂,bulk⟩:=raw_families_on_blocks hp hpq cop hα s t hs ht ne
 refine ⟨M₁+M₂+16,fun m hm=>?_⟩
 intro D R n K N X I
 have a:=room m (by omega)
 change 4*(2*m*(n/K)+2*N+2*k)*2^(2*D^2)≤n at a
 have r:k+2*m*(n/K)+2*N≤n:=by
  have:=leMulR (4*(2*m*(n/K)+2*N+2*k)) (k40 (2*D^2)); omega
 obtain ⟨b⟩:=u412 (m:=m) (size:=n/K) (N:=N) s t (by dsimp [N]; positivity) r
 have thin:b.thinRegion.card≤2*m*(n/K):=by
  apply (k7).trans
  simp [b.thin_size]
 refine ⟨b,(natMulR K thin).trans ?_,?_⟩
 · rw [k29]
   exact natMulL _ (divMulLe _ _)
 intro U rel raw
 have o:b.omitted.card≤2*m*(n/K)+2*N:=by
  have h:=(k22 (b.pools false) (b.pools true)).trans_eq (by rw [b.pool_size,b.pool_size,two_mul]:_=2*N)
  exact (k22 _ _).trans ((k94 thin h))
 have d:1≤D:=zd_pos _
 have f:D^6≤(8*D^10)*q:=by
  have:=natPowR d (by decide:6≤10)
  have:=leMulR (8*D^10) (hp.trans hpq)
  omega
 have g:K ∣ n:=by
  dsimp [K,n,R]
  rw [← k59]
  exact pow_dvd_pow _ f
 have c:n≤(2*K)*(n/K):=by
  have eq:=Nat.div_mul_cancel g
  nlinarith only [eq]
 have e (i:Bool × Fin m):b.thin i⊆b.omitted :=
  fun _ h=>k14 _ (k8.mpr ⟨i,k2 _,h⟩)
 apply bulk m (by omega) b.names b.injective b.omitted b.centerBlock (fun j=>b.thin (true,j.val))
 · exact (natMulR _ (natMulL 4 (by omega))).trans a
 · intro i hi
   rw [Construction.centerBlock,dif_pos hi]
   exact ⟨e _,b.names_out _,by rw [b.thin_size]; exact c⟩
 · intro j
   exact ⟨e _,b.names_out _,by rw [b.thin_size]; exact c⟩
 · intro i j ne
   simpa [Construction.centerBlock,i.isLt,j.isLt] using b.thin_apart
    (show (false,i)≠(false,j) from fun eq=>ne (k56 k119 eq))
 · intro i j
   simpa [Construction.centerBlock,i.isLt] using b.thin_apart (show (false,i)≠(true,j.val) by simp)
open Finset
abbrev MarkerIndex (m:ℕ):={i:Fin m // 0< i.val}
abbrev PrimIndex (m:ℕ):=Fin m ⊕ MarkerIndex m
abbrev LevelIndex (m:ℕ):=(i:Fin m) × Fin (zd i.val)
noncomputable def Construction.primBlock {p q n m z N:ℕ} {s t:Root p q}
 (b:Construction (n:=n) (m:=m) s t z N):PrimIndex m→FSet (Fin n) :=
 k50 (fun i=>b.thin (false,i)) (fun j=>b.thin (true,j.val))
set_option maxHeartbeats 1000000 in
theorem Construction.joint_placement {p q R m z N:ℕ} (hp:0<p) (hpq:p≤q)
 (s t:Root p q) (b:Construction (n:=R^q) (m:=m) s t z N)
 (g h:Root p q→Fin (R^q)) (gi:k53 g) (hi:k53 h)
 (gr:k46 g⊆k46 b.names) (hr:k46 h⊆k46 b.names)
 (gn:∀ j:s4 t, g j.val=primedRoots s t b.names j)
 (hn:∀ j:s4 t, h j.val=levelRoots s t b.names j)
 (G:SGraph (Fin (R^q))) (x:Fin m→Fin (R^q)) (w:MarkerIndex m→Fin (R^q)) :
 let U:=(k46 b.names)ᶜ \ (b.omitted:Set (Fin (R^q)))
 let rel v y:=pathInside G U (s193 s t b.names v y)
 let A i:=bulkLevel G U t (levelRoots s t b.names) (x i)
 let a:=fcard (PrimIndex m)
 let l:=fcard (LevelIndex m)
 let α:=k55 (PrimIndex m)
 let β:=k55 (LevelIndex m)
 let roots:Fin a ⊕ Fin l→Root p q→Fin (R^q):=k50 (fun _=>g) (fun _=>h)
 (∃ F, RawPrefix G U t (levelRoots s t b.names) (primedRoots s t b.names)
  (fun i=>↑(b.centerBlock i)) rel x F) →
 w∈rawMarkers G U s t b.names (fun j=>↑(b.thin (true,j.val))) x →
 ∃ (u:Fin a→Fin p→Fin (R^q)) (v:Fin l→Fin p→Fin (R^q)),
  (∀ i j, u i j∈b.primBlock (α.symm i)) ∧
  (∀ i, u (α i) t.1=k50 x w i) ∧
  (∀ i, univ.image (fun j=>v (β ⟨i,j⟩) t.1)=A i) ∧
  (∀ i, k50 u v i∈(s102 hp hpq t (roots i)).paths) ∧
  k53 (k54 (k50 u v)) ∧
  (∀ i j k r, k50 u v i j≠roots k r) ∧
  (∀ i, ((s102 hp hpq t (roots i)).E (k50 u v i):Set _)⊆G.edgeSet) ∧
  ∀ i:LevelIndex m, G.Adj (u (α (.inl i.1)) t.1) (v (β i) t.1):=by
 intro U rel A a l α β roots cert marker
 obtain ⟨F,raw⟩:=cert
 let C:=fun i:PrimIndex m=>(b.primBlock i:Set (Fin (R^q)))
 have D:k50 (fun i:Fin m=>(b.centerBlock i.val:Set _))
  (fun j:MarkerIndex m=>(b.thin (true,j.val):Set _))=C:=by
  funext i
  cases i with
  | inl i=> simp [C,Construction.centerBlock,Construction.primBlock]
  | inr j=>rfl
 have I:=u399 hp hpq G U s t b.names g gi gn
  (fun i=>↑(b.centerBlock i)) (fun j=>↑(b.thin (true,j.val))) rel x F raw w marker
 dsimp only at I
 rw [D] at I
 let J:PrimIndex m→Bool × Fin m:=k50 (fun i=>(false,i)) (fun j=>(true,j.val))
 have ke:k53 J:=by
  rintro (i|i) (j|j) e
  · exact k56 k51 (k56 k119 e)
  · exact Bool.noConfusion (k56 k118 e)
  · exact Bool.noConfusion (k56 k118 e)
  · exact k56 k52 (k116 (k56 k119 e))
 have d i:C i=(b.thin (J i):Set _):=by cases i <;> rfl
 have o i v (c:v∈C i):v ∉ k46 b.names:=by
  rw [d] at c
  rintro ⟨j,rfl⟩; exact b.names_out _ j c
 obtain ⟨u,ui,endU,siteU,paidU⟩:=I (fun i j ne=>by
  change k57 (C i) (C j)
  rw [d,d]; exact Finset.disjoint_coe.mpr (b.thin_apart (fun e=>ne (ke e))))
  (fun i c=>o _ _ c (gr ⟨t,rfl⟩))
 have L:RawPrefix G U t (fun j=>h j.val) (primedRoots s t b.names)
  (fun i=>↑(b.centerBlock i)) rel x F:=funext hn ▸ raw
 have K:h t ∉ U:=fun c=>c.1 (hr ⟨t,rfl⟩)
 obtain ⟨v,vi,siteV,B,paidV⟩:=RawPrefix.basePlacements hp hpq h hi K L
 let up i:=u (α.symm i)
 let vp i:=v (β.symm i)
 have B' i:univ.image (fun j=>vp (β ⟨i,j⟩) t.1)=A i:=by
  simpa only [vp,Equiv.symm_apply_apply,funext hn] using B i
 have f i j k r:u i j≠v k r:=by
  intro eq
  have c:=siteU i j
  rw [d] at c
  exact (siteV k r).1.2 (k14 _ (k8.mpr ⟨J i,k2 _,eq ▸ c⟩))
 have H i j:k50 up vp i j ∉ k46 b.names:=by
  cases i with
  | inl i=>exact o _ _ (siteU _ _)
  | inr i=>exact (siteV _ _).1.1
 refine ⟨up,vp,fun i j=> siteU _ _,fun i=>by simpa only [up,Equiv.symm_apply_apply] using endU i,
  B',?_,?_,?_,?_,?_⟩
 · rintro (i|i)
   · exact (paidU (α.symm i)).1
   · exact (paidV (β.symm i)).1
 · rintro ⟨i|i,j⟩ ⟨k|k,r⟩ eq
   · have e:=ui (a₁:=(α.symm i,j)) (a₂:=(α.symm k,r)) eq
     exact Prod.ext (k56 k51 (α.symm.injective (k56 k118 e))) (k56 (fun z:PrimIndex m × Fin p=>z.2) e)
   · exact k115 (f _ _ _ _ eq)
   · exact k115 (f _ _ _ _ eq.symm)
   · have e:=vi (a₁:=(β.symm i,j)) (a₂:=(β.symm k,r)) eq
     exact Prod.ext (k56 k52 (β.symm.injective (k56 k118 e))) (k56 (fun z:LevelIndex m × Fin p=>z.2) e)
 · rintro i j (k|k) r e
   · exact H i j (e ▸ gr ⟨r,rfl⟩)
   · exact H i j (e ▸ hr ⟨r,rfl⟩)
 · rintro (i|i)
   · exact (paidU (α.symm i)).2
   · exact (paidV (β.symm i)).2
 · rintro ⟨i,j⟩
   have c:vp (β ⟨i,j⟩) t.1∈A i:=B' i ▸ k6 _ (k2 j)
   change G.Adj (u (α.symm (α (.inl i))) t.1) _
   rw [Equiv.symm_apply_apply,endU]
   exact (k0.mp c).2
open Finset
abbrev RecordIndex (m:ℕ):=PrimIndex m ⊕ LevelIndex m
def recordComponent {m:ℕ}:RecordIndex m→PrimIndex m :=
 k50 id (fun z=>.inl z.1)
noncomputable def recordLevel (m i:ℕ):FSet (RecordIndex m) :=
 if h:i< m then univ.image (fun j:Fin (zd i)=>k52 (⟨⟨i,h⟩,j⟩:LevelIndex m)) else ∅
noncomputable def relationQueries (m:ℕ):FSet (RecordIndex m × RecordIndex m) :=
 (range (m-1)).biUnion (fun i=>recordLevel m (i+1) ×ˢ recordLevel m i) ∪
  ((univ.image (fun i:Fin m=>(k51 (k51 i):RecordIndex m))) ×ˢ
   (univ.image (fun j:MarkerIndex m=>(k51 (k52 j):RecordIndex m))))
noncomputable def crossingQueries (m:ℕ):=(univ:FSet (Fin m)).disjSum (relationQueries m)
theorem crossingQueries_card {m:ℕ} (hm:2≤ m):(crossingQueries m).card≤3*zd (m-1)^2:=by
 have c:(relationQueries m).card≤2*zd (m-1)^2:=by
  apply s29 hm
  · exact k11.trans (by simp)
  · refine k11.trans ?_
    simp only [k10]
    simpa using Fintype.card_le_of_injective (fun j:MarkerIndex m=>j.val) Subtype.val_injective
  · intro i hi
    rw [recordLevel,dif_pos hi,k18 _ (fun j k eq=>by simpa using eq)]
    simp
 have md:=u78 m hm
 have d2:zd (m-1)≤zd (m-1)^2:=lePow (by decide) _
 simp only [crossingQueries,card_disjSum,k10,k92]
 omega
theorem relationQueries_apart {m:ℕ} {ij:RecordIndex m × RecordIndex m} (mem:ij∈relationQueries m) :
 recordComponent ij.1≠recordComponent ij.2:=by
 rcases k16.mp mem with a | b
 · obtain ⟨i,hi,h⟩:=k8.mp a
   obtain ⟨left,right⟩:=k13.mp h
   have lt:=k9.mp hi
   rw [recordLevel,dif_pos (show i+1< m by omega)] at left
   rw [recordLevel,dif_pos (show i< m by omega)] at right
   obtain ⟨u,_,e⟩:=k1.mp left
   obtain ⟨v,_,f⟩:=k1.mp right
   rw [← e,← f]
   simp [recordComponent]
 · obtain ⟨left,right⟩:=k13.mp b
   obtain ⟨u,_,e⟩:=k1.mp left
   obtain ⟨v,_,f⟩:=k1.mp right
   rw [← e,← f]
   simp [recordComponent]
open Finset MeasureTheory
theorem u424 {m q:ℕ} (hm:2≤ m) :
 (q-1)*fcard (PrimIndex m)+q*fcard (LevelIndex m)≤4*q*zd (m-1):=by
 let D:=zd (m-1)
 have md:=u78 m hm
 have a:fcard (MarkerIndex m)≤ m:=by
  simpa using Fintype.card_le_of_injective (fun j:MarkerIndex m=>j.val) Subtype.val_injective
 have b:fcard (PrimIndex m)≤2*D:=by
  simp only [PrimIndex,Fintype.card_sum,k92]; dsimp [D]; omega
 have c:fcard (LevelIndex m)≤2*D:=by
  simp only [LevelIndex,Fintype.card_sigma,k92,Fin.sum_univ_eq_sum_range]
  rw [show m=m-1+1 by omega,sum_range_succ]
  exact (Nat.add_le_add_right (u305 _) _).trans_eq (two_mul _).symm
 exact (k94 (natMul (Nat.sub_le _ _) b) (natMulL q c)).trans_eq (by dsimp [D]; ring)
abbrev RecordSlots (p n m:ℕ):=(Fin (fcard (PrimIndex m))→Fin p→Fin n) ×
 (Fin (fcard (LevelIndex m))→Fin p→Fin n)
noncomputable def readPair {p q n m:ℕ} (t:Root p q) (f:RecordSlots p n m) :
 (Fin m→Fin n) × (MarkerIndex m→Fin n) :=
 (fun i=>f.1 (k55 (PrimIndex m) (.inl i)) t.1,
  fun j=>f.1 (k55 (PrimIndex m) (.inr j)) t.1)
theorem count_charged_pairs {p q n m:ℕ} (t:Root p q)
 (C:FSet (Fin m→Fin n)) (lost:(Fin m→Fin n)→FSet (MarkerIndex m→Fin n))
 (spoiled:FSet (RecordSlots p n m))
 (charged:∀ x∈C, ∀ w∈lost x, ∃ f∈spoiled, readPair t f=(x,w)) :
 ∑ x∈C, (lost x).card≤ spoiled.card:=by
 rw [← card_sigma]
 let read (f:RecordSlots p n m):(x:Fin m→Fin n) × (MarkerIndex m→Fin n) :=
  ⟨(readPair t f).1,(readPair t f).2⟩
 apply (k3 (t:=spoiled.image read) ?_).trans k11
 rintro ⟨x,w⟩ h
 obtain ⟨hx,hw⟩:=mem_sigma.mp h
 obtain ⟨f,hf,eq⟩:=charged x hx w hw
 exact k1.mpr ⟨f,hf,by dsimp [read]; rw [eq]⟩
set_option maxHeartbeats 1500000 in
theorem record_crossing_tail {p q:ℕ} (hp:0<p) (hpq:p<q) (cop:p.Coprime q)
 (hα:0<(p:ℝ)/q) (t:Root p q) :
 ∃ M, ∀ m≥M,
 let D:=zd (m-1)
 let R:ℕ:=2^(8*D^10)
 let n:=R^q
 let K:ℕ:=2^(D^6)
 let X:=(R:ℝ)^p/(K:ℝ)^p
 let a:=fcard (PrimIndex m)
 let l:=fcard (LevelIndex m)
 let S:=RecordSlots p n m
 let J:=Fin m ⊕ RecordIndex m × RecordIndex m
 ∀ (root:Fin a ⊕ Fin l→Root p q→Fin n) (parent:Fin l→Fin a)
  (B:Fin a→FSet (Fin n)) (T:FSet (Fin n)) (I:FSet S),
 (∀ i, (B i).card≤n/K)→T.card*K≤2*m*n →
 (∀ f∈I, ∀ i j, f.1 i j∈B i) →
 (∀ f∈I, ∀ i, k50 f.1 f.2 i∈(s102 hp hpq.le t (root i)).paths) →
 (∀ f∈I, k53 (k54 (k50 f.1 f.2))) →
 (∀ f∈I, ∀ i j k r, k50 f.1 f.2 i j≠root k r) →
 ∀ (label:S→J→Root p q→Fin n) (allow:S→J→(Fin p→Fin n)→Prop),
 let old (f:S):=(univ.biUnion (fun i=>(s102 hp hpq.le t (root i)).E (k50 f.1 f.2 i))) ∪
  univ.image (fun k=> s(f.1 (parent k) t.1,f.2 k t.1))
 let path (G:SGraph (Fin n)) (f:S) (j:J) (u:Fin p→Fin n):Prop :=
  (∀ r, G.Adj (u r.1) (label f j r))∧∀ i k:Fin p, k.val=i.val+1→G.Adj (u i) (u k)
 let spoiled (G:SGraph (Fin n)):FSet S:=@Finset.filter S (fun f:S=>(old f:Set _)⊆G.edgeSet ∧
  ∃ j∈crossingQueries m, ∃ u, k53 (k50 (label f j) u) ∧
   (allow f j u∧¬ path (SimpleGraph.fromEdgeSet (old f:Set _)) f j u) ∧
   (∃ z, u z∈T)∧path G f j u) (fun _=>Classical.propDecidable _) I
 (sparseRG n ((p:ℝ)/q) hα).real {G |
  (2:ℝ)⁻¹^(8*D^5)*X^a/8<(spoiled G).card}≤1/1000:=by
 obtain ⟨M,b⟩:=u393 (q:=q) hp
 refine ⟨M+2, fun m hm=>?_⟩
 intro D R n K X a l S J root parent B T I thin fit site legal dis away label allow old path spoiled
 have rp:0<R:=by dsimp [R]; positivity
 have kp:0<(K:ℝ):=by dsimp [K]; positivity
 have xp:0<X:=by dsimp [X]; positivity
 have h:=u374 hp hpq.le rp t root parent B (K:ℝ) kp (fun i=>by
  apply (k147 kp).mpr
  exact_mod_cast ((natMulR K (thin i)).trans (divMulLe n K)))
  I site legal dis away
 let V:=(2:ℝ)⁻¹^(8*D^5)*X^a/8
 let L:=⌊V⌋₊+1
 have x f (hf:f∈I):(old f).card≤4*q*D:=by
  rw [show (old f).card=(q-1)*a+q*l from u370 hp hpq.le t root
   (k50 f.1 f.2) parent (legal f hf) (dis f hf) (away f hf)]
  exact u424 (by omega)
 have y f (hf:f∈I) e (he:e∈old f):¬ e.IsDiag:=by
  rcases k16.mp he with u | v
  · obtain ⟨i,_,mem⟩:=k8.mp u
    exact by
     let v:=k50 f.1 f.2 i
     have C:k53 (k50 (root i) v):=(k0.mp (legal f hf i)).2
     have d:=(k17.mp mem).2
     change e∈(u25 p q (range p)).image (Sym2.map (u161 (root i t) (root i) v)) at d
     rw [← s209 hp hpq.le _ _ _ C] at d
     exact s145 _ _ d
  · obtain ⟨i,_,rfl⟩:=k1.mp v
    rw [Sym2.mk_isDiag_iff]
    intro eq
    have c:=dis f hf (a₁:=(.inl (parent i),t.1)) (a₂:=(.inr i,t.1)) eq
    simp at c
 have w:=u394 hp hpq.le cop rp hα I old y (fun _=>crossingQueries m)
  label T (fun f j u=>allow f j u∧¬ path (SimpleGraph.fromEdgeSet (old f:Set _)) f j u)
  (3*D^2) (4*q*D) L (fun _ _=>crossingQueries_card (by omega)) x
  (fun _ _ _ _ _ _ allowed _=>allowed.2)
 let μ:=sparseRG n ((p:ℝ)/q) hα
 let A:={G:SGraph (Fin n) | V<(spoiled G).card}
 have vp:0<V:=by dsimp [V]; positivity
 have:ProbMeas μ:=by dsimp [μ,sparseRG]; infer_instance
 have g:(L:ℝ)*μ.real A≤(∑ f∈I, ((R:ℝ)^p)⁻¹^(old f).card)*
  ((3*D^2:ℕ)*((p:ℝ)*T.card/(R:ℝ)^q+(2*((4*q*D:ℕ):ℝ)+1)^p/R)):=by
  refine (mulLeft (probMono (μ:=μ) ?_ (measFinite _ _)) (castPos L)).trans w
  intro G fail
  refine (show L≤(spoiled G).card from (Nat.floor_lt vp.le).mpr fail).trans (k3 ?_)
  intro f mem
  dsimp only [spoiled,path] at mem
  simp only [k0] at mem ⊢
  exact mem
 have b':=b m (by omega) (3*D^2) (4*q*D) T.card (le_refl _) (le_refl _) fit
 change ((3*D^2:ℕ):ℝ)*((p:ℝ)*T.card/(n:ℝ)+(2*((4*q*D:ℕ):ℝ)+1)^p/R)≤_ at b'
 rw [show (n:ℝ)=(R:ℝ)^q by simp only [n,k27]] at b'
 have o:(L:ℝ)*μ.real A≤V/1000:=g.trans (by
  apply (mul_le_mul h b' (by positivity) (le_of_lt (k66 xp _))).trans_eq
  dsimp [V]; ring)
 apply le_of_mul_le_mul_left (a:=V) _ vp
 have vl:V≤(L:ℝ):=by simpa only [L,Nat.cast_add_one] using (Nat.lt_floor_add_one V).le
 exact (mulRight vl probNonneg).trans
  (o.trans_eq (by ring))
end ShelahSpencerH2.Tower
namespace ShelahSpencerH2
open Finset
def recordPath {p q:ℕ} {V:Type} (G:SGraph V) (d:Root p q→V) (u:Fin p→V) :=
 (∀ r, G.Adj (u r.1) (d r))∧∀ i k:Fin p, k.val=i.val+1→G.Adj (u i) (u k)
theorem changed_relation_witness {p q:ℕ} {V:Type} (G old:SGraph V) (U T:Set V)
 (d:Root p q→V) (yes:pathInside G U d) (no:¬ pathInside G (U \ T) d)
 (unpaid:¬ pathInside old U d) :
 ∃ u, k53 (k50 d u)∧(∀ i, u i∈U)∧(∃ i, u i∈T) ∧
  recordPath G d u∧¬ recordPath old d u:=by
 obtain ⟨u,inj,inside,root,chain⟩:=yes
 refine ⟨u,inj,inside,?_,⟨root,?_⟩,?_⟩
 · by_contra! free
   exact no ⟨u,inj,fun i=>⟨inside i,free i⟩,root,chain⟩
 · intro i k eq
   let j:Fin (p-1):=⟨i.val,by have:=k.isLt; omega⟩
   simpa only [j,← eq] using chain j
 · intro witness
   exact unpaid ⟨u,inj,inside,witness.1,fun i=>witness.2 _ _ rfl⟩
theorem changed_neighbor_witness {p q:ℕ} {V:Type} (G old:SGraph V) (U T:Set V)
 (t:Root p q) (base:s4 t→V) (x z:V) (A:Set V)
 (d:Root p q→V) (inj:k53 d) (last:d t=x) (root:∀ j:s4 t, d j.val=base j)
 (extra:z ∉ A) (bulk:∀ v∈endpointSet G (U \ T) t base, G.Adj x v→v∈A)
 (yes:z∈endpointSet G (U \ {x}) t base) (adj:G.Adj x z)
 (unpaid:¬ (z∈endpointSet old (U \ {x}) t base∧old.Adj z x)) :
 ∃ u, k53 (k50 d u)∧(∀ i, u i∈U \ {x})∧u t.1 ∉ A ∧
  (∃ i, u i∈T)∧recordPath G d u∧¬ recordPath old d u:=by
 obtain ⟨u,out,inside,distinct,off,attach,chain⟩:=yes
 have b (i) (r):u i≠d r:=by
  by_cases eq:r=t
  · subst r; rw [last]; exact (inside i).2
  · rw [root ⟨r,eq⟩]; exact off i _
 have a:k53 (k50 d u):=by
  rintro (i|i) (j|j) h
  · exact k56 k51 (inj h)
  · exact k115 (b j i h.symm)
  · exact k115 (b i j h)
  · exact k56 k52 (distinct h)
 refine ⟨u,a,inside,out ▸ extra,?_,⟨?_,?_⟩,?_⟩
 · by_contra! clean
   exact extra (bulk z ⟨u,out,fun i=>⟨(inside i).1,clean i⟩,distinct,off,attach,chain⟩ adj)
 · intro r
   by_cases eq:r=t
   · subst r; rw [out,last]; exact adj.symm
   · rw [root ⟨r,eq⟩]; exact attach ⟨r,eq⟩
 · intro i k eq
   let j:Fin (p-1):=⟨i.val,by have:=k.isLt; omega⟩
   simpa only [j,← eq] using chain j
 · intro w
   refine unpaid ⟨⟨u,out,inside,distinct,off,fun j=>?_,fun i=>w.2 _ _ rfl⟩,?_⟩
   · rw [← root j]; exact w.1 j.val
   · simpa only [out,last] using w.1 t
end ShelahSpencerH2
namespace ShelahSpencerH2.Tower
open Finset
theorem record_relation_unpaid {p q R m : ℕ} (hp : 0<p) (hpq : p≤q)
 (s t : Root p q) (hs : s.1.val=0) :
 let α := k55 (PrimIndex m)
 let β := k55 (LevelIndex m)
 let index := Equiv.sumCongr α β
 let parent k := α (.inl (β.symm k).1)
 let I := Fin (fcard (PrimIndex m)) ⊕ Fin (fcard (LevelIndex m))
 ∀ (root : I → Root p q → Fin (R^q)) (w : I → Fin p → Fin (R^q)), (∀ i, w i ∈ (s102 hp hpq t (root i)).paths) →
 k53 (k54 w) → (∀ i j k r, w i j ≠ root k r) →
 ∀ U : Set (Fin (R^q)), (∀ i r, root i r ∉ U) → ∀ old : SGraph (Fin (R^q)),
 old.edgeSet ⊆ ↑(univ.biUnion (fun i => (s102 hp hpq t (root i)).E (w i)) ∪
  univ.image (fun k => s(w (.inl (parent k)) t.1,w (.inr k) t.1))) →
 ∀ ij ∈ relationQueries m, ∀ d, d s=w (index ij.1) t.1 → d t=w (index ij.2) t.1 →
  ¬ pathInside old U d := by
 intro α β index parent I root w legal dis away U clean old paid ij h d left right
 have a i : k50 id parent (index i)=α (recordComponent i) := by
  cases i <;> simp [index,parent,recordComponent]
 apply u371 hp hpq s t hs root w parent legal dis away U clean d _ _ left right _ old paid
 rw [a,a]
 exact fun e => relationQueries_apart h (α.injective e)
open Finset
theorem prune_charged_pairs {p q n m:ℕ} (t:Root p q)
 (C:FSet (Fin m→Fin n)) (raw kept:(Fin m→Fin n)→FSet (MarkerIndex m→Fin n))
 (I:FSet (RecordSlots p n m)) (c z:ℝ) (pos:0<z) (hc:c≤C.card)
 (hz:∀ x∈C,z≤(raw x).card) (sub:∀ x∈C,kept x⊆raw x)
 (charge:∀ x∈C,∀ w∈raw x \ kept x,∃ f∈I,readPair t f=(x,w))
 (small:(I.card:ℝ)≤ c*z/8) :
 3*c/4≤(C.filter (fun x=>z/2≤(kept x).card)).card:=by
 apply u372 C raw kept c z pos hc hz sub
 have h:=count_charged_pairs t C (fun x=>raw x \ kept x) I charge
 exact (show (∑ x∈C,((raw x \ kept x).card:ℝ))≤(I.card:ℝ) by exact_mod_cast h).trans small
end ShelahSpencerH2.Tower
noncomputable section
namespace ShelahSpencerH2.Tower
open Finset
open scoped Classical
variable {p q n m : ℕ}

private abbrev primCode (m : ℕ) := Fintype.equivFin (PrimIndex m)
private abbrev levelCode (m : ℕ) := Fintype.equivFin (LevelIndex m)
private abbrev slotCode (m : ℕ) := Equiv.sumCongr (primCode m) (levelCode m)
private abbrev parentSlot (m : ℕ) (k : Fin (fcard (LevelIndex m))) :=
  primCode m (.inl ((levelCode m).symm k).1)
private abbrev endpointOf (t : Root p q) (f : RecordSlots p n m) (i : RecordIndex m) :=
  Sum.elim f.1 f.2 (slotCode m i) t.1

def QueriesPair {V : Type*} (L : Fin m → FSet V) (x : Fin m → V) (w : MarkerIndex m → V)
    (v z : V) : Prop :=
  (∃ i j : Fin m, j.val = i.val+1 ∧ v ∈ L j ∧ z ∈ L i) ∨
    ∃ i j, v = x i ∧ z = w j

theorem lift_query (t : Root p q) (f : RecordSlots p n m) (L : Fin m → FSet (Fin n))
    (x : Fin m → Fin n) (w : MarkerIndex m → Fin n)
    (prim : ∀ i, f.1 (primCode m i) t.1 = Sum.elim x w i)
    (lev : ∀ i, univ.image (fun j => f.2 (levelCode m ⟨i,j⟩) t.1) = L i)
    {v z : Fin n} (h : QueriesPair L x w v z) :
    ∃ ij ∈ relationQueries m, endpointOf t f ij.1 = v ∧ endpointOf t f ij.2 = z := by
  rcases h with ⟨i,j,next,hv,hz⟩ | ⟨i,j,rfl,rfl⟩
  · rw [← lev j] at hv
    rw [← lev i] at hz
    obtain ⟨a,_,rfl⟩ := mem_image.mp hv
    obtain ⟨b,_,rfl⟩ := mem_image.mp hz
    have member (k : Fin m) (u : Fin (zd k.val)) :
        (.inr (⟨k,u⟩ : LevelIndex m) : RecordIndex m) ∈ recordLevel m k.val := by
      rw [recordLevel,dif_pos k.isLt]
      exact mem_image_of_mem _ (mem_univ u)
    refine ⟨(.inr ⟨j,a⟩,.inr ⟨i,b⟩),mem_union_left _ (mem_biUnion.mpr
      ⟨i.val,mem_range.mpr (by have := j.isLt; omega),mem_product.mpr ⟨?_,member i b⟩⟩),rfl,rfl⟩
    rw [← next]
    exact member j a
  · exact ⟨(.inl (.inl i),.inl (.inr j)),mem_union_right _ (mem_product.mpr
      ⟨mem_image_of_mem _ (mem_univ i),mem_image_of_mem _ (mem_univ j)⟩),prim (.inl i),prim (.inr j)⟩

private abbrev recordLabel (s t : Root p q) (a : Fin (fcard (Parameters s t)) → Fin n)
    (h : Root p q → Fin n) (f : RecordSlots p n m) :
    Fin m ⊕ RecordIndex m × RecordIndex m → Root p q → Fin n :=
  Sum.elim (fun i r => if r=t then endpointOf t f (.inl (.inl i)) else h r)
    (fun ij => s193 s t a (endpointOf t f ij.1) (endpointOf t f ij.2))

private abbrev recordEdges {R : ℕ} (hp : 0 < p) (hpq : p ≤ q) (t : Root p q)
    (g h : Root p q → Fin (R^q)) (f : RecordSlots p (R^q) m) :=
  let root : Fin (fcard (PrimIndex m)) ⊕ Fin (fcard (LevelIndex m)) → Root p q → Fin (R^q) :=
    Sum.elim (fun _ => g) (fun _ => h)
  (univ.biUnion (fun i => (s102 hp hpq t (root i)).E (Sum.elim f.1 f.2 i))) ∪
    univ.image (fun k => s(f.1 (parentSlot m k) t.1,f.2 k t.1))

private abbrev exterior {s t : Root p q} {size N : ℕ}
    (b : Construction (m:=m) (n:=n) s t size N) :=
  (Set.range b.names)ᶜ \ ((b.pools false ∪ b.pools true : FSet _) : Set (Fin n))
private abbrev bulkRegion {s t : Root p q} {size N : ℕ}
    (b : Construction (m:=m) (n:=n) s t size N) :=
  (Set.range b.names)ᶜ \ (b.omitted : Set (Fin n))
private theorem bulkRegion_eq {s t : Root p q} {size N : ℕ}
    (b : Construction (m:=m) (n:=n) s t size N) :
    exterior b \ (b.thinRegion : Set (Fin n)) = bulkRegion b := by
  ext z
  simp [exterior,bulkRegion,Construction.omitted,and_assoc,and_comm]

private abbrev rawChain {s t : Root p q} {size N : ℕ}
    (b : Construction (m:=m) (n:=n) s t size N) (G : SGraph (Fin n)) (x : Fin m → Fin n) :=
  ∃ F, RawPrefix G (bulkRegion b) t (levelRoots s t b.names) (primedRoots s t b.names)
    (fun i => ↑(b.centerBlock i)) (fun v z => pathInside G (bulkRegion b) (s193 s t b.names v z)) x F
private abbrev markerFamily {s t : Root p q} {size N : ℕ}
    (b : Construction (m:=m) (n:=n) s t size N) (G : SGraph (Fin n)) (x : Fin m → Fin n) :=
  rawMarkers G (bulkRegion b) s t b.names (fun j => ↑(b.thin (true,j.val))) x
private abbrev levelsOf {s t : Root p q} {size N : ℕ}
    (b : Construction (m:=m) (n:=n) s t size N) (G : SGraph (Fin n)) (x : Fin m → Fin n)
    (i : Fin m) := bulkLevel G (bulkRegion b) t (levelRoots s t b.names) (x i)

def ExteriorFailure {s t : Root p q} {size N : ℕ}
    (b : Construction (m:=m) (n:=n) s t size N) (G : SGraph (Fin n))
    (x : Fin m → Fin n) (w : MarkerIndex m → Fin n) : Prop :=
  (∃ i z, z ∈ endpointSet G (exterior b \ {x i}) t (levelRoots s t b.names) ∧
    G.Adj (x i) z ∧ z ∉ levelsOf b G x i) ∨
  ∃ v z, QueriesPair (levelsOf b G x) x w v z ∧
    pathInside G (exterior b) (s193 s t b.names v z) ∧
    ¬ pathInside G (bulkRegion b) (s193 s t b.names v z)

private abbrev recordSites {R size N : ℕ} {s t : Root p q} (hp : 0 < p) (hpq : p ≤ q)
    (b : Construction (m:=m) (n:=R^q) s t size N) (g h : Root p q → Fin (R^q)) :=
  let root : Fin (fcard (PrimIndex m)) ⊕ Fin (fcard (LevelIndex m)) → Root p q → Fin (R^q) :=
    Sum.elim (fun _ => g) (fun _ => h)
  univ.filter (fun f : RecordSlots p (R^q) m =>
    (∀ i j, f.1 i j ∈ b.primBlock ((primCode m).symm i)) ∧
    (∀ i, Sum.elim f.1 f.2 i ∈ (s102 hp hpq t (root i)).paths) ∧
    Injective (Function.uncurry (Sum.elim f.1 f.2)) ∧
    ∀ i j k r, Sum.elim f.1 f.2 i j ≠ root k r)

private abbrev spoiledSites {R size N : ℕ} {s t : Root p q} (hp : 0 < p) (hpq : p ≤ q)
    (b : Construction (m:=m) (n:=R^q) s t size N) (g h : Root p q → Fin (R^q)) (G : SGraph (Fin (R^q))) :=
  @Finset.filter _ (fun f : RecordSlots p (R^q) m =>
    let paid := recordEdges hp hpq t g h f
    (paid : Set _) ⊆ G.edgeSet ∧ ∃ j ∈ crossingQueries m, ∃ u,
      Injective (Sum.elim (recordLabel s t b.names h f j) u) ∧
      (True ∧ ¬ recordPath (SimpleGraph.fromEdgeSet (paid : Set _)) (recordLabel s t b.names h f j) u) ∧
      (∃ k, u k ∈ b.thinRegion) ∧ recordPath G (recordLabel s t b.names h f j) u) (fun _ => Classical.propDecidable _) (recordSites hp hpq b g h)

set_option maxHeartbeats 1400000 in
theorem Construction.charge_exterior_failure {R size N : ℕ} {s t : Root p q}
    (hp : 0 < p) (hpq : p ≤ q) (hs : s.1.val = 0) (diff : s ≠ t)
    (b : Construction (m:=m) (n:=R^q) s t size N) (g h : Root p q → Fin (R^q))
    (gi : Injective g) (hi : Injective h) (gr : Set.range g ⊆ Set.range b.names)
    (hr : Set.range h ⊆ Set.range b.names) (other : ∀ r, g r ≠ levelRoots s t b.names ⟨s,diff⟩)
    (gn : ∀ j : s4 t, g j.val = primedRoots s t b.names j)
    (hn : ∀ j : s4 t, h j.val = levelRoots s t b.names j)
    (G : SGraph (Fin (R^q))) (x : Fin m → Fin (R^q)) (w : MarkerIndex m → Fin (R^q))
    (raw : rawChain b G x) (marker : w ∈ markerFamily b G x) (bad : ExteriorFailure b G x w) :
    ∃ f ∈ spoiledSites hp hpq b g h G, readPair t f = (x,w) := by
  obtain ⟨u,v,site,ends,lev,legal,dis,away,edges,joins⟩ :=
    b.joint_placement hp hpq s t g h gi hi gr hr gn hn G x w raw marker
  let f : RecordSlots p (R^q) m := (u,v)
  let I := Fin (fcard (PrimIndex m)) ⊕ Fin (fcard (LevelIndex m))
  let root : I → Root p q → Fin (R^q) := Sum.elim (fun _ => g) (fun _ => h)
  let slots : I → Fin p → Fin (R^q) := Sum.elim u v
  let paid := recordEdges hp hpq t g h f
  let old : SGraph (Fin (R^q)) := SimpleGraph.fromEdgeSet (paid : Set (Sym2 (Fin (R^q))))
  have sub : old.edgeSet ⊆ (paid : Set _) := by
    rw [SimpleGraph.edgeSet_fromEdgeSet]; exact Set.sdiff_subset
  have clean (i : I) r : root i r ∉ exterior b := by
    cases i with
    | inl i => exact fun z => z.1 (gr ⟨r,rfl⟩)
    | inr i => exact fun z => z.1 (hr ⟨r,rfl⟩)
  have recovered : readPair t f = (x,w) :=
    Prod.ext (funext (fun i => ends (.inl i))) (funext (fun j => ends (.inr j)))
  refine ⟨f,(@Finset.mem_filter _ _ (fun _ => Classical.propDecidable _) _ _).mpr ⟨mem_filter.mpr ⟨mem_univ _,site,legal,dis,away⟩,?_,?_⟩,recovered⟩
  · intro e he
    rcases mem_union.mp he with e | e
    · obtain ⟨i,_,mem⟩ := mem_biUnion.mp e
      exact edges i mem
    · obtain ⟨k,_,rfl⟩ := mem_image.mp e
      change G.Adj (u (parentSlot m k) t.1) (v k t.1)
      have edge := joins ((levelCode m).symm k)
      rw [show Fintype.equivFin (LevelIndex m) ((levelCode m).symm k) = k from Equiv.apply_symm_apply _ _] at edge
      exact edge
  · rcases bad with ⟨i,z,yes,adj,extra⟩ | ⟨a,c,query,yes,no⟩
    · let k := primCode m (.inl i)
      have center : u k t.1 = x i := ends (.inl i)
      let d := recordLabel s t b.names h f (.inl i)
      have last : d t = x i := by change (if t=t then u k t.1 else h t) = x i; rw [if_pos rfl]; exact center
      have off (j : s4 t) : d j.val = levelRoots s t b.names j := by
        simpa [d,recordLabel,j.property] using hn j
      have centerAway (r) : x i ≠ h r := by
        rw [← center]
        obtain ⟨a,eq⟩ := hr ⟨r,rfl⟩
        have mem : u k t.1 ∈ b.thin (false,i) := by
          simpa [k,Construction.primBlock] using site k t.1
        exact fun e => b.names_out (false,i) a ((e.trans eq.symm) ▸ mem)
      have dinj : Injective d := by
        intro r a eq
        change (if r=t then u k t.1 else h r) = (if a=t then u k t.1 else h a) at eq
        split_ifs at eq with rEq aEq aEq
        · exact rEq.trans aEq.symm
        · exact False.elim (centerAway _ (center ▸ eq))
        · exact False.elim (centerAway _ (center ▸ eq.symm))
        · exact hi eq
      have rootsAway k' j : slots k' j ≠ levelRoots s t b.names ⟨s,diff⟩ := by
        rw [← hn ⟨s,diff⟩]
        let ix : LevelIndex m := ⟨i,⟨0,zd_pos i.val⟩⟩
        exact away k' j (.inr (levelCode m ix)) s
      have unpaid := separated_paid_extra hp hpq s t diff hs root slots (parentSlot m)
        legal dis away k (levelRoots s t b.names) other rootsAway (exterior b \ {x i})
        (fun a r z => clean a r z.1) (fun z => z.2 (by exact center))
        (levelsOf b G x i : Set _) (by
          intro a pa
          let ix := (levelCode m).symm a
          have ki : ix.1 = i := Sum.inl.inj ((primCode m).injective pa)
          have entry : v a t.1 ∈ levelsOf b G x ix.1 := by
            have lv : univ.image (fun z => v (levelCode m ⟨ix.1,z⟩) t.1) = levelsOf b G x ix.1 := lev ix.1
            rw [← lv]
            apply mem_image.mpr
            exact ⟨ix.2,mem_univ _,by simp [ix]⟩
          exact ki ▸ entry) old sub z extra
      obtain ⟨W,wi,_,_,hit,path,un⟩ := changed_neighbor_witness G old (exterior b) (b.thinRegion:Set _)
        t (levelRoots s t b.names) (x i) z (levelsOf b G x i:Set _) d dinj last off extra
        (by rw [bulkRegion_eq]; intro y hy a; exact mem_filter.mpr ⟨Set.mem_toFinset.mpr hy,a⟩)
        yes adj (by intro a; exact unpaid ⟨a.1,(center.symm ▸ a.2 : old.Adj z (u k t.1))⟩)
      exact ⟨.inl i,inl_mem_disjSum.mpr (mem_univ _),W,wi,⟨trivial,un⟩,hit,path⟩
    · obtain ⟨ij,mem,left,right⟩ := lift_query t f (levelsOf b G x) x w ends lev query
      let d := recordLabel s t b.names h f (.inr ij)
      have deq : d = s193 s t b.names a c := by
        change s193 s t b.names _ _ = _
        rw [left,right]
      have unpaid := record_relation_unpaid (m:=m) hp hpq s t hs root slots legal dis away
        (exterior b) clean old sub ij mem d (by simp only [d,Sum.elim_inr,s193]; rfl)
        (by simp only [d,Sum.elim_inr,s193,dif_neg diff.symm]; rfl)
      obtain ⟨W,wi,_,hit,path,un⟩ := changed_relation_witness G old (exterior b) (b.thinRegion:Set _)
        d (deq ▸ yes) (by rw [bulkRegion_eq,deq]; exact no) unpaid
      exact ⟨.inr ij,inr_mem_disjSum.mpr mem,W,wi,⟨trivial,un⟩,hit,path⟩

private abbrev retainedMarkers {s t : Root p q} {size N : ℕ}
    (b : Construction (m:=m) (n:=n) s t size N) (G : SGraph (Fin n)) (x : Fin m → Fin n) :=
  (markerFamily b G x).filter (fun w => ¬ ExteriorFailure b G x w)

set_option maxHeartbeats 2000000 in
theorem exterior_abundance (hp : 0 < p) (hpq : p < q) (cop : p.Coprime q)
    (hα : 0 < (p:ℝ)/q) (s t : Root p q) (hs : s.1.val = 0) (ht : t.1.val = p-1) (ne : t ≠ s) :
    ∃ M, ∀ m ≥ M,
    let D := zd (m-1)
    let R : ℕ := 2^(8*D^10)
    let n := R^q
    let K : ℕ := 2^(D^6)
    let N : ℕ := 2^(3*p*D^7)
    let X := (R:ℝ)^p/(K:ℝ)^p
    let C := (2:ℝ)⁻¹^(4*D^5)*X^m
    let Z := (2:ℝ)⁻¹^(4*D^5)*X^(fcard (MarkerIndex m))
    ∃ b : Construction (n:=n) (m:=m) s t (n/K) N,
    (sparseRG n ((p:ℝ)/q) hα).real {G |
      (((univ.filter (rawChain b G)).filter (fun x => Z/2 ≤ (retainedMarkers b G x).card)).card:ℝ)
        < 3*C/4} ≤ 1/100 + 1/1000 := by
  obtain ⟨M,bulk⟩ := bulk_construction hp hpq cop hα s t hs ht ne
  obtain ⟨M',tail⟩ := record_crossing_tail hp hpq cop hα t
  refine ⟨M+M',fun m hm => ?_⟩
  intro D R n K N X C Z
  obtain ⟨b,thin,raw⟩ := bulk m (by omega)
  refine ⟨b,?_⟩
  obtain ⟨g,gi,gr,other,gn⟩ := primed_extension s t b.names b.injective
  obtain ⟨h,hi,hr,hn⟩ := s85 s t b.names b.injective
  let root : Fin (fcard (PrimIndex m)) ⊕ Fin (fcard (LevelIndex m)) → Root p q → Fin n :=
    Sum.elim (fun _ => g) (fun _ => h)
  let I := recordSites hp hpq.le b g h
  have cut := tail m (by omega) root (parentSlot m)
    (fun i => b.primBlock ((primCode m).symm i)) b.thinRegion I
    (fun i => by cases (primCode m).symm i <;> exact (b.thin_size _).le) thin
    (fun f hf => (mem_filter.mp hf).2.1) (fun f hf => (mem_filter.mp hf).2.2.1)
    (fun f hf => (mem_filter.mp hf).2.2.2.1) (fun f hf => (mem_filter.mp hf).2.2.2.2)
    (recordLabel s t b.names h) (fun _ _ _ => True)
  let μ := sparseRG n ((p:ℝ)/q) hα
  let err := {G | ((univ.filter (rawChain b G)).card:ℝ) < C ∨
      ∃ x, rawChain b G x ∧ ((markerFamily b G x).card:ℝ) < Z}
  let excess :=  {G | (2:ℝ)⁻¹^(8*D^5)*X^(fcard (PrimIndex m))/8 <
    ((spoiledSites hp hpq.le b g h G).card:ℝ)}
  have rawBound : μ.real err ≤ 1/100 := raw
  have lossBound : μ.real excess ≤ 1/1000 := cut
  have prob : ProbMeas μ := by dsimp [μ,sparseRG]; infer_instance
  refine (probMono (μ:=μ) (s₂:=err∪excess) ?_ (measFinite _ _)).trans
    ((probUnion _ _).trans (add_le_add rawBound lossBound))
  intro G low
  by_contra neither
  have enough : ¬ G ∈ err := fun h => neither (Or.inl h)
  have few : ¬ G ∈ excess := fun h => neither (Or.inr h)
  let chains := univ.filter (rawChain b G)
  have posR : 0 < (R:ℝ) := by dsimp [R]; positivity
  have posK : 0 < (K:ℝ) := by dsimp [K]; positivity
  have pos : 0 < Z := by dsimp [Z,X]; positivity
  have scaleEq : (2:ℝ)⁻¹^(8*D^5)*X^(fcard (PrimIndex m)) = C*Z := by
    rw [show 8*D^5=4*D^5+4*D^5 by omega,pow_add]
    simp only [PrimIndex,Fintype.card_sum,Fintype.card_fin,pow_add,C,Z]
    ring
  apply (not_lt_of_ge (prune_charged_pairs t chains (markerFamily b G) (retainedMarkers b G)
    (spoiledSites hp hpq.le b g h G) C Z pos
    (le_of_not_gt (fun fail => enough (Or.inl fail)))
    (fun x hx => le_of_not_gt (fun fail => enough (Or.inr ⟨x,(mem_filter.mp hx).2,fail⟩)))
    (fun x _ => filter_subset _ _) ?_ ?_)) low
  · intro x hx w hw
    obtain ⟨marker,no⟩ := mem_sdiff.mp hw
    have bad : ExteriorFailure b G x w := by
      by_contra ok
      exact no (mem_filter.mpr ⟨marker,ok⟩)
    exact b.charge_exterior_failure hp hpq.le hs ne.symm g h gi hi gr hr (fun r => other r _) gn hn G x w
      (mem_filter.mp hx).2 marker bad
  · rw [← scaleEq]
    exact le_of_not_gt few

private abbrev poolSlot (s t : Root p q) (i : Bool) :=
  Fintype.equivFin (Parameters s t) (.inr (.inr (.inr i)))

theorem Construction.rebind_pools {s t : Root p q} {size N : ℕ}
    (b : Construction (m:=m) (n:=n) s t size N) (pick : Bool → Fin n)
    (mem : ∀ i, pick i ∈ b.pools i) :
    ∃ a : Fin (fcard (Parameters s t)) → Fin n, Injective a ∧
      (∀ i, poolName s t a i = pick i) ∧
      (∀ j, (∀ i, j ≠ poolSlot s t i) → a j = b.names j) ∧
      (Set.range a)ᶜ \ ((b.pools false ∪ b.pools true : FSet _) : Set _) = exterior b := by
  let idx := poolSlot s t
  let d := poolName s t b.names
  let π (i : Bool) := Equiv.swap (d i) (pick i)
  let a j := π true (π false (b.names j))
  have pin i : d i ∈ b.pools i := (b.pool_names _ i).mpr rfl
  have fixed {v : Fin n} i (h : v ∉ b.pools i) : π i v = v :=
    Equiv.swap_apply_of_ne_of_ne (fun e => h (e ▸ pin i)) (fun e => h (e ▸ mem i))
  have away j (h : ∀ i, j ≠ idx i) : a j = b.names j := by
    have outside i : b.names j ∉ b.pools i := fun z => h i ((b.pool_names _ _).mp z)
    dsimp only [a]
    rw [fixed false (outside _),fixed true (outside _)]
  have selected i : a (idx i) = pick i := by
    cases i with
    | false =>
      change π true (Equiv.swap (d false) (pick false) (d false)) = pick false
      rw [Equiv.swap_apply_left]
      exact fixed true (fun hit => disjoint_left.mp b.pools_apart (mem false) hit)
    | true =>
      change π true (π false (d true)) = pick true
      rw [fixed false (fun hit => disjoint_left.mp b.pools_apart hit (pin true))]
      exact Equiv.swap_apply_left _ _
  refine ⟨a,(π true).injective.comp ((π false).injective.comp b.injective),selected,away,?_⟩
  ext z
  change (z ∉ Set.range a ∧ z ∉ b.pools false ∪ b.pools true) ↔
    (z ∉ Set.range b.names ∧ z ∉ b.pools false ∪ b.pools true)
  have slotMem i : pick i ∈ b.pools false ∪ b.pools true := by
    cases i with
    | false => exact mem_union_left _ (mem false)
    | true => exact mem_union_right _ (mem true)
  have oldMem i : b.names (idx i) ∈ b.pools false ∪ b.pools true := by
    cases i with
    | false => exact mem_union_left _ (pin false)
    | true => exact mem_union_right _ (pin true)
  constructor
  · rintro ⟨fresh,out⟩
    refine ⟨?_,out⟩
    rintro ⟨j,rfl⟩
    by_cases hs : ∃ i, j = idx i
    · obtain ⟨i,rfl⟩ := hs
      exact out (oldMem i)
    · exact fresh ⟨j,away j (by simpa using hs)⟩
  · rintro ⟨fresh,out⟩
    refine ⟨?_,out⟩
    rintro ⟨j,rfl⟩
    by_cases hs : ∃ i, j = idx i
    · obtain ⟨i,rfl⟩ := hs
      exact out ((selected i).symm ▸ slotMem i)
    · exact fresh ⟨j,(away j (by simpa using hs)).symm⟩

theorem rebind_roots {s t : Root p q} (a b : Fin (fcard (Parameters s t)) → Fin n)
    (keep : ∀ j, (∀ i, j ≠ poolSlot s t i) → a j = b j) :
    levelRoots s t a = levelRoots s t b ∧ primedRoots s t a = primedRoots s t b ∧
    ∀ v z, s193 s t a v z = s193 s t b v z := by
  have static (j : Parameters s t) (ne : ∀ i, j ≠ .inr (.inr (.inr i))) :
      a (Fintype.equivFin _ j) = b (Fintype.equivFin _ j) :=
    keep _ (fun i eq => ne i ((Fintype.equivFin _).injective eq))
  refine ⟨funext (fun j => static (.inl j) (by simp)),
    funext (fun j => static (.inr (.inl j)) (by simp)),?_⟩
  intro v z
  funext r
  dsimp only [s193]
  split_ifs <;> first | rfl | exact static _ (by simp)

theorem RawPrefix.traces {r : ℕ} {G : SGraph (Fin n)} {U : Set (Fin n)} {t : Root p q}
    {base primed : s4 t → Fin n} {blocks : ℕ → Set (Fin n)} {rel : Fin n → Fin n → Prop}
    {x : Fin r → Fin n} {F : FSet (Fin n)} (raw : RawPrefix G U t base primed blocks rel x F) :
    let A := bulkLevel G U t base
    ∀ i (lt : i+1 < r) (S : FSet (Fin n)), S ⊆ A (x ⟨i,by omega⟩) →
      ∃! v, v ∈ A (x ⟨i+1,lt⟩) ∧ ∀ z ∈ A (x ⟨i,by omega⟩), rel v z ↔ z ∈ S := by
  intro A
  induction raw with
  | nil => intro i h; omega
  | @snoc r x F y prev _ hits _ _ _ ih =>
    intro i lt S sub
    by_cases top : i+1 = r
    · subst r
      have E : (⟨i+1,lt⟩ : Fin (i+1+1)) = Fin.last (i+1) := rfl
      have P : (⟨i,by omega⟩ : Fin (i+1+1)) = (Fin.last i).castSucc := rfl
      rw [P,Fin.snoc_castSucc] at sub
      rw [P,E,Fin.snoc_last,Fin.snoc_castSucc]
      let B := A (x (Fin.last i))
      let label v := B.filter (rel v)
      have inj : Set.InjOn label (A y : Set _) := (mem_filter.mp hits).2.1
      have image : (A y).image label = B.powerset := (mem_filter.mp hits).2.2.1
      have classify v : label v = S ↔ ∀ z ∈ B, rel v z ↔ z ∈ S := by
        constructor
        · intro e z hz
          rw [← e,mem_filter,and_iff_right hz]
        · intro h
          ext z
          exact ⟨fun h' => (h z (mem_filter.mp h').1).mp (mem_filter.mp h').2,
            fun hz => mem_filter.mpr ⟨sub hz,(h z (sub hz)).mpr hz⟩⟩
      obtain ⟨v,hv,eq⟩ := mem_image.mp (image.symm ▸ mem_powerset.mpr sub : S ∈ (A y).image label)
      exact ⟨v,⟨hv,(classify _).mp eq⟩,fun z hz => inj hz.1 hv (((classify _).mpr hz.2).trans eq.symm)⟩
    · have lt' : i+1 < r := by omega
      have E : (⟨i+1,lt⟩ : Fin (r+1)) = (⟨i+1,lt'⟩ : Fin r).castSucc := rfl
      have P : (⟨i,by omega⟩ : Fin (r+1)) = (⟨i,by omega⟩ : Fin r).castSucc := rfl
      rw [P,Fin.snoc_castSucc] at sub
      rw [P,E,Fin.snoc_castSucc,Fin.snoc_castSucc]
      exact ih i lt' S sub

section
variable {s t : Root p q} {size N : ℕ}
variable (b : Construction (m:=m) (n:=n) s t size N)

private abbrev pools := b.pools false ∪ b.pools true
private abbrev Agree (G H : SGraph (Fin n)) := ∀ i ∉ pools b, ∀ j ∉ pools b, G.Adj i j ↔ H.Adj i j

private theorem agree_replace {G H : SGraph (Fin n)} (same : Agree b G H) (J : SGraph (Fin n)) :
    Agree b G J ↔ Agree b H J :=
  ⟨fun h i hi j hj => (same i hi j hj).symm.trans (h i hi j hj),
   fun h i hi j hj => (same i hi j hj).trans (h i hi j hj)⟩

private abbrev baseSet (G : SGraph (Fin n)) :=
  (endpointSet G (exterior b) t (primedRoots s t b.names)).toFinset
private abbrev chainsOn (Z : ℝ) (G : SGraph (Fin n)) :=
  univ.filter (fun x => ∃ H, Agree b G H ∧ rawChain b H x ∧ Z/2 ≤ (retainedMarkers b H x).card)
private abbrev marksOn (G : SGraph (Fin n)) (x : Fin m → Fin n) :=
  univ.filter (fun w => ∃ H, Agree b G H ∧ rawChain b H x ∧ w ∈ retainedMarkers b H x)
private abbrev rowOf {ι : Type*} [Fintype ι] (x : ι → Fin n) := univ.image x
private abbrev centerRows (Z : ℝ) (G : SGraph (Fin n)) := (chainsOn b Z G).image rowOf
private abbrev markerRows (Z : ℝ) (G : SGraph (Fin n)) (row : FSet (Fin n)) :=
  ((chainsOn b Z G).filter (fun x => rowOf x = row)).biUnion (fun x => (marksOn b G x).image rowOf)

private theorem primed_out (r : s4 t) : primedRoots s t b.names r ∉ pools b := by
  intro h
  rcases mem_union.mp h with h | h <;>
    have eq := (Fintype.equivFin (Parameters s t)).injective ((b.pool_names _ _).mp h) <;>
    simp at eq

private theorem rows_seen (Z : ℝ) {G H : SGraph (Fin n)} (same : Agree b G H) :
    baseSet b G = baseSet b H ∧ centerRows b Z G = centerRows b Z H ∧
      markerRows b Z G = markerRows b Z H := by
  have c : chainsOn b Z G = chainsOn b Z H := by
    apply filter_congr
    intro x _
    exact exists_congr (fun J => and_congr_left' (agree_replace b same J))
  have w x : marksOn b G x = marksOn b H x := by
    apply filter_congr
    intro v _
    exact exists_congr (fun J => and_congr_left' (agree_replace b same J))
  refine ⟨congrArg (fun T : Set (Fin n) => T.toFinset) (s55 G H (Set.range b.names)ᶜ (pools b : Set _) t _ (primed_out b) same),
    congrArg (fun xs : FSet (Fin m → Fin n) => xs.image rowOf) c,?_⟩
  funext row
  dsimp only [markerRows]
  rw [c]
  exact biUnion_congr rfl (fun x _ => congrArg (fun vs => vs.image rowOf) (w x))

private theorem endpoint_in {U : Set (Fin n)} {G : SGraph (Fin n)} {root : s4 t → Fin n}
    {v : Fin n} (h : v ∈ endpointSet G U t root) : v ∈ U := by
  obtain ⟨u,eq,inside,_⟩ := h
  exact eq ▸ inside t.1

private theorem thin_inside (i : Bool × Fin m) :
    (b.thin i : Set (Fin n)) ⊆ exterior b := by
  intro v hv
  refine ⟨?_,?_⟩
  · rintro ⟨j,rfl⟩
    exact b.names_out i j hv
  · intro h
    exact (mem_union.mp h).elim (Finset.disjoint_left.mp (b.apart i false) hv)
      (Finset.disjoint_left.mp (b.apart i true) hv)

private theorem centerSite {H : SGraph (Fin n)} {x : Fin m → Fin n} (raw : rawChain b H x) (i : Fin m) :
    x i ∈ endpointSet H (b.thin (false,i) : Set _) t (primedRoots s t b.names) := by
  obtain ⟨F,h⟩ := raw
  simpa [Construction.centerBlock,i.isLt] using h.center_mem i

private theorem markSite {H : SGraph (Fin n)} {x : Fin m → Fin n} {w : MarkerIndex m → Fin n}
    (mem : w ∈ retainedMarkers b H x) (j : MarkerIndex m) :
    w j ∈ endpointSet H (b.thin (true,j.val) : Set _) t (primedRoots s t b.names) :=
  Set.mem_toFinset.mp (mem_filter.mp (Fintype.mem_piFinset.mp (mem_filter.mp mem).1 j)).1

private theorem row_count {ι : Type*} [Fintype ι] {F : FSet (ι → Fin n)} (tag : ι → Bool × Fin m)
    (inj : Injective tag) (legal : ∀ x ∈ F, ∀ i, x i ∈ b.thin (tag i)) :
    (F.image rowOf).card = F.card :=
  u377 (fun i => b.thin (tag i)) (fun _ _ ne => b.thin_apart (fun e => ne (inj e))) F legal

private theorem row_size {ι : Type*} [Fintype ι] (tag : ι → Bool × Fin m) (inj : Injective tag)
    (x : ι → Fin n) (legal : ∀ i, x i ∈ b.thin (tag i)) : (rowOf x).card = fcard ι := by
  rw [rowOf,card_image_of_injective _ ?_,card_univ]
  intro i j eq
  by_contra ne
  exact disjoint_left.mp (b.thin_apart (fun e => ne (inj e))) (legal i) (eq.symm ▸ legal j)

theorem exterior_rows (Z : ℝ) (G : SGraph (Fin n)) :
    centerRows b Z G ⊆ (baseSet b G).powersetCard m ∧
    (centerRows b Z G).card = (chainsOn b Z G).card ∧
    ∀ row ∈ centerRows b Z G, markerRows b Z G row ⊆ (baseSet b G).powersetCard (fcard (MarkerIndex m)) ∧
      Z/2 ≤ (markerRows b Z G row).card := by
  let c (i : Fin m) := (false,i)
  let w (j : MarkerIndex m) := (true,j.val)
  have ci : Injective c := fun _ _ e => congrArg Prod.snd e
  have wi : Injective w := fun _ _ e => Subtype.ext (congrArg Prod.snd e)
  have csite x (hx : x ∈ chainsOn b Z G) i : x i ∈ b.thin (c i) := by
    obtain ⟨_,_,raw,_⟩ := (mem_filter.mp hx).2
    exact endpoint_in (centerSite b raw i)
  have wsite x v (hv : v ∈ marksOn b G x) j : v j ∈ b.thin (w j) := by
    obtain ⟨_,_,_,hit⟩ := (mem_filter.mp hv).2
    exact endpoint_in (markSite b hit j)
  have transfer {H : SGraph (Fin n)} (same : Agree b G H) {k z}
      (e : z ∈ endpointSet H (b.thin k : Set _) t (primedRoots s t b.names)) : z ∈ baseSet b G := by
    rw [(rows_seen b Z same).1]
    exact Set.mem_toFinset.mpr (s56 H (thin_inside b k) _ _ e)
  refine ⟨?_,row_count b c ci csite,?_⟩
  · intro row hrow
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hrow
    obtain ⟨H,same,raw,_⟩ := (mem_filter.mp hx).2
    refine mem_powersetCard.mpr ⟨?_,(row_size b c ci x (csite x hx)).trans (Fintype.card_fin m)⟩
    rintro z hz
    obtain ⟨i,_,rfl⟩ := mem_image.mp hz
    exact transfer same (centerSite b raw i)
  · intro row hr
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hr
    refine ⟨?_,?_⟩
    · intro M hM
      obtain ⟨u,_,hit⟩ := mem_biUnion.mp hM
      obtain ⟨v,hv,rfl⟩ := mem_image.mp hit
      obtain ⟨H,same,_,marker⟩ := (mem_filter.mp hv).2
      refine mem_powersetCard.mpr ⟨?_,row_size b w wi v (wsite u v hv)⟩
      intro z hz
      obtain ⟨j,_,rfl⟩ := mem_image.mp hz
      exact transfer same (markSite b marker j)
    · obtain ⟨H,same,raw,low⟩ := (mem_filter.mp hx).2
      have sub : retainedMarkers b H x ⊆ marksOn b G x := fun _ mem =>
        mem_filter.mpr ⟨mem_univ _,H,same,raw,mem⟩
      have incl : (marksOn b G x).image rowOf ⊆ markerRows b Z G (rowOf x) :=
        fun _ hv => mem_biUnion.mpr ⟨x,mem_filter.mpr ⟨hx,rfl⟩,hv⟩
      apply low.trans
      exact_mod_cast (card_le_card sub).trans ((row_count b w wi (wsite x)).ge.trans (card_le_card incl))
end

private abbrev Hit {s t : Root p q} {size N : ℕ} (b : Construction (m:=m) (n:=n) s t size N)
    (Z : ℝ) (G : SGraph (Fin n)) :=
  let row v := (baseSet b G).filter (G.Adj v)
  ∃ u ∈ b.pools false, row u ∈ centerRows b Z G ∧
    ∃ v ∈ b.pools true, row v ∈ markerRows b Z G (row u)

set_option maxHeartbeats 1800000 in
theorem sampled_exterior {p q : ℕ} (hp : 0 < p) (hpq : p < q) (cop : p.Coprime q)
    (hα : 0 < (p:ℝ)/q) (s t : Root p q) (hs : s.1.val = 0) (ht : t.1.val = p-1) (ne : t ≠ s) :
    ∃ M, ∀ m ≥ M,
    let D := zd (m-1)
    let R : ℕ := 2^(8*D^10)
    let n := R^q
    let K : ℕ := 2^(D^6)
    let N : ℕ := 2^(3*p*D^7)
    let X := (R:ℝ)^p/(K:ℝ)^p
    let Z := (2:ℝ)⁻¹^(4*D^5)*X^(fcard (MarkerIndex m))
    ∃ b : Construction (n:=n) (m:=m) s t (n/K) N,
    (sparseRG n ((p:ℝ)/q) hα).real {G | ¬ Hit b Z G} ≤ 1/100+3/1000+(n:ℝ)⁻¹ := by
  obtain ⟨M,ex⟩ := exterior_abundance hp hpq cop hα s t hs ht ne
  obtain ⟨M',cap⟩ := s67 hp hpq.le cop hα t
  refine ⟨M+M'+16,fun m hm => ?_⟩
  intro D R n K N X Z
  let C := (2:ℝ)⁻¹^(4*D^5)*X^m
  let l := fcard (MarkerIndex m)
  have lm : l ≤ m := by simpa [l] using Fintype.card_le_of_injective (fun j : MarkerIndex m => j.val) Subtype.val_injective
  have md : m ≤ D := u78 m (by omega)
  have big : 16 ≤ D := by omega
  obtain ⟨b,few⟩ := ex m (by omega)
  refine ⟨b,?_⟩
  let μ := sparseRG n ((p:ℝ)/q) hα
  let h := sparseP n ((p:ℝ)/q) hα
  have ht' : (h:ℝ) = ((R:ℝ)^p)⁻¹ := s212 R p q (hp.trans hpq) hα
  have pm : ProbMeas μ := by dsimp [μ,sparseRG]; infer_instance
  have off (G : SGraph (Fin n)) i : Disjoint (b.pools i) (baseSet b G) := by
    apply disjoint_left.mpr
    intro z hz mem
    have clean := (endpoint_in (Set.mem_toFinset.mp mem)).2
    cases i with
    | false => exact clean (mem_union_left _ hz)
    | true => exact clean (mem_union_right _ hz)
  have agree (i : Bool) (G H : SGraph (Fin n)) (a : ∀ x∉b.pools i,∀ y∉b.pools i,G.Adj x y ↔ H.Adj x y) :
      Agree b G H := by
    have sub : b.pools i ⊆ pools b := by cases i <;> first | exact subset_union_left | exact subset_union_right
    exact fun x hx y hy => a x (fun z => hx (sub z)) y (fun z => hy (sub z))
  have draw := two_pool_chain_sampling (k:=m) (l:=l) h (b.pools false) (b.pools true) b.pools_apart
    (baseSet b) (centerRows b Z) (markerRows b Z) (fun G => off G true)
    (fun G H a => ⟨(rows_seen b Z (agree false G H a)).1,(rows_seen b Z (agree false G H a)).2.1⟩)
    (fun G H a => rows_seen b Z (agree true G H a)) (1/1000) (1/1000) (by norm_num) (by norm_num)
  let sparse := {G | (((univ.filter (rawChain b G)).filter (fun x => Z/2 ≤ (retainedMarkers b G x).card)).card:ℝ) < 3*C/4}
  let large := {G | ∃ a : Root p q → Fin n, Injective a ∧ 4*R^p ≤
    (endpointSet G ({a t}ᶜ) t (fun j => a j.val)).toFinset.card}
  have fsmall : μ.real sparse ≤ 1/100+1/1000 := few
  have flarge : μ.real large ≤ (n:ℝ)⁻¹ := cap m (by omega)
  have conditional : μ.real {G | G ∉ sparse ∧ G ∉ large ∧ ¬ Hit b Z G} ≤ 1/1000+1/1000 := by
    apply (probMono (μ:=μ) _ (measFinite _ _)).trans draw
    rintro G ⟨ok,bounded,miss⟩
    have hA : (baseSet b G).card ≤ 4*R^p := by
      obtain ⟨g,gi,gr,_,gn⟩ := primed_extension s t b.names b.injective
      have sub : exterior b ⊆ ({g t}ᶜ : Set (Fin n)) := by
        intro z hz eq
        exact hz.1 ((Set.mem_singleton_iff.mp eq).symm ▸ gr ⟨t,rfl⟩)
      have le := s56 G sub t (primedRoots s t b.names)
      have h : ¬ 4*R^p ≤ (endpointSet G ({g t}ᶜ) t (fun j => g j.val)).toFinset.card :=
        fun hi => bounded ⟨g,gi,hi⟩
      rw [funext gn] at h
      exact (card_le_card (Set.toFinset_subset_toFinset.mpr le)).trans (le_of_not_ge h)
    have cert := exterior_rows b Z G
    have amount : 3*C/4 ≤ (centerRows b Z G).card := by
      rw [cert.2.1]
      refine (le_of_not_gt ok).trans ?_
      exact_mod_cast card_le_card (show _ ⊆ chainsOn b Z G from by
        intro x hx
        obtain ⟨hr,hw⟩ := mem_filter.mp hx
        exact mem_filter.mpr ⟨mem_univ _,G,(fun _ _ _ _ => Iff.rfl),(mem_filter.mp hr).2,hw⟩)
    have factor (k : ℕ) : (2:ℝ)⁻¹^(4*D^5+1)*X^k = ((2:ℝ)⁻¹^(4*D^5)*X^k)/2 := by rw [pow_succ]; ring
    have cx : 0 ≤ C := by dsimp [C,X]; positivity
    refine ⟨off G false,cert.1,?_,?_,miss⟩
    · rw [b.pool_size]
      apply final_sampling_cutoff hp big md h _ _ cert.1 ht' hA
      rw [factor]
      change C/2 ≤ _
      linarith only [cx,amount]
    · intro row hr
      obtain ⟨sub,count⟩ := cert.2.2 row hr
      refine ⟨sub,?_⟩
      rw [b.pool_size]
      apply final_sampling_cutoff hp big (lm.trans md) h _ _ sub ht' hA
      rw [factor]; exact count
  have cover : {G | ¬ Hit b Z G} ⊆ (sparse ∪ large) ∪ {G | G ∉ sparse ∧ G ∉ large ∧ ¬ Hit b Z G} := by
    intro G miss
    by_cases a : G ∈ sparse
    · exact Or.inl (Or.inl a)
    by_cases b : G ∈ large
    · exact Or.inl (Or.inr b)
    exact Or.inr ⟨a,b,miss⟩
  have z := (probMono (μ:=μ) cover (measFinite _ _)).trans ((probUnion _ _).trans
    (add_le_add ((probUnion _ _).trans (add_le_add fsmall flarge)) conditional))
  linarith only [z]

section
variable {s t : Root p q} {size N : ℕ}
variable (b : Construction (m:=m) (n:=n) s t size N)
private abbrev verticesSeen (j : Fin n × Fin n) (e : Sym2 (Fin n)) : Prop :=
  (∀ z ∈ e, z ∉ pools b) ∨ j.1 ∈ e ∨ j.2 ∈ e
private abbrev seenEdges (j : Fin n × Fin n) : FSet (Sym2 (Fin n)) :=
  univ.filter (fun e => ¬ e.IsDiag ∧ verticesSeen b j e)
private abbrev view (G : SGraph (Fin n)) (j : Fin n × Fin n) :=
  SimpleGraph.fromEdgeSet (G.edgeSet ∩ (seenEdges b j : Set _))

private theorem observed_adj {G : SGraph (Fin n)} {j : Fin n × Fin n} {v z : Fin n}
    (visible : verticesSeen b j s(v,z)) : (view b G j).Adj v z ↔ G.Adj v z := by
  rw [SimpleGraph.fromEdgeSet_adj]
  refine ⟨fun h => h.1.1,fun adj => ⟨⟨adj,mem_filter.mpr ⟨mem_univ _,?_,visible⟩⟩,adj.ne⟩⟩
  simpa only [Sym2.mk_isDiag_iff] using adj.ne

private theorem view_agrees (G : SGraph (Fin n)) (j : Fin n × Fin n) : Agree b (view b G j) G := by
  intro v hv z hz
  apply observed_adj b (Or.inl ?_)
  intro y hy
  rcases Sym2.mem_iff.mp hy with rfl | rfl
  · exact hv
  · exact hz

private theorem view_congr (G H : SGraph (Fin n)) (j : Fin n × Fin n)
    (h : ∀ e ∈ seenEdges b j, e ∈ G.edgeSet ↔ e ∈ H.edgeSet) : view b G j = view b H j := by
  apply congrArg SimpleGraph.fromEdgeSet
  ext e
  change (_ ∧ _) ↔ (_ ∧ _)
  exact and_congr_left (fun mem => h e mem)

private abbrev starRow (G : SGraph (Fin n)) (v : Fin n) := (baseSet b G).filter (G.Adj v)
private theorem observed_rows (G : SGraph (Fin n)) (j : Fin n × Fin n) :
    starRow b (view b G j) j.1 = starRow b G j.1 ∧ starRow b (view b G j) j.2 = starRow b G j.2 := by
  have base := (rows_seen b 0 (view_agrees b G j)).1
  dsimp only [starRow]
  rw [base]
  constructor <;> ext z <;> simp only [mem_filter]
  · exact and_congr_right (fun _ => observed_adj b (Or.inr (Or.inl (Sym2.mem_mk_left ..))))
  · exact and_congr_right (fun _ => observed_adj b (Or.inr (Or.inr (Sym2.mem_mk_left ..))))

private structure Certificate (G : SGraph (Fin n)) (j : Fin n × Fin n) where
  H : SGraph (Fin n)
  x : Fin m → Fin n
  w : MarkerIndex m → Fin n
  same : Agree b G H
  raw : rawChain b H x
  marker : w ∈ retainedMarkers b H x
  centers : starRow b G j.1 = rowOf x
  markers : starRow b G j.2 = rowOf w

private abbrev Witnessed (G : SGraph (Fin n)) (j : Fin n × Fin n) := Certificate b (view b G j) j

private theorem witnessed_of_hit {G : SGraph (Fin n)} {Z : ℝ} (ok : Hit b Z G) :
    ∃ j ∈ b.pools false ×ˢ b.pools true, Nonempty (Witnessed b G j) := by
  obtain ⟨u,hu,_,v,hv,hit⟩ := ok
  obtain ⟨x,hx,ws⟩ := mem_biUnion.mp hit
  obtain ⟨w,hw,eq⟩ := mem_image.mp ws
  obtain ⟨H,same,raw,marker⟩ := (mem_filter.mp hw).2
  let j := (u,v)
  have rows := observed_rows b G j
  refine ⟨j,mem_product.mpr ⟨hu,hv⟩,⟨⟨H,x,w,?_,raw,marker,?_,?_⟩⟩⟩
  · exact fun i hi k hk => (view_agrees b G j i hi k hk).trans (same i hi k hk)
  · exact rows.1.trans (mem_filter.mp hx).2.symm
  · exact rows.2.trans eq.symm

private abbrev certLevel {G j} (z : Certificate b G j) (i : ℕ) :=
  if hi : i < m then levelsOf b z.H z.x ⟨i,hi⟩ else ∅
private abbrev certQueries {G j} (z : Certificate b G j) :=
  (range (m-1)).biUnion (fun i => certLevel b z (i+1) ×ˢ certLevel b z i) ∪
    (rowOf z.x ×ˢ rowOf z.w)
private abbrev chosenQueries (j : Fin n × Fin n) (G : SGraph (Fin n)) :=
  if ok : Nonempty (Witnessed b G j) then certQueries b (Classical.choice ok) else ∅

private theorem chosen_card (hm : 2 ≤ m) (j : Fin n × Fin n) (G : SGraph (Fin n)) :
    (chosenQueries b j G).card ≤ 2*(zd (m-1))^2 := by
  dsimp only [chosenQueries]
  split
  next ok =>
    let z := Classical.choice ok
    obtain ⟨F,raw⟩ := z.raw
    apply s29 hm
    · exact card_image_le.trans (by simp)
    · exact card_image_le.trans (by simpa using Fintype.card_le_of_injective (fun j : MarkerIndex m => j.val) Subtype.val_injective)
    · intro i hi
      rw [certLevel,dif_pos hi]
      exact (raw.sizes.1 ⟨i,hi⟩)
  next => simp

private theorem chosen_dep (j : Fin n × Fin n) {G H : SGraph (Fin n)}
    (h : ∀ e ∈ seenEdges b j, e ∈ G.edgeSet ↔ e ∈ H.edgeSet) : chosenQueries b j G = chosenQueries b j H := by
  exact congrArg (fun J => if ok : Nonempty (Certificate b J j) then certQueries b (Classical.choice ok) else ∅)
    (view_congr b G H j h)
end

section
variable {s t : Root p q} {size N : ℕ} (b : Construction (m:=m) (n:=n) s t size N)

private abbrev poolPairs := b.pools false ×ˢ b.pools true
private abbrev Names (s t : Root p q) (n : ℕ) := Fin (fcard (Parameters s t)) → Fin n
private def NamesFor (j : Fin n × Fin n) (a : Names s t n) : Prop :=
  Injective a ∧ poolName s t a false = j.1 ∧ poolName s t a true = j.2 ∧
  (∀ k, (∀ i, k ≠ poolSlot s t i) → a k = b.names k) ∧
  (Set.range a)ᶜ \ (pools b : Set _) = exterior b

private theorem names_exist (j : Fin n × Fin n) (mem : j ∈ poolPairs b) :
    ∃ a, NamesFor b j a := by
  let pick (i : Bool) := if i then j.2 else j.1
  have ins i : pick i ∈ b.pools i := by
    cases i
    · exact (mem_product.mp mem).1
    · exact (mem_product.mp mem).2
  obtain ⟨a,inj,eq,stable,region⟩ := b.rebind_pools pick ins
  exact ⟨a,inj,eq false,eq true,stable,region⟩

private abbrev namesAt (j : Fin n × Fin n) :=
  if mem : j ∈ poolPairs b then Classical.choose (names_exist b j mem) else b.names
private theorem namesAt_ok (j : Fin n × Fin n) (mem : j ∈ poolPairs b) :
    NamesFor b j (namesAt b j) := by
  rw [namesAt,dif_pos mem]; exact Classical.choose_spec (names_exist b j mem)

private theorem seen_away {j : Fin n × Fin n} (mem : j ∈ poolPairs b)
    {x y : Fin n} (hx : x ∉ Set.range (namesAt b j)) (hy : y ∉ Set.range (namesAt b j))
    (e : s(x,y) ∈ seenEdges b j) : x ∉ pools b := by
  obtain ⟨_,a,c,_⟩ := namesAt_ok b j mem
  have u : j.1 ∈ Set.range (namesAt b j) := ⟨_,a⟩
  have v : j.2 ∈ Set.range (namesAt b j) := ⟨_,c⟩
  rcases (mem_filter.mp e).2.2 with ext | r | r
  · exact ext x (Sym2.mem_mk_left ..)
  · rcases Sym2.mem_iff.mp r with eq | eq
    · exact (hx (eq ▸ u)).elim
    · exact (hy (eq ▸ u)).elim
  · rcases Sym2.mem_iff.mp r with eq | eq
    · exact (hx (eq ▸ v)).elim
    · exact (hy (eq ▸ v)).elim

private abbrev fixedRoot (diff : s ≠ t) (prim : Bool) (r : Root p q) :=
  let tag (flag : Bool) (i : s4 t) : Parameters s t := if flag then .inr (.inl i) else .inl i
  b.names (Fintype.equivFin _ (if h : r = t then tag (!prim) ⟨s,diff⟩ else tag prim ⟨r,h⟩))

private theorem fixedRoot_inj (diff : s ≠ t) (prim : Bool) : Injective (fixedRoot b diff prim) := by
  intro i j eq
  have same := (Fintype.equivFin _).injective (b.injective eq)
  cases prim <;> dsimp only [Bool.not_false,Bool.not_true,Bool.false_eq_true,if_false,if_true] at same <;>
    split_ifs at same <;> simp_all

private theorem fixedRoot_prim (diff : s ≠ t) :
    (fun j : s4 t => fixedRoot b diff true j.val) = primedRoots s t b.names := by
  funext j; simp [fixedRoot,j.property,primedRoots]
private theorem fixedRoot_level (diff : s ≠ t) :
    (fun j : s4 t => fixedRoot b diff false j.val) = levelRoots s t b.names := by
  funext j; simp [fixedRoot,j.property,levelRoots]
private theorem fixedRoot_named (diff : s ≠ t) (prim : Bool) (j : Fin n × Fin n)
    (mem : j ∈ poolPairs b) : fixedRoot b diff prim t ∈ Set.range (namesAt b j) := by
  have unchanged := (namesAt_ok b j mem).2.2.2.1
  cases prim <;> dsimp [fixedRoot]
  · refine ⟨_,unchanged _ (fun i e => ?_)⟩
    have h := (Fintype.equivFin _).injective e
    simp at h
  · refine ⟨_,unchanged _ (fun i e => ?_)⟩
    have h := (Fintype.equivFin _).injective e
    simp at h
end

section
variable {s t : Root p q} {size N : ℕ} (b : Construction (m:=m) (n:=n) s t size N)

private theorem cert_mem {G j} (z : Certificate b G j) {v u}
    (h : QueriesPair (levelsOf b z.H z.x) z.x z.w v u) : (v,u) ∈ certQueries b z := by
  rcases h with ⟨i,k,e,hi,hk⟩ | ⟨i,k,rfl,rfl⟩
  · apply mem_union_left
    apply mem_biUnion.mpr
    refine ⟨i.val,mem_range.mpr (by have := k.isLt; omega),mem_product.mpr ⟨?_,?_⟩⟩
    · rw [← e,certLevel,dif_pos k.isLt]; exact hi
    · rw [certLevel,dif_pos i.isLt]; exact hk
  · exact mem_union_right _ (mem_product.mpr ⟨mem_image_of_mem _ (mem_univ i),mem_image_of_mem _ (mem_univ k)⟩)

private theorem all_labels_out (v u : Fin n) (hv : v ∉ pools b) (hu : u ∉ pools b) :
    ∀ r, s193 s t b.names v u r ∉ pools b := by
  intro r
  dsimp only [s193]
  split_ifs
  · exact hv
  · exact hu
  · intro h
    rcases mem_union.mp h with h | h <;>
      have eq := (Fintype.equivFin (Parameters s t)).injective ((b.pool_names _ _).mp h) <;>
      simp at eq

private theorem level_out (r : s4 t) : levelRoots s t b.names r ∉ pools b := by
  intro h
  rcases mem_union.mp h with h | h <;>
    have eq := (Fintype.equivFin (Parameters s t)).injective ((b.pool_names _ _).mp h) <;>
    contradiction

private theorem exterior_path_agree {G H : SGraph (Fin n)} (same : Agree b G H)
    (a : Root p q → Fin n) (ha : ∀ r, a r ∉ pools b) :
    pathInside G (exterior b) a ↔ pathInside H (exterior b) a := by
  unfold pathInside
  apply exists_congr
  intro w
  apply and_congr_right
  intro _
  apply and_congr_right
  intro hw
  exact and_congr (forall_congr' fun r => same _ (hw _).2 _ (ha r))
    (forall_congr' fun _ => same _ (hw _).2 _ (hw _).2)

private theorem level_star (G : SGraph (Fin n)) (a : Names s t n) (v : Fin n) :
    levelSet (pathGadgets s t) G a v =
      (endpointSet G ((Set.range a)ᶜ \ {v}) t (levelRoots s t a)).toFinset.filter (G.Adj v) := by
  simpa only [coe_singleton] using s108 s t a G {v} v (by simp)

set_option maxHeartbeats 1800000 in
private theorem finish_selected (diff : s ≠ t) (hm : 0 < m) (G : SGraph (Fin n))
    (j : Fin n × Fin n) (mem : j ∈ poolPairs b) (ok : Nonempty (Witnessed b G j))
    (baseKeep : ∀ c ∈ ({fixedRoot b diff true,fixedRoot b diff false} : FSet _),
      ∀ U : Set (Fin n), c t ∉ U → endpointSet G (U \ (pools b : Set _)) t (fun r => c r.val) =
        endpointSet G U t (fun r => c r.val))
    (tableKeep : ∀ e ∈ chosenQueries b j G,
      pathInside G (Set.range (namesAt b j))ᶜ (s193 s t b.names e.1 e.2) →
      pathInside G ((Set.range (namesAt b j))ᶜ \ (pools b : Set _)) (s193 s t b.names e.1 e.2)) :
    HasIndexedChain hm (pathGadgets s t) G := by
  let z := Classical.choice ok
  let a := namesAt b j
  let U := (Set.range a)ᶜ
  let L := levelsOf b z.H z.x
  let rel v u := pathInside z.H (bulkRegion b) (s193 s t b.names v u)
  have ids := namesAt_ok b j mem
  obtain ⟨levRoot,prRoot,relRoot⟩ := rebind_roots _ _ ids.2.2.2.1
  have region : U \ (pools b : Set _) = exterior b := ids.2.2.2.2
  have extSub : exterior b ⊆ U := region ▸ Set.sdiff_subset
  have bulkSub : bulkRegion b ⊆ exterior b := bulkRegion_eq b ▸ Set.sdiff_subset
  have same : Agree b G z.H := fun i hi k hk =>
    (view_agrees b G j i hi k hk).symm.trans (z.same i hi k hk)
  have keep := (mem_filter.mp z.marker).2
  have rawMarker := (mem_filter.mp z.marker).1
  obtain ⟨F,raw⟩ := z.raw
  have xin i : z.x i ∈ b.thin (false,i) := endpoint_in (centerSite b z.raw i)
  have xout i := (thin_inside b _ (xin i)).2
  have wout i := (thin_inside b _ (endpoint_in (markSite b z.marker i))).2
  have lout i v (h : v ∈ L i) : v ∉ pools b :=
    (bulkSub (endpoint_in (Set.mem_toFinset.mp (mem_filter.mp h).1))).2
  have rows := observed_rows b G j
  have primPres := baseKeep (fixedRoot b diff true) (mem_insert_self ..) U
    (fun h => h (fixedRoot_named b diff true j mem))
  rw [fixedRoot_prim,region] at primPres
  have levels i : levelSet (pathGadgets s t) G a (z.x i) = L i := by
    let V := U \ {z.x i}
    have pres := baseKeep (fixedRoot b diff false) (mem_insert_of_mem (mem_singleton_self _)) V
      (fun h => h.1 (fixedRoot_named b diff false j mem))
    have switch : V \ (pools b : Set _) = exterior b \ {z.x i} := by
      rw [← region]; ext u; change ((_ ∧ _) ∧ _) ↔ ((_ ∧ _) ∧ _); tauto
    have transfer := s55 G z.H V (pools b : Set _) t _ (level_out b) same
    rw [switch] at transfer
    rw [fixedRoot_level,switch] at pres
    rw [level_star,levRoot]
    change (endpointSet G V t (levelRoots s t b.names)).toFinset.filter _ = _
    rw [← pres,transfer]
    ext v
    rw [mem_filter,Set.mem_toFinset]
    constructor
    · rintro ⟨hv,edge⟩
      by_contra missing
      exact keep (Or.inl ⟨i,v,hv,(same _ (xout _) _ (endpoint_in hv).1.2).mp edge,missing⟩)
    · intro h
      obtain ⟨hv,edge⟩ := mem_filter.mp h
      have sub : bulkRegion b ⊆ exterior b \ {z.x i} := by
        intro u hu
        refine ⟨bulkSub hu,?_⟩
        rintro rfl
        exact ((bulkRegion_eq b).symm ▸ hu).2 (mem_biUnion.mpr ⟨(false,i),mem_univ _,xin i⟩)
      exact ⟨s56 z.H sub _ _ (Set.mem_toFinset.mp hv),(same _ (xout _) _ (lout i _ h)).mpr edge⟩
  have table v u (qp : QueriesPair L z.x z.w v u) :
      pathInside G U (s193 s t a v u) ↔ rel v u := by
    rw [relRoot]
    have out : v ∉ pools b ∧ u ∉ pools b := by
      rcases qp with ⟨i,k,_,hv,hu⟩ | ⟨i,k,rfl,rfl⟩
      · exact ⟨lout k _ hv,lout i _ hu⟩
      · exact ⟨xout i,wout k⟩
    have agree := exterior_path_agree b same _ (all_labels_out b v u out.1 out.2)
    have seen : (v,u) ∈ chosenQueries b j G := by
      rw [chosenQueries,dif_pos ok]; exact cert_mem b z qp
    constructor
    · intro h
      have ext := tableKeep (v,u) seen h
      rw [region] at ext
      by_contra no
      exact keep (Or.inr ⟨v,u,qp,agree.mp ext,no⟩)
    · intro h
      exact s139 G extSub _ (agree.mpr (s139 z.H bulkSub _ h))
  apply indexed_chain_of_pool_rows hm s t a ids.1 G (pools b) z.x z.w L rel
  · rw [prRoot,region]; exact primPres.symm
  · rw [prRoot,region,ids.2.1]; exact rows.1.symm.trans z.centers
  · rw [prRoot,region,ids.2.2.1]; exact rows.2.symm.trans z.markers
  · exact levels
  · exact raw.sizes.1 ⟨0,hm⟩
  · intro i k; exact (mem_filter.mp (Fintype.mem_piFinset.mp rawMarker k)).2 i
  · intro i k next S sub
    have bound : i.val+1 < m := next ▸ k.isLt
    have h := raw.traces i.val bound S sub
    obtain rfl : k = ⟨i.val+1,bound⟩ := Fin.ext next
    exact h
  · rintro ⟨v,u⟩ h
    apply table
    rcases mem_union.mp h with lev | mark
    · obtain ⟨i,_,hi⟩ := mem_biUnion.mp lev
      obtain ⟨k,_,hk⟩ := mem_biUnion.mp hi
      split_ifs at hk with next
      · exact Or.inl ⟨i,k,next,(mem_product.mp hk).1,(mem_product.mp hk).2⟩
      · simp at hk
    · obtain ⟨hv,hu⟩ := mem_product.mp mark
      obtain ⟨i,_,rfl⟩ := mem_image.mp hv
      obtain ⟨k,_,rfl⟩ := mem_image.mp hu
      exact Or.inr ⟨i,k,rfl,rfl⟩
end

set_option maxHeartbeats 2000000 in
theorem indexed_chain_bound (p q : ℕ) (hp : 2 ≤ p) (hpq : p < q) (cop : p.Coprime q)
    (hα : 0 < (p:ℝ)/q) :
    ∃ M : ℕ, ∀ m ≥ M, ∀ hm : 0 < m,
    let n := scale q m
    let g := pathGadgets (u154 p q hp hpq) (u155 p q hp hpq)
    (sparseRG n ((p:ℝ)/q) hα).real {G | ¬ HasIndexedChain hm g G} ≤ 1/32 := by
  let s := u154 p q hp hpq
  let t := u155 p q hp hpq
  have diff : s ≠ t := by
    intro h
    have eq : 0 = p-1 := congrArg (fun z : Root p q => z.1.val) h
    omega
  obtain ⟨M,draw⟩ := sampled_exterior (by omega : 0 < p) hpq cop hα s t rfl rfl diff.symm
  obtain ⟨M',table⟩ := final_pool_table_survival hp hpq.le cop hα
  refine ⟨M+M'+4000*p+1000,fun m hm pos => ?_⟩
  let D := zd (m-1)
  let R : ℕ := 2^(8*D^10)
  let n := R^q
  let K : ℕ := 2^(D^6)
  let N : ℕ := 2^(3*p*D^7)
  let X := (R:ℝ)^p/(K:ℝ)^p
  let Z := (2:ℝ)⁻¹^(4*D^5)*X^(fcard (MarkerIndex m))
  obtain ⟨b,miss⟩ := draw m (by omega)
  let μ := sparseRG n ((p:ℝ)/q) hα
  have pm : ProbMeas μ := by dsimp [μ,sparseRG]; infer_instance
  have poolSize : (pools b).card ≤ 2*N := by
    exact (card_union_le _ _).trans (by rw [b.pool_size,b.pool_size]; change N+N ≤ 2*N; omega)
  have cap : N ≤ 2^(4*p*D^9) := by
    apply natPowR (by decide)
    have le : D^7 ≤ D^9 := Nat.pow_le_pow_right (by exact zd_pos _) (by decide)
    nlinarith only [natMulL (3*p) le, Nat.zero_le (p*D^9)]
  have bases := final_pool_base_survival (by omega : 0 < p) hpq hα t m (by omega)
    (fixedRoot b diff true) (fixedRoot b diff false) (fixedRoot_inj b diff true) (fixedRoot_inj b diff false)
    (pools b) (poolSize.trans (natMulL 2 cap))
  have tables := table m (by omega) (poolPairs b) (pools b) (seenEdges b) (chosenQueries b)
    (fun _ e => s193 s t b.names e.1 e.2) (fun j => (Set.range (namesAt b j))ᶜ)
    (by simp [poolPairs,card_product,b.pool_size,pow_two]) poolSize
    (fun _ _ _ mem => (mem_filter.mp mem).2.1) (fun j _ G H => chosen_dep b j)
    (fun j _ G => chosen_card b (by omega) j G)
    (fun _ mem _ hx _ hy seen => seen_away b mem hx hy seen)
  let E := {G | ¬ Hit b Z G}
  let B := {G : SGraph (Fin n) | ∃ c ∈ ({fixedRoot b diff true,fixedRoot b diff false} : FSet _),
    ∃ U : Set (Fin n), c t ∉ U ∧ endpointSet G (U \ (pools b : Set _)) t (fun j => c j.val) ≠
      endpointSet G U t (fun j => c j.val)}
  let T := {G : SGraph (Fin n) | ∃ j ∈ poolPairs b, ∃ e ∈ chosenQueries b j G,
    pathInside G (Set.range (namesAt b j))ᶜ (s193 s t b.names e.1 e.2) ∧ ¬ pathInside G
      ((Set.range (namesAt b j))ᶜ \ (pools b : Set _)) (s193 s t b.names e.1 e.2)}
  have e : μ.real E ≤ 1/100+3/1000+(n:ℝ)⁻¹ := miss
  have be : μ.real B ≤ 1/1000 := bases
  have te : μ.real T ≤ 1/1000 := tables
  have cover : {G | ¬ HasIndexedChain pos (pathGadgets s t) G} ⊆ (E ∪ B) ∪ T := by
    intro G none
    by_contra outside
    have hit : Hit b Z G := by by_contra miss; exact outside (Or.inl (Or.inl miss))
    obtain ⟨j,mem,ok⟩ := witnessed_of_hit b hit
    apply none (finish_selected b diff pos G j mem ok ?_ ?_)
    · intro c hc U clean
      by_contra ne
      exact outside (Or.inl (Or.inr ⟨c,hc,U,clean,ne⟩))
    · intro pair hp yes
      by_contra no
      exact outside (Or.inr ⟨j,mem,pair,hp,yes,no⟩)
  have bound := (probMono (μ:=μ) cover (measFinite _ _)).trans ((probUnion _ _).trans
    (add_le_add ((probUnion _ _).trans (add_le_add e be)) te))
  have hn : 1000 ≤ n := (show 1000 ≤ m by omega).trans (le_scale (q:=q) (by omega) (by omega))
  have inv : (n:ℝ)⁻¹ ≤ (1000:ℝ)⁻¹ := inv_anti₀ (by norm_num) (by exact_mod_cast hn)
  change μ.real {G | ¬ HasIndexedChain pos (pathGadgets s t) G} ≤ 1/32
  linarith only [bound,inv]
end ShelahSpencerH2.Tower
end

theorem OMA.solution : OMA.R_ShelahSpencerZeroOneLaw_zeroOne_rational_R1.H2 :=
  ShelahSpencerH2.Tower.rational_of_indexed_chain_probability ShelahSpencerH2.Tower.indexed_chain_bound
