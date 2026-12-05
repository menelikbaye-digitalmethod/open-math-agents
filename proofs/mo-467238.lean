import OMAStatements.S_mo_467238
import Mathlib
open OMA.S_mo_467238
namespace OMA.S_mo_467238
noncomputable section
variable {K : Type} [Field K]
abbrev Ix (T : V → Type) (j : V) := Σ i : V, Path i j × T i
def push {T : V → Type} {j k : V} (p : Path j k) (u : Ix T j) : Ix T k := ⟨u.1,comp u.2.1 p,u.2.2⟩
def F (T : V → Type) : Rep K where
  X j := ModuleCat.of K (Ix T j →₀ K)
  act p := Finsupp.lmapDomain K K (push p)
  one i := by ext u; simp [push,comp,idp]
  mul a b := by ext u; simp [push,comp,add_assoc]
def gen {T : V → Type} (i : V) (t : T i) : (F (K:=K) T).X i := Finsupp.single ⟨i,idp i,t⟩ 1
def lc {T : V → Type} {M : Rep K} (v : ∀ i, T i → M.X i) (j : V) := Finsupp.linearCombination K (fun u : Ix T j => M.act u.2.1 (v u.1 u.2.2))
def lift {T : V → Type} {M : Rep K} (v : ∀ i, T i → M.X i) : Hom (F T) M where
  f := lc v
  nat := by
    intro i j p x
    apply LinearMap.congr_fun (f := (lc v j).comp (Finsupp.lmapDomain K K (push p))) (g := (M.act p).comp (lc v i)) _ x
    apply Finsupp.basisSingleOne.ext; intro u
    change lc v j (Finsupp.mapDomain (push p) (Finsupp.single u 1)) = M.act p (lc v i (Finsupp.single u 1))
    simp [lc,push,M.mul]
lemma uniqueLift {T : V → Type} {M : Rep K} (h : Hom (F T) M) (i : V) (u : Ix T i) : h.f i (Finsupp.single u 1) = M.act u.2.1 (h.f u.1 (gen u.1 u.2.2)) := by
  rw [← h.nat]; congr 1
  rcases u with ⟨j,p,t⟩
  change _ = Finsupp.mapDomain (push p) (Finsupp.single ⟨j,idp j,t⟩ 1)
  simp [push,comp,idp]
lemma project (T : V → Type) : Proj (F (K:=K) T) := by
  intro B C q hq h
  choose v hv using fun i (t : T i) => hq i (h.f i (gen i t))
  refine ⟨lift v, fun i x => LinearMap.congr_fun (f := (q.f i).comp (lc v i)) (g := h.f i) ?_ x⟩
  apply Finsupp.basisSingleOne.ext; intro u
  change q.f i (lc v i (Finsupp.single u 1)) = h.f i (Finsupp.single u 1)
  simp only [lc,Finsupp.linearCombination_single,one_smul,q.nat,hv,uniqueLift h]
abbrev T (M : Rep K) (i : V) : Type := Module.Basis.ofVectorSpaceIndex K (M.X i)
def vectors (M : Rep K) (i : V) (t : T M i) := Module.Basis.ofVectorSpace K (M.X i) t
def aug (M : Rep K) := lift (M:=M) (vectors M)
def secn (M : Rep K) (i : V) : M.X i →ₗ[K] (F (K:=K) (T M)).X i := (Module.Basis.ofVectorSpace K (M.X i)).constr K (gen (K:=K) (T:=T M) i)
lemma evalgen (M : Rep K) (i : V) (t : T M i) : (aug M).f i (gen i t) = vectors M i t := by
  change Finsupp.linearCombination K _ (Finsupp.single _ (1:K)) = _
  rw [Finsupp.linearCombination_single,one_smul]; change M.act (idp i) _ = _; rw [M.one]; rfl
lemma secvec (M : Rep K) (i : V) (t : T M i) : secn M i (vectors M i t) = gen i t := Module.Basis.constr_basis (Module.Basis.ofVectorSpace K (M.X i)) K (gen (K:=K) (T:=T M) i) t
lemma rightinv (M : Rep K) (i : V) : ((aug M).f i).comp (secn M i) = LinearMap.id := by
  apply (Module.Basis.ofVectorSpace K (M.X i)).ext; intro t
  change (aug M).f i (secn M i (vectors M i t)) = _; rw [secvec,evalgen]; rfl
def kerR {A B : Rep K} (q : Hom A B) : Rep K where
  X i := ModuleCat.of K (LinearMap.ker (q.f i))
  act p := LinearMap.restrict (A.act p) (fun x hx => by rw [LinearMap.mem_ker,q.nat,LinearMap.mem_ker.mp hx,map_zero])
  one i := by apply LinearMap.ext; intro x; apply Subtype.ext; change A.act (idp i) _ = _; rw [A.one]; rfl
  mul a b := by apply LinearMap.ext; intro x; apply Subtype.ext; change A.act (comp a b) _ = _; rw [A.mul]; rfl
def incl {A B : Rep K} (q : Hom A B) : Hom (kerR q) A where
  f i := (LinearMap.ker (q.f i)).subtype
  nat _ _ := rfl
def joinH {A B C : Rep K} (g : Hom B C) (f : Hom A B) : Hom A B := f
def composeH {A B C : Rep K} (g : Hom B C) (f : Hom A B) : Hom A C where
  f i := (g.f i).comp (f.f i)
  nat p x := by simp [f.nat,g.nat]
def diff {A B : Rep K} (q : Hom A B) := composeH (incl q) (aug (kerR q))
lemma onto (M : Rep K) (i : V) : Function.Surjective ((aug M).f i) := fun x => ⟨secn M i x, LinearMap.congr_fun (rightinv M i) x⟩
lemma exactD {A B : Rep K} (q : Hom A B) (i : V) : ((diff q).f i).range = (q.f i).ker := by
  ext x; constructor
  · rintro ⟨y,rfl⟩; exact ((aug (kerR q)).f i y).property
  · intro hx; obtain ⟨y,hy⟩ := onto (kerR q) i (⟨x,hx⟩ : (q.f i).ker); exact ⟨y,congrArg Subtype.val hy⟩
lemma vanish (M : Rep K) (n : ℕ) (hn : ∀ i : V, i.val < n → Subsingleton (M.X i)) (j : V) (hj : j.val < n+1) : Function.Injective ((aug M).f j) := by
  suffices H : (secn M j).comp ((aug M).f j) = LinearMap.id from fun x y e => (LinearMap.congr_fun H x).symm.trans ((congrArg (secn M j) e).trans (LinearMap.congr_fun H y))
  apply Finsupp.basisSingleOne.ext; intro u
  rcases u with ⟨i,p,t⟩
  have hle := p.len
  by_cases e : i = j
  · subst i
    have hp : p = idp j := by
      cases p with | mk l h => have h0 : l.card = 0 := by omega
                               simpa [idp] using Multiset.card_eq_zero.mp h0
    subst p
    change secn M j ((aug M).f j (gen j t)) = gen j t
    rw [evalgen,secvec]
  · haveI := hn i (by have hh : i.val ≠ j.val := fun h => e (Fin.ext h); omega)
    exact False.elim ((Module.Basis.ofVectorSpace K (M.X i)).ne_zero t (Subsingleton.elim _ _))
lemma step {A B : Rep K} (q : Hom A B) (n : ℕ) (hn : ∀ i : V, i.val < n → Function.Injective (q.f i)) (j : V) (hj : j.val < n+1) : Function.Injective ((diff q).f j) := by
  apply Subtype.val_injective.comp
  apply vanish _ n _ j hj
  intro i hi
  exact ⟨fun x y => Subtype.ext (hn i hi (x.property.trans y.property.symm))⟩
end
end OMA.S_mo_467238
theorem OMA.solution : type_of% @OMA.S_mo_467238.main := by
  intro K inst M
  let a := aug M
  let b := diff a
  let c := diff b
  let d := diff c
  refine ⟨_,_,_,_,a,b,c,d,project _,project _,project _,project _,fun i => ⟨onto M i,exactD a i,exactD b i,exactD c i,?_⟩⟩
  exact step c 3 (step b 2 (step a 1 (vanish M 0 (by intros; omega)))) i i.isLt
