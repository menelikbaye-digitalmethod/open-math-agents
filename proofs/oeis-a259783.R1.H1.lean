import OMAReductions.R_oeis_a259783_R1

-- Credit: @manolosake

/-!
# An order-92890 recurrence for the actual width-ten bounded derangements

Alekseyev and Khomovsky proved the all-width upper bound. Cole Dexter and GPT 6.2
Astra previously formalized the all-width paired transfer and bijection in the
bounded-displacement recurrence project. This file gives a separate implementation
of the bound at width ten. The parent also proves how a finite Hankel obstruction excludes all shorter recurrences.
-/


namespace BandwidthTransfer
open Polynomial

/-- Cayley--Hamilton in scalar recurrence form, for any entry of powers of a rational transfer. -/
theorem entry_recurrence {d : ℕ} (M : Matrix (Fin d) (Fin d) ℚ) (i₀ j₀ : Fin d) :
    ∃ c : Fin d → ℚ, ∀ n, (M^(n+d)) i₀ j₀ = ∑ j : Fin d,c j*(M^(n+j.val)) i₀ j₀ := by
  classical
  let P := M.charpoly
  have degree : P.natDegree=d := by simp [P]
  have top : P.coeff d=1 := by rw [←degree]; exact M.charpoly_monic.coeff_natDegree
  have split : P = ∑ j ∈ Finset.range d,C (P.coeff j)*X^j + C (P.coeff d)*X^d := by
    nth_rw 1 [P.as_sum_range_C_mul_X_pow]
    rw [degree,Finset.sum_range_succ]
  have van := M.aeval_self_charpoly
  change aeval M P=0 at van
  rw [split] at van
  simp only [map_add,map_sum,map_mul,aeval_C,map_pow,aeval_X,top,map_one,one_mul] at van
  refine ⟨fun j => -(P.coeff j),?_⟩
  intro n
  have m : M^(n+d)= -(∑ j ∈ Finset.range d,(P.coeff j) • M^(n+j)) := by
    have raw : (∑ j ∈ Finset.range d,(P.coeff j) • M^j) + M^d=0 := by
      simpa only [Algebra.smul_def] using van
    have power : M^d= -(∑ j ∈ Finset.range d,(P.coeff j) • M^j) := by
      apply eq_neg_iff_add_eq_zero.mpr
      rwa [add_comm]
    calc
      M^(n+d) = M^d*M^n := by rw [←pow_add,Nat.add_comm]
      _ = _ := by
        rw [power,neg_mul,Finset.sum_mul]
        congr 1
        apply Finset.sum_congr rfl
        intro j _
        rw [smul_mul_assoc,←pow_add,Nat.add_comm j n]
  have entry := congrArg (fun A : Matrix (Fin d) (Fin d) ℚ => A i₀ j₀) m
  simp only [Matrix.neg_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul] at entry
  calc
    (M^(n+d)) i₀ j₀ = -(∑ j ∈ Finset.range d, P.coeff j * (M^(n+j)) i₀ j₀) := entry
    _ = ∑ j ∈ Finset.range d, -P.coeff j * (M^(n+j)) i₀ j₀ := by
      simp only [neg_mul,Finset.sum_neg_distrib]
    _ = _ := (Fin.sum_univ_eq_sum_range (fun z : ℕ => -P.coeff z * (M^(n+z)) i₀ j₀) d).symm

end BandwidthTransfer


namespace BandwidthOrbits
open Finset

/-- Possible sets of k unmatched slots in one side of a bandwidth-w window. -/
abbrev Shell (w k : ℕ) := ↥((univ : Finset (Fin w)).powersetCard k)

/-- Transposition interchanges the unmatched row and column sets. -/
abbrev Ordered (w : ℕ) := (k : Fin (w+1)) × (Shell w k × Shell w k)
abbrev Orbit (w : ℕ) := (k : Fin (w+1)) × Sym2 (Shell w k)

def forget {w : ℕ} (s : Ordered w) : Orbit w := ⟨s.1,Sym2.mk s.2.1 s.2.2⟩
def transpose {w : ℕ} (s : Ordered w) : Ordered w := ⟨s.1,s.2.swap⟩
lemma forget_transpose {w : ℕ} (s : Ordered w) : forget (transpose s)=forget s := by
  rcases s with ⟨k,a,b⟩
  dsimp [forget,transpose]
  rw [Sym2.eq_swap]

lemma forget_onto (w : ℕ) : Function.Surjective (forget (w:=w)) := by
  rintro ⟨k,x⟩
  induction x using Sym2.ind with
  | _ a b => exact ⟨⟨k,a,b⟩,rfl⟩

lemma fiber {w : ℕ} (s t : Ordered w) :
    forget s=forget t ↔ s=t ∨ s=transpose t := by
  rcases s with ⟨k,a,b⟩
  rcases t with ⟨l,c,d⟩
  constructor
  · intro eq
    have kl := congrArg Sigma.fst eq
    change k=l at kl
    subst l
    have pp : Sym2.mk a b=Sym2.mk c d := eq_of_heq (Sigma.mk.inj_iff.mp eq).2
    rcases Sym2.eq_iff.mp pp with h|h
    · rcases h with ⟨rfl,rfl⟩; exact Or.inl rfl
    · rcases h with ⟨rfl,rfl⟩; exact Or.inr rfl
  · rintro (h|h)
    · exact congrArg forget h
    · exact (congrArg forget h).trans (forget_transpose _)

lemma shell_card (w k : ℕ) : Fintype.card (Shell w k)=w.choose k := by
  simp [Shell]

theorem count (w : ℕ) : Fintype.card (Orbit w)=
    ∑ k ∈ range (w+1), (w.choose k+1).choose 2 := by
  rw [Fintype.card_sigma]
  simp only [Sym2.card,shell_card]
  exact Fin.sum_univ_eq_sum_range (fun k : ℕ => (w.choose k+1).choose 2) (w+1)

lemma count_ten : Fintype.card (Orbit 10)=92890 := by
  rw [count]
  decide

end BandwidthOrbits


namespace BandwidthLump
open Finset Matrix

/-- Sum the multiplicities of all transitions entering a class. -/
noncomputable def fiberSum {S U : Type*} [Fintype S] [DecidableEq U]
    (π : S → U) (M : Matrix S S ℚ) (i : S) (u : U) : ℚ :=
  ∑ x, if π x=u then M i x else 0

noncomputable def quotient {S U : Type*} [Fintype S] [DecidableEq U]
    (π : S → U) (repr : U → S) (M : Matrix S S ℚ) : Matrix U U ℚ :=
  fun i j => fiberSum π M (repr i) j

private lemma sum_group {S U : Type*} [Fintype S] [Fintype U] [DecidableEq U]
    (π : S → U) (M : Matrix S S ℚ) (i : S) (f : U → ℚ) :
    (∑ u, fiberSum π M i u*f u) = ∑ x, M i x*f (π x) := by
  unfold fiberSum
  simp_rw [sum_mul]
  rw [sum_comm]
  apply sum_congr rfl
  intro a _
  simp [ite_mul]

/-- A singleton final class lets the quotient recover the individual matrix entry
for every path length. -/
theorem entry {S U : Type*} [Fintype S] [Fintype U] [DecidableEq S] [DecidableEq U]
    (π : S → U) (repr : U → S) (M : Matrix S S ℚ)
    (consistent : ∀ i u, fiberSum π M i u=fiberSum π M (repr (π i)) u)
    (e : S) (singleton : ∀ x, π x=π e → x=e) :
    ∀ n i, (M^n) i e = ((quotient π repr M)^n) (π i) (π e) := by
  intro n
  induction n with
  | zero =>
    intro i
    simp only [pow_zero,Matrix.one_apply]
    by_cases h : i=e
    · simp [h]
    · have hq : π i ≠ π e := fun h' => h (singleton i h')
      simp [h,hq]
  | succ n ih =>
    intro i
    rw [pow_succ',pow_succ',mul_apply,mul_apply]
    simp_rw [ih]
    unfold quotient
    change _ = ∑ u, fiberSum π M (repr (π i)) u*_
    simp_rw [←consistent i]
    exact (sum_group π M i (fun u => ((quotient π repr M)^n) u (π e))).symm

lemma flip_fiber {S U : Type*} [Fintype S] [DecidableEq U] (π : S → U)
    (M : Matrix S S ℚ) (flip : S ≃ S) (keep : ∀ x, π (flip x)=π x)
    (sym : ∀ i j, M (flip i) (flip j)=M i j) (i : S) (u : U) :
    fiberSum π M (flip i) u=fiberSum π M i u := by
  unfold fiberSum
  rw [←Equiv.sum_comp flip (fun x => if π x=u then M (flip i) x else 0)]
  simp only [keep,sym]

end BandwidthLump


namespace BandwidthOrbits
open Finset Matrix

def flip (w : ℕ) : Ordered w ≃ Ordered w where
  toFun := transpose
  invFun := transpose
  left_inv x := by rcases x with ⟨k,a,b⟩; rfl
  right_inv x := by rcases x with ⟨k,a,b⟩; rfl

def empty (w : ℕ) : Ordered w :=
  ⟨0,⟨∅,by simp⟩,⟨∅,by simp⟩⟩

lemma empty_singleton {w : ℕ} (x : Ordered w) (h : forget x=forget (empty w)) : x=empty w := by
  rcases (fiber x _).mp h with v|v <;> exact v

/-- An explicit state transition in the paired frontier. Own marks the old endpoint consumed
by the new vertex on the other side. A missing choice on the other side opens slot zero. -/
def side {w : ℕ} (A B : Finset (Fin w)) (own other : Option (Fin w)) : Prop :=
  (∀ i, own=some i → i∈A) ∧
  (∀ i∈A, own≠some i → i.val+1<w) ∧
  ∀ j, j∈B ↔ (j.val=0 ∧ other=none) ∨ ∃ i∈A, own≠some i ∧ i.val+1=j.val

abbrev Witness {w : ℕ} (s t : Ordered w) :=
  {p : Option (Fin w) × Option (Fin w) //
    side s.2.1.val t.2.1.val p.1 p.2 ∧ side s.2.2.val t.2.2.val p.2 p.1}

noncomputable def transfer (w : ℕ) : Matrix (Ordered w) (Ordered w) ℚ :=
  fun s t => Nat.card (Witness s t)

def swapWitness {w : ℕ} (s t : Ordered w) : Witness (flip w s) (flip w t) ≃ Witness s t where
  toFun x := ⟨x.val.swap,x.property.2,x.property.1⟩
  invFun x := ⟨x.val.swap,x.property.2,x.property.1⟩
  left_inv _ := rfl
  right_inv _ := rfl

lemma symmetric (w : ℕ) (s t : Ordered w) : transfer w (flip w s) (flip w t)=transfer w s t := by
  unfold transfer
  exact_mod_cast Nat.card_congr (swapWitness s t)

noncomputable def representative (w : ℕ) (u : Orbit w) : Ordered w := (forget_onto w u).choose
lemma representative_class (w : ℕ) (u : Orbit w) : forget (representative w u)=u :=
  (forget_onto w u).choose_spec

noncomputable def folded (w : ℕ) : Matrix (Orbit w) (Orbit w) ℚ := by
  classical
  exact BandwidthLump.quotient forget (representative w) (transfer w)

lemma folded_entries (w n : ℕ) (i : Ordered w) :
    ((transfer w)^n) i (empty w) = ((folded w)^n) (forget i) (forget (empty w)) := by
  classical
  apply BandwidthLump.entry forget (representative w) (transfer w) _ (empty w) empty_singleton
  intro s u
  let r := representative w (forget s)
  have eq : forget r=forget s := representative_class _ _
  rcases (fiber r s).mp eq with hh|hh
  · change _ = BandwidthLump.fiberSum forget (transfer w) r u
    rw [hh]
  · change _ = BandwidthLump.fiberSum forget (transfer w) r u
    rw [hh]
    exact (BandwidthLump.flip_fiber forget (transfer w) (flip w)
      (fun x => forget_transpose x) (symmetric w) s u).symm

theorem width_ten_recurrence :
    ∃ c : Fin 92890 → ℚ, ∀ n,
      ((transfer 10)^(n+92890)) (empty 10) (empty 10) =
      ∑ j : Fin 92890, c j * ((transfer 10)^(n+j.val)) (empty 10) (empty 10) := by
  classical
  let u := forget (empty 10)
  let eq := Fintype.equivFinOfCardEq count_ten
  let E := Matrix.reindexAlgEquiv ℚ ℚ eq
  let T := E (folded 10)
  have val (k : ℕ) : (T^k) (eq u) (eq u) = ((transfer 10)^k) (empty 10) (empty 10) := by
    change (E (folded 10)^k) _ _ = _
    rw [←map_pow,folded_entries]
    change ((folded 10)^k) (eq.symm (eq u)) (eq.symm (eq u))=_
    simp [u]
  obtain ⟨c,h⟩ := BandwidthTransfer.entry_recurrence T (eq u) (eq u)
  refine ⟨c,fun n => ?_⟩
  simpa only [val] using h n

end BandwidthOrbits


namespace BandwidthOrbits
open Finset Matrix

/-- A walk keeps both choices at every step, so repeated edges retain their multiplicity. -/
def Walk (w : ℕ) : ℕ → Ordered w → Ordered w → Type
  | 0, s, t => PLift (s=t)
  | n+1, s, t => (u : Ordered w) × (Walk w n s u × Witness u t)

instance walkFinite (w n : ℕ) (s t : Ordered w) : Finite (Walk w n s t) := by
  classical
  induction n generalizing s t with
  | zero => dsimp [Walk];infer_instance
  | succ n ih =>
    change Finite ((u : Ordered w) × (Walk w n s u × Witness u t))
    infer_instance

theorem walk_card (w n : ℕ) (s t : Ordered w) :
    (Nat.card (Walk w n s t):ℚ)=((transfer w)^n) s t := by
  classical
  induction n generalizing s t with
  | zero =>
    rw [pow_zero,one_apply]
    by_cases h : s=t
    · subst t
      simp [Walk,Nat.card_eq_fintype_card]
    · haveI : IsEmpty (PLift (s=t)) := ⟨fun p => h p.down⟩
      simp [Walk,h]
  | succ n ih =>
    change (Nat.card ((u : Ordered w) × (Walk w n s u × Witness u t)):ℚ)=_
    rw [Nat.card_sigma,pow_succ,mul_apply]
    push_cast
    apply sum_congr rfl
    intro u _
    rw [Nat.card_prod,Nat.cast_mul,ih]
    rfl

end BandwidthOrbits


namespace BandwidthOrbits
open Finset

def crossed {n : ℕ} (σ : Equiv.Perm (Fin n)) (t : ℕ) : Finset (Fin n) :=
  (univ.filter fun i => i.val<t).filter fun i => t ≤ (σ i).val

def internal {n : ℕ} (σ : Equiv.Perm (Fin n)) (t : ℕ) : Finset (Fin n) :=
  (univ.filter fun i => i.val<t).filter fun i => (σ i).val<t

lemma mem_crossed {n t : ℕ} {σ : Equiv.Perm (Fin n)} {i : Fin n} :
    i ∈ crossed σ t ↔ i.val<t ∧ t ≤ (σ i).val := by simp [crossed]

lemma mem_internal {n t : ℕ} {σ : Equiv.Perm (Fin n)} {i : Fin n} :
    i ∈ internal σ t ↔ i.val<t ∧ (σ i).val<t := by simp [internal]

lemma balance {n : ℕ} (σ : Equiv.Perm (Fin n)) (t : ℕ) :
    (crossed σ t).card=(crossed σ.symm t).card := by
  have ii : (internal σ t).card=(internal σ.symm t).card := by
    apply card_bij (fun i _ => σ i)
    · intro i hi
      simpa [mem_internal,and_comm] using hi
    · intro _ _ _ _ h; exact σ.injective h
    · intro j hj
      refine ⟨σ.symm j,?_,by simp⟩
      simpa [mem_internal,and_comm] using hj
  have sizes (τ : Equiv.Perm (Fin n)) : (internal τ t).card+(crossed τ t).card =
      (univ.filter fun i : Fin n => i.val<t).card := by
    simpa [internal,crossed,not_lt] using
      (card_filter_add_card_filter_not (s:=univ.filter (fun i : Fin n => i.val<t)) (p:=fun i => (τ i).val<t))
  have first := sizes σ
  have second := sizes σ.symm
  omega

def Bounded {n : ℕ} (w : ℕ) (σ : Equiv.Perm (Fin n)) : Prop :=
  ∀ i, Nat.dist (σ i).val i.val ≤ w

lemma bounded_symm {n w : ℕ} {σ : Equiv.Perm (Fin n)} (hb : Bounded w σ) : Bounded w σ.symm := by
  intro i
  simpa only [Equiv.apply_symm_apply,Nat.dist_comm (σ.symm i).val i.val] using hb (σ.symm i)

lemma age_lt {n w t : ℕ} {σ : Equiv.Perm (Fin n)} (hb : Bounded w σ)
    {i : Fin n} (hi : i ∈ crossed σ t) : t-1-i.val < w := by
  obtain ⟨lo,up⟩ := mem_crossed.mp hi
  have d := hb i
  rw [Nat.dist_comm, Nat.dist_eq_sub_of_le (lo.le.trans up)] at d
  omega

/-- Unmatched endpoints are represented only by their ages at the current cut. -/
def mask {n : ℕ} (w : ℕ) (σ : Equiv.Perm (Fin n)) (t : ℕ) : Finset (Fin w) :=
  univ.filter fun a => ∃ i ∈ crossed σ t, i.val + a.val + 1=t

lemma mem_mask {n w t : ℕ} {σ : Equiv.Perm (Fin n)} {a : Fin w} :
    a ∈ mask w σ t ↔ ∃ i : Fin n, i.val<t ∧ t ≤ (σ i).val ∧ i.val+a.val+1=t := by
  simp only [mask,mem_filter,mem_univ,true_and,mem_crossed]
  constructor
  · rintro ⟨i,⟨h₁,h₂⟩,h₃⟩;exact ⟨i,h₁,h₂,h₃⟩
  · rintro ⟨i,h₁,h₂,h₃⟩;exact ⟨i,⟨h₁,h₂⟩,h₃⟩

lemma mask_card {n w : ℕ} (σ : Equiv.Perm (Fin n)) (t : ℕ) (hb : Bounded w σ) :
    (mask w σ t).card = (crossed σ t).card := by
  symm
  apply card_bij (fun i hi => (⟨t-1-i.val,age_lt hb hi⟩ : Fin w))
  · intro i hi
    obtain ⟨lo,up⟩ := mem_crossed.mp hi
    exact mem_mask.mpr ⟨i,lo,up,by dsimp;omega⟩
  · intro i hi j hj a
    have d := congrArg Fin.val a
    have ilo := (mem_crossed.mp hi).1
    have jlo := (mem_crossed.mp hj).1
    apply Fin.ext
    dsimp at d
    omega
  · intro a ha
    obtain ⟨i,lo,up,ix⟩ := mem_mask.mp ha
    refine ⟨i,mem_crossed.mpr ⟨lo,up⟩,Fin.ext ?_⟩
    dsimp;omega

def frontier {n w : ℕ} (σ : Equiv.Perm (Fin n)) (hb : Bounded w σ) (t : ℕ) : Ordered w :=
  let A := mask w σ t
  let B := mask w σ.symm t
  let k : Fin (w+1) := ⟨A.card,by have h := Finset.card_le_univ A;simpa using Nat.lt_succ_of_le h⟩
  have equal : B.card=A.card := by
    rw [mask_card _ _ hb,mask_card _ _ (bounded_symm hb),balance σ t]
  ⟨k,⟨A,by simp [k]⟩,⟨B,by simp [k,equal]⟩⟩

lemma state_ext {w : ℕ} {s t : Ordered w}
    (a : s.2.1.val=t.2.1.val) (b : s.2.2.val=t.2.2.val) : s=t := by
  rcases s with ⟨k,⟨A,Ak⟩,⟨B,Bk⟩⟩
  rcases t with ⟨l,⟨C,Cl⟩,⟨D,Dl⟩⟩
  change A=C at a
  change B=D at b
  subst C
  subst D
  have kl : k=l := Fin.ext ((mem_powersetCard.mp Ak).2.symm.trans (mem_powersetCard.mp Cl).2)
  subst l
  rfl

lemma ends {n w : ℕ} (σ : Equiv.Perm (Fin n)) (hb : Bounded w σ) :
    frontier σ hb 0=empty w ∧ frontier σ hb n=empty w := by
  have zero (τ : Equiv.Perm (Fin n)) : mask w τ 0=∅ := by ext a;simp [mem_mask]
  have finalMask (τ : Equiv.Perm (Fin n)) : mask w τ n=∅ := by
    ext a
    simp only [mem_mask,notMem_empty,iff_false]
    rintro ⟨i,_,h,_⟩
    exact (τ i).isLt.not_ge h
  constructor
  · exact state_ext (zero σ) (zero σ.symm)
  · exact state_ext (finalMask σ) (finalMask σ.symm)

end BandwidthOrbits


namespace BandwidthOrbits

/-- The earlier partner of this new row, when that partner already lies before the cut. -/
def back {w n : ℕ} (σ : Equiv.Perm (Fin n)) (hb : Bounded w σ) (v : Fin n) : Option (Fin w) :=
  if h : (σ v).val<v.val then
    some ⟨v.val-1-(σ v).val,by have b := hb v;rw [Nat.dist_eq_sub_of_le h.le] at b;omega⟩
  else none

lemma back_some {w n : ℕ} (σ : Equiv.Perm (Fin n)) (hb : Bounded w σ) (v : Fin n) (a : Fin w) :
    back σ hb v=some a ↔ (σ v).val+a.val+1=v.val := by
  unfold back
  split_ifs with h
  · rw [Option.some.injEq,Fin.ext_iff]
    dsimp
    omega
  · simp only [reduceCtorEq, false_iff]
    omega

lemma back_none {w n : ℕ} (σ : Equiv.Perm (Fin n)) (hb : Bounded w σ) (v : Fin n) :
    back σ hb v=none ↔ v.val ≤ (σ v).val := by
  unfold back
  split_ifs <;> simp_all

lemma cut_side {w n : ℕ} (σ : Equiv.Perm (Fin n)) (hb : Bounded w σ)
    (fixed : ∀ i, σ i ≠ i) (v : Fin n) :
    side (mask w σ v.val) (mask w σ (v.val+1))
      (back σ.symm (bounded_symm hb) v) (back σ hb v) := by
  let own := back σ.symm (bounded_symm hb) v
  have sel (i : Fin n) (a : Fin w) (old : i.val+a.val+1=v.val) :
      own=some a ↔ σ i=v := by
    rw [show own=some a ↔ _ from back_some σ.symm (bounded_symm hb) v a]
    constructor
    · intro e
      have h : σ.symm v=i := Fin.ext (by omega)
      simpa using (congrArg σ h).symm
    · intro e
      have h : i=σ.symm v := by rw [←e];simp
      rw [←h];exact old
  have future (i : Fin n) (a : Fin w) (old : i.val+a.val+1=v.val)
      (high : v.val ≤ (σ i).val) (rem : own ≠ some a) : v.val < (σ i).val := by
    by_contra! hh
    exact rem ((sel i a old).mpr (Fin.ext (le_antisymm hh high)))
  constructor
  · intro a ha
    have e := (back_some σ.symm (bounded_symm hb) v a).mp ha
    exact mem_mask.mpr ⟨σ.symm v,by omega,by simp,e⟩
  constructor
  · intro a ha rem
    obtain ⟨i,cut,high,old⟩ := mem_mask.mp ha
    have after := future i a old high rem
    have b := hb i
    rw [Nat.dist_eq_sub_of_le_right (cut.le.trans high)] at b
    omega
  · intro j
    constructor
    · intro hj
      obtain ⟨i,below,high,age⟩ := mem_mask.mp hj
      by_cases eq : i=v
      · subst i
        exact Or.inl ⟨by omega,(back_none σ hb v).mpr (by omega)⟩
      · have low : i.val<v.val := by
          have ne : i.val ≠ v.val := fun h => eq (Fin.ext h)
          omega
        let a : Fin w := ⟨j.val-1,by have h := j.isLt;omega⟩
        have old : i.val+a.val+1=v.val := by dsimp [a];omega
        have hA : a ∈ mask w σ v.val := mem_mask.mpr ⟨i,low,by omega,old⟩
        have keep : own ≠ some a := by
          intro choose
          have e := (sel i a old).mp choose
          rw [e] at high
          omega
        exact Or.inr ⟨a,hA,keep,by dsimp [a];omega⟩
    · rintro (⟨zero,noOld⟩|⟨a,ha,keep,next⟩)
      · have high := (back_none σ hb v).mp noOld
        have ne : (σ v).val ≠ v.val := fun e => fixed v (Fin.ext e)
        exact mem_mask.mpr ⟨v,by omega,by omega,by omega⟩
      · obtain ⟨i,lo,high,old⟩ := mem_mask.mp ha
        have later := future i a old high keep
        exact mem_mask.mpr ⟨i,by omega,by omega,by omega⟩

def cutWitness {w n : ℕ} (σ : Equiv.Perm (Fin n)) (hb : Bounded w σ) (hf : ∀ i, σ i≠i) (v : Fin n) :
    Witness (frontier σ hb v.val) (frontier σ hb (v.val+1)) := by
  have hsym (i : Fin n) : σ.symm i≠i := by
    intro eq
    apply hf i
    simpa using (congrArg σ eq).symm
  exact ⟨⟨back σ.symm (bounded_symm hb) v,back σ hb v⟩,cut_side σ hb hf v,
    cut_side σ.symm (bounded_symm hb) hsym v⟩

def tracePrefix {w n : ℕ} (σ : Equiv.Perm (Fin n)) (hb : Bounded w σ) (hf : ∀ i, σ i≠i) :
    (t : ℕ) → (ht : t ≤ n) → Walk w t (frontier σ hb 0) (frontier σ hb t)
  | 0, _ => ⟨rfl⟩
  | t+1, ht => ⟨frontier σ hb t,
      tracePrefix σ hb hf t (by omega),cutWitness σ hb hf ⟨t,by omega⟩⟩

def encode {w n : ℕ} (σ : Equiv.Perm (Fin n)) (hb : Bounded w σ) (hf : ∀ i, σ i≠i) :
    Walk w n (empty w) (empty w) := by
  have v := tracePrefix σ hb hf n le_rfl
  simpa only [(ends σ hb).1,(ends σ hb).2] using v

end BandwidthOrbits


namespace BandwidthOrbits
open Finset

abbrev Marks (w : ℕ) := Option (Fin w) × Option (Fin w)

def markAt {w : ℕ} : {n : ℕ} → {s t : Ordered w} → Walk w n s t → ℕ → Marks w
  | 0, _, _, _, _ => (none,none)
  | n+1, _, _, ⟨_,old,e⟩, i => if i=n then e.val else markAt old i

def stateAt {w : ℕ} : {n : ℕ} → {s t : Ordered w} → Walk w n s t → ℕ → Ordered w
  | 0, s, _, _, _ => s
  | n+1, _, t, ⟨_,old,_⟩, i => if i=n+1 then t else stateAt old i

lemma initially {w n : ℕ} {s t : Ordered w} (x : Walk w n s t) : stateAt x 0=s := by
  induction n generalizing s t with
  | zero => rfl
  | succ n ih => rcases x with ⟨u,x,e⟩;simp [stateAt,ih]

lemma finallyAt {w n : ℕ} {s t : Ordered w} (x : Walk w n s t) : stateAt x n=t := by
  cases n with
  | zero => exact x.down
  | succ n => rcases x with ⟨u,x,e⟩;simp [stateAt]

lemma state_step {w n : ℕ} {s t : Ordered w} (x : Walk w n s t) (i : ℕ) (hi : i<n) :
    ∃ e : Witness (stateAt x i) (stateAt x (i+1)), e.val=markAt x i := by
  induction n generalizing s t with
  | zero => omega
  | succ n ih =>
    rcases x with ⟨u,old,e⟩
    let X : Walk w (n+1) s t := ⟨u,old,e⟩
    change ∃ f : Witness (stateAt X i) (stateAt X (i+1)), f.val=markAt X i
    by_cases eq : i=n
    · subst i
      have s0 : stateAt X n=u := by simp [X,stateAt,finallyAt]
      have s1 := finallyAt X
      have mark : markAt X n=e.val := by simp [X,markAt]
      rw [s0,s1,mark]
      exact ⟨e,rfl⟩
    · have s0 : stateAt X i=stateAt old i := by simp [X,stateAt,show i≠n+1 by omega]
      have s1 : stateAt X (i+1)=stateAt old (i+1) := by simp [X,stateAt,eq]
      have mark : markAt X i=markAt old i := by simp [X,markAt,eq]
      rw [s0,s1,mark]
      exact ih old (by omega)

lemma next_unique {w : ℕ} {s t u : Ordered w} (e : Witness s t) (f : Witness s u)
    (h : e.val=f.val) : t=u := by
  apply state_ext
  · ext j
    rw [e.property.1.2.2 j,f.property.1.2.2 j,h]
  · ext j
    rw [e.property.2.2.2 j,f.property.2.2.2 j,h]

lemma paths_determined {w n : ℕ} {s t u : Ordered w} (x : Walk w n s t) (y : Walk w n s u)
    (h : ∀ i < n, markAt x i=markAt y i) :
    (⟨t,x⟩ : (z : Ordered w) × Walk w n s z) = ⟨u,y⟩ := by
  induction n generalizing t u with
  | zero =>
    have xt := x.down
    have yu := y.down
    subst t;subst u
    have xy : x=y := Subsingleton.elim (α:=PLift (s=s)) x y
    rw [xy]
  | succ n ih =>
    rcases x with ⟨a,X,e⟩
    rcases y with ⟨b,Y,f⟩
    have h0 : ∀ i < n, markAt X i=markAt Y i := by
      intro i hi
      simpa only [markAt,if_neg (Nat.ne_of_lt hi)] using h i (by omega)
    have pre := ih X Y h0
    cases pre
    have last : e.val=f.val := by simpa [markAt] using h n (by omega)
    have dest := next_unique e f last
    subst u
    have ef : e=f := Subtype.ext last
    subst f
    rfl

end BandwidthOrbits


namespace BandwidthOrbits
open Finset

/-- At a cut k, endpoint i is represented by the unique age a with i+a+1=k. -/
def pending {w : ℕ} (S : Finset (Fin w)) (k i : ℕ) : Prop :=
  ∃ a∈S, i+a.val+1=k

def hits {w : ℕ} (p : Option (Fin w)) (k i : ℕ) : Prop := ∃ a : Fin w, p=some a ∧ i+a.val+1=k

lemma earlier_pending {w k i : ℕ} {S : Finset (Fin w)} (h : pending S k i) : i<k := by
  obtain ⟨a,_,eq⟩ := h
  omega

lemma hit_pending {w k i : ℕ} {S T : Finset (Fin w)} {p q : Option (Fin w)}
    (step : side S T p q) (h : hits p k i) : pending S k i := by
  obtain ⟨a,h,old⟩ := h
  exact ⟨a,step.1 a h,old⟩

lemma pending_succ {w k i : ℕ} (hw : 0 < w) {S T : Finset (Fin w)} {p q : Option (Fin w)}
    (step : side S T p q) :
    pending T (k+1) i ↔ (i=k ∧ q=none) ∨ (pending S k i ∧ ¬hits p k i) := by
  constructor
  · rintro ⟨b,hb,age⟩
    rcases (step.2.2 b).mp hb with h|⟨a,ha,rem,ab⟩
    · exact Or.inl ⟨by omega,h.2⟩
    · have old : i+a.val+1=k := by omega
      refine Or.inr ⟨⟨a,ha,old⟩,?_⟩
      rintro ⟨a',ch,old'⟩
      have eq : a=a' := Fin.ext (by omega)
      exact rem (eq ▸ ch)
  · rintro (⟨rfl,qnone⟩|⟨⟨a,ha,old⟩,nohit⟩)
    · let z : Fin w := ⟨0,hw⟩
      exact ⟨z,(step.2.2 z).mpr (Or.inl ⟨rfl,qnone⟩),by simp [z]⟩
    · have rem : p≠some a := fun h => nohit ⟨a,h,old⟩
      let b : Fin w := ⟨a.val+1,step.2.1 a ha rem⟩
      exact ⟨b,(step.2.2 b).mpr (Or.inr ⟨a,ha,rem,rfl⟩),by dsimp [b];omega⟩

noncomputable def hitCount {w : ℕ} (p : ℕ → Option (Fin w)) (k i : ℕ) : ℕ := by
  classical
  exact ((range k).filter fun j => hits (p j) j i).card

lemma hitCount_succ {w : ℕ} (p : ℕ → Option (Fin w)) (k i : ℕ) [Decidable (hits (p k) k i)] :
    hitCount p (k+1) i = hitCount p k i + if hits (p k) k i then 1 else 0 := by
  classical
  by_cases h : hits (p k) k i <;> simp [hitCount,range_add_one,filter_insert,h]

/-- Along a closed path, each endpoint opened at its birth is consumed exactly once. -/
theorem lifetime {w n : ℕ} (hw : 0 < w) (S : ℕ → Finset (Fin w)) (p q : ℕ → Option (Fin w))
    (first : S 0=∅) (last : S n=∅) (steps : ∀ k < n, side (S k) (S (k+1)) (p k) (q k))
    (i : ℕ) (hi : i<n) : hitCount p n i=if q i=none then 1 else 0 := by
  classical
  have audit (k : ℕ) (hk : k ≤ n) :
      hitCount p k i+(if pending (S k) k i then 1 else 0) =
      if i<k ∧ q i=none then 1 else 0 := by
    induction k with
    | zero => simp [hitCount,first,pending]
    | succ k ih =>
      have old := ih (by omega)
      have step := steps k (by omega)
      rw [hitCount_succ]
      by_cases eq : i=k
      · subst i
        have no : ¬pending (S k) k k := fun h => (Nat.lt_irrefl k) (earlier_pending h)
        have nh : ¬hits (p k) k k := fun h => no (hit_pending step h)
        have fate := pending_succ (k:=k) (i:=k) hw step
        simp only [no,nh,if_false,add_zero,lt_self_iff_false,false_and] at old
        simp [fate,no,nh,old]
      · have lt : i<k+1 ↔ i<k := by omega
        have fate := pending_succ (k:=k) (i:=i) hw step
        by_cases hit : hits (p k) k i
        · have occ := hit_pending step hit
          simp only [occ,if_true] at old
          simpa [fate,hit,eq,lt] using old
        · simpa [fate,hit,eq,lt] using old
  have eq := audit n le_rfl
  simpa [last,pending,hi] using eq

end BandwidthOrbits


namespace BandwidthOrbits
open Finset

lemma valid_ages {w n : ℕ} (S : ℕ → Finset (Fin w)) (p q : ℕ → Option (Fin w))
    (first : S 0=∅) (steps : ∀ k < n, side (S k) (S (k+1)) (p k) (q k)) :
    ∀ k ≤ n, ∀ a∈S k, a.val<k := by
  intro k
  induction k with
  | zero => simp [first]
  | succ k ih =>
    intro hk a ha
    have st := steps k (by omega)
    rcases (st.2.2 a).mp ha with z|⟨b,hb,_,ix⟩
    · omega
    · have lt := ih (by omega) b hb
      omega

def link {w : ℕ} (p q : ℕ → Option (Fin w)) (i j : ℕ) : Prop :=
  hits (q i) i j ∨ hits (p j) j i

lemma link_bounds {w : ℕ} {p q : ℕ → Option (Fin w)} {i j : ℕ} (h : link p q i j) :
    i≠j ∧ Nat.dist j i ≤ w := by
  rcases h with ⟨a,_,v⟩|⟨a,_,v⟩
  · rw [Nat.dist_eq_sub_of_le (by omega)]
    have b := a.isLt
    omega
  · rw [Nat.dist_eq_sub_of_le_right (by omega)]
    have b := a.isLt
    omega

lemma partner_unique {w n : ℕ} (hw : 0 < w) (S : ℕ → Finset (Fin w)) (p q : ℕ → Option (Fin w))
    (first : S 0=∅) (last : S n=∅) (steps : ∀ k < n, side (S k) (S (k+1)) (p k) (q k))
    (age : ∀ k < n, ∀ a, q k=some a → a.val<k) (i : Fin n) :
    ∃! j : Fin n, link p q i.val j.val := by
  classical
  let F := (range n).filter (fun j => hits (p j) j i.val)
  have audit := lifetime hw S p q first last steps i.val i.isLt
  change F.card = _ at audit
  have mem (j : ℕ) : j ∈ F ↔ j<n ∧ hits (p j) j i.val := by simp [F]
  cases choice : q i.val with
  | none =>
    have one : F.card=1 := by simpa [choice] using audit
    obtain ⟨j,hj⟩ := card_eq_one.mp one
    have inF : j∈F := by rw [hj];simp
    obtain ⟨low,witness⟩ := (mem j).mp inF
    refine ⟨⟨j,low⟩,Or.inr witness,?_⟩
    intro y hy
    rcases hy with ⟨a,ha,_⟩|hit
    · rw [choice] at ha;contradiction
    · have belongs := (mem y.val).mpr ⟨y.isLt,hit⟩
      rw [hj,mem_singleton] at belongs
      exact Fin.ext belongs
  | some a =>
    have zero : F.card=0 := by simpa [choice] using audit
    have empty := card_eq_zero.mp zero
    have aged := age i.val i.isLt a choice
    let j : Fin n := ⟨i.val-1-a.val,by have h := i.isLt;omega⟩
    have old : j.val+a.val+1=i.val := by dsimp [j];omega
    refine ⟨j,Or.inl ⟨a,choice,old⟩,?_⟩
    intro y hy
    rcases hy with ⟨b,chosen,align⟩|hit
    · rw [choice,Option.some.injEq] at chosen
      subst b
      apply Fin.ext
      omega
    · have belongs := (mem y.val).mpr ⟨y.isLt,hit⟩
      rw [empty] at belongs
      exact False.elim (notMem_empty _ belongs)

abbrev Closed (w n : ℕ) := Walk w n (empty w) (empty w)
def leftMark {w n : ℕ} (x : Closed w n) (i : ℕ) := (markAt x i).1
def rightMark {w n : ℕ} (x : Closed w n) (i : ℕ) := (markAt x i).2

theorem path_facts {w n : ℕ} (hw : 0 < w) (x : Closed w n) :
    ((∀ k < n, ∀ a, leftMark x k=some a → a.val<k) ∧
      (∀ k < n, ∀ a, rightMark x k=some a → a.val<k)) ∧
    (∀ i : Fin n, ∃! j : Fin n, link (leftMark x) (rightMark x) i.val j.val) ∧
    (∀ j : Fin n, ∃! i : Fin n, link (leftMark x) (rightMark x) i.val j.val) := by
  let A (i : ℕ) := (stateAt x i).2.1.val
  let B (i : ℕ) := (stateAt x i).2.2.val
  have A0 : A 0=∅ := congrArg (fun s : Ordered w => s.2.1.val) (initially x)
  have B0 : B 0=∅ := congrArg (fun s : Ordered w => s.2.2.val) (initially x)
  have An : A n=∅ := congrArg (fun s : Ordered w => s.2.1.val) (finallyAt x)
  have Bn : B n=∅ := congrArg (fun s : Ordered w => s.2.2.val) (finallyAt x)
  have both (i : ℕ) (hi : i<n) : side (A i) (A (i+1)) (leftMark x i) (rightMark x i) ∧
      side (B i) (B (i+1)) (rightMark x i) (leftMark x i) := by
    obtain ⟨e,he⟩ := state_step x i hi
    simpa only [A,B,leftMark,rightMark,←he] using e.property
  have aa := fun k hk => (both k hk).1
  have bb := fun k hk => (both k hk).2
  have ageA (k : ℕ) (hk : k<n) (a : Fin w) (c : leftMark x k=some a) : a.val<k :=
    valid_ages A _ _ A0 aa k hk.le a ((aa k hk).1 a c)
  have ageB (k : ℕ) (hk : k<n) (a : Fin w) (c : rightMark x k=some a) : a.val<k :=
    valid_ages B _ _ B0 bb k hk.le a ((bb k hk).1 a c)
  refine ⟨⟨ageA,ageB⟩,partner_unique hw A _ _ A0 An aa ageB,?_⟩
  intro j
  have un := partner_unique hw B _ _ B0 Bn bb ageA j
  simpa only [link,or_comm] using un

end BandwidthOrbits


namespace BandwidthOrbits

abbrev Admissible (w n : ℕ) := {σ : Equiv.Perm (Fin n) // Bounded w σ ∧ ∀ i, σ i≠i}

noncomputable def mate {w n : ℕ} (hw : 0 < w) (x : Closed w n) (i : Fin n) : Fin n :=
  ((path_facts hw x).2.1 i).choose

lemma mate_eq {w n : ℕ} (hw : 0 < w) (x : Closed w n) (i j : Fin n) :
    mate hw x i=j ↔ link (leftMark x) (rightMark x) i.val j.val := by
  have u := (path_facts hw x).2.1 i
  have good : link (leftMark x) (rightMark x) i.val (mate hw x i).val := u.choose_spec.1
  constructor
  · rintro rfl
    exact good
  · intro hj
    exact u.unique good hj

noncomputable def readPerm {w n : ℕ} (hw : 0 < w) (x : Closed w n) : Equiv.Perm (Fin n) :=
  Equiv.ofBijective (mate hw x) (by
    constructor
    · intro i j eq
      have h := (path_facts hw x).2.2 (mate hw x i)
      exact h.unique ((mate_eq hw x _ _).mp rfl) ((mate_eq hw x _ _).mp eq.symm)
    · intro j
      obtain ⟨i,hi,_⟩ := (path_facts hw x).2.2 j
      exact ⟨i,(mate_eq hw x i j).mpr hi⟩)

noncomputable def decode {w n : ℕ} (hw : 0 < w) (x : Closed w n) : Admissible w n := by
  let σ := readPerm hw x
  have good (i : Fin n) : link (leftMark x) (rightMark x) i.val (σ i).val := (mate_eq hw x _ _).mp rfl
  refine ⟨σ,fun i => (link_bounds (good i)).2,?_⟩
  intro i h
  exact (link_bounds (good i)).1 (congrArg Fin.val h.symm)

/-- A row's earlier-partner choice is uniquely determined by its actual mate. -/
lemma read_back {w n : ℕ} (σ : Equiv.Perm (Fin n)) (hb : Bounded w σ)
    (p q : ℕ → Option (Fin w)) (law : ∀ i j : Fin n, σ i=j ↔ link p q i.val j.val)
    (age : ∀ k < n, ∀ a, q k=some a → a.val<k) (i : Fin n) : back σ hb i=q i.val := by
  cases qval : q i.val with
  | none =>
    apply (back_none σ hb i).mpr
    rcases (law i (σ i)).mp rfl with ⟨a,ha,_⟩|⟨a,_,h⟩
    · rw [qval] at ha;contradiction
    · omega
  | some a =>
    have av := age i.val i.isLt a qval
    let j : Fin n := ⟨i.val-1-a.val,by have h := i.isLt;omega⟩
    have id : j.val+a.val+1=i.val := by dsimp [j];omega
    have eq := (law i j).mpr (Or.inl ⟨a,qval,id⟩)
    apply (back_some σ hb i a).mpr
    rwa [eq]

lemma decoded_choices {w n : ℕ} (hw : 0 < w) (x : Closed w n) (i : Fin n) :
    let σ := (decode hw x).val
    let hb := (decode hw x).property.1
    (back σ.symm (bounded_symm hb) i, back σ hb i)=markAt x i.val := by
  let σ := (decode hw x).val
  let hb := (decode hw x).property.1
  have law : ∀ i j : Fin n, σ i=j ↔ link (leftMark x) (rightMark x) i.val j.val := mate_eq hw x
  have rev : ∀ i j : Fin n, σ.symm i=j ↔ link (rightMark x) (leftMark x) i.val j.val := by
    intro i j
    rw [Equiv.symm_apply_eq,eq_comm,law]
    exact or_comm
  have age := (path_facts hw x).1
  apply Prod.ext
  · exact read_back σ.symm (bounded_symm hb) _ _ rev age.1 i
  · exact read_back σ hb _ _ law age.2 i

end BandwidthOrbits


namespace BandwidthOrbits

def moveWalk {w n : ℕ} {s t s' t' : Ordered w} (hs : s=s') (ht : t=t') (x : Walk w n s t) :
    Walk w n s' t' := hs ▸ ht ▸ x

lemma move_mark {w n : ℕ} {s t s' t' : Ordered w} (hs : s=s') (ht : t=t')
    (x : Walk w n s t) (i : ℕ) : markAt (moveWalk hs ht x) i=markAt x i := by
  subst s';subst t';rfl

def writePerm {w n : ℕ} (σ : Equiv.Perm (Fin n)) (hb : Bounded w σ) (hf : ∀ i, σ i≠i) :
    Walk w n (empty w) (empty w) :=
  moveWalk (ends σ hb).1 (ends σ hb).2 (tracePrefix σ hb hf n le_rfl)

lemma prefix_mark {w n : ℕ} (σ : Equiv.Perm (Fin n)) (hb : Bounded w σ) (hf : ∀ i, σ i≠i)
    (i : Fin n) (t : ℕ) (ht : t ≤ n) (hi : i.val<t) :
    markAt (tracePrefix σ hb hf t ht) i.val=(back σ.symm (bounded_symm hb) i,back σ hb i) := by
  induction t with
  | zero => omega
  | succ t ih =>
    change (if i.val=t then _ else markAt (tracePrefix σ hb hf t _) i.val) = _
    by_cases eq : i.val=t
    · rw [if_pos eq]
      have v : (⟨t,by omega⟩ : Fin n)=i := Fin.ext eq.symm
      change (back σ.symm (bounded_symm hb) ⟨t,_⟩, back σ hb ⟨t,_⟩) = _
      rw [v]
    · rw [if_neg eq]
      exact ih (by omega) (by omega)

lemma write_mark {w n : ℕ} (σ : Equiv.Perm (Fin n)) (hb : Bounded w σ) (hf : ∀ i, σ i≠i)
    (i : Fin n) : markAt (writePerm σ hb hf) i.val = (back σ.symm (bounded_symm hb) i,back σ hb i) := by
  rw [writePerm,move_mark]
  exact prefix_mark _ _ _ _ _ _ i.isLt

end BandwidthOrbits


namespace BandwidthOrbits
open Finset OMA.S_oeis_a259783

private lemma back_hits {w n : ℕ} (σ : Equiv.Perm (Fin n)) (hb : Bounded w σ) (i j : Fin n) :
    hits (back σ hb i) i.val j.val ↔ σ i=j ∧ j.val < i.val := by
  constructor
  · rintro ⟨a,ha,old⟩
    have tied := (back_some σ hb i a).mp ha
    exact ⟨Fin.ext (by omega),by omega⟩
  · rintro ⟨eq,old⟩
    cases pick : back σ hb i with
    | none =>
      have late := (back_none σ hb i).mp pick
      rw [eq] at late
      omega
    | some a =>
      have tied := (back_some σ hb i a).mp pick
      rw [eq] at tied
      exact ⟨a,rfl,tied⟩

lemma written_links {w n : ℕ} (σ : Equiv.Perm (Fin n)) (hb : Bounded w σ) (hf : ∀ i, σ i≠i)
    (i j : Fin n) : link (leftMark (writePerm σ hb hf)) (rightMark (writePerm σ hb hf)) i.val j.val
      ↔ σ i=j := by
  unfold link leftMark rightMark
  rw [write_mark σ hb hf i,write_mark σ hb hf j]
  simp only [back_hits,Equiv.symm_apply_eq]
  constructor
  · rintro (⟨h,_⟩|⟨h,_⟩)
    · exact h
    · exact h.symm
  · intro eq
    have ne : i.val≠j.val := fun h => hf i (eq.trans (Fin.ext h).symm)
    rcases lt_or_gt_of_ne ne with lo|hi
    · exact Or.inr ⟨eq.symm,lo⟩
    · exact Or.inl ⟨eq,hi⟩

/-- Closed frontier walks, including all edge multiplicities, biject with bounded derangements. -/
noncomputable def equivalence (w n : ℕ) (hw : 0 < w) : Admissible w n ≃ Closed w n where
  toFun σ := writePerm σ.val σ.property.1 σ.property.2
  invFun x := decode hw x
  left_inv σ := by
    apply Subtype.ext
    apply Equiv.ext
    intro i
    change mate hw (writePerm σ.val σ.property.1 σ.property.2) i=σ.val i
    apply (mate_eq hw _ _ _).mpr
    exact (written_links σ.val σ.property.1 σ.property.2 i _).mpr rfl
  right_inv x := by
    let v := decode hw x
    let y := writePerm v.val v.property.1 v.property.2
    have marks (i : ℕ) (hi : i<n) : markAt y i=markAt x i := by
      let j : Fin n := ⟨i,hi⟩
      exact (write_mark v.val v.property.1 v.property.2 j).trans (decoded_choices hw x j)
    have e := paths_determined y x marks
    exact eq_of_heq (Sigma.mk.inj_iff.mp e).2

lemma counted (n : ℕ) : Nat.card (Admissible 10 n)=sequence n := by
  classical
  let F := (univ : Finset (Equiv.Perm (Fin n))).filter fun σ =>
    ∀ i, σ i≠i ∧ Nat.dist (σ i).val i.val ≤ 10
  let e : Admissible 10 n ≃ ↥F :=
    { toFun := fun σ => ⟨σ.val,mem_filter.mpr ⟨mem_univ _,fun i => ⟨σ.property.2 i,σ.property.1 i⟩⟩⟩
      invFun := fun σ => ⟨σ.val,fun i => ((mem_filter.mp σ.property).2 i).2,
        fun i => ((mem_filter.mp σ.property).2 i).1⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  calc
    Nat.card (Admissible 10 n)=Nat.card ↥F := Nat.card_congr e
    _ = F.card := by simp [Nat.card_eq_fintype_card]
    _ = sequence n := by
      unfold OMA.S_oeis_a259783.sequence
      apply congrArg Finset.card
      ext σ
      simp [F]

lemma actual_entry (n : ℕ) : (sequence n:ℚ)=((transfer 10)^n) (empty 10) (empty 10) := by
  rw [←counted, Nat.card_congr (equivalence 10 n (by decide))]
  exact walk_card 10 n (empty 10) (empty 10)

/-- The target counts have the conjectured upper recurrence from the empty permutation onward. -/
theorem actual_recurrence : HasRecurrence 92890 0 := by
  obtain ⟨c,law⟩ := width_ten_recurrence
  refine ⟨c,fun n _ => ?_⟩
  simpa only [actual_entry] using law n

end BandwidthOrbits

theorem OMA.solution : OMA.R_oeis_a259783_R1.H1 :=
  BandwidthOrbits.actual_recurrence
