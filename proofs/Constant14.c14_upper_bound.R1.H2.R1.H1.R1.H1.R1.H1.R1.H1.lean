import OMAReductions.R_Constant14_c14_upper_bound_R1_H2_R1_H1_R1_H1_R1_H1_R1
import Mathlib

/-!
# Closure under set operations in a model of ZF

The construction uses the Tarski evaluation and basic model lemmas of Narden91's
Constant14 reductions. Absoluteness of the minimal inductive set uses the argument
of Narden91 and KevinBigham in `Constant14.c14_le_20.R1.H1.R1.H2`.
-/

open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory
open scoped Classical

namespace OMA.Constant14Step

open private exTv exEv ev_eq_raw ev_all ev_exs ev_and ev_or ev_imp ev_iff ev_neg
  ev_ballMem ev_bexsMem ev_existsUnique ev_eq_op ev_mem_op ev_subst ev_rew tv_bvar ev_congr
  zf_empty zf_ext zf_pair zf_union zf_sep zf_rep zf_found kpair_exists kpair_uniq
  kpair_inj kpair_eval_iff no_self_mem no_two_cycle exIsOrd ord_empty ord_mem ord_trichotomy ord_subset_le
  ev_isEmpty ev_isSucc exIsWO ord_succ ord_cases
  from OMAReductions.R_Constant14_c14_upper_bound_R1_H2_R1_H1_R1_H1_R1_H1_R1

open private zf_power zf_inf
  from OMAReductions.R_Constant14_c14_upper_bound_R1_H2_R1_H1_R1_H1_R1

private structure Model where
  V : Type
  mem : V → V → Prop
  sat : ∀ ψ ∈ 𝗭𝗙, exEv.choose mem Fin.elim0 Empty.elim ψ

private instance : CoeSort Model Type := ⟨Model.V⟩
private instance (M : Model) : Membership M M := ⟨fun b a => M.mem a b⟩

variable {M : Model}

private abbrev Holds (M : Model) {n : ℕ} (e : Fin n → M) (φ : SetTheorySemisentence n) : Prop :=
  exEv.choose M.mem e Empty.elim φ

private theorem extensionality {x y : M} (h : ∀ z : M, z ∈ x ↔ z ∈ y) : x = y :=
  (zf_ext M.sat x y).mpr h

private noncomputable def zero (M : Model) : M := (zf_empty M.sat).choose

@[local simp] private theorem not_mem_zero (x : M) : x ∉ zero M :=
  (zf_empty M.sat).choose_spec x

private noncomputable def pair (x y : M) : M := (zf_pair M.sat x y).choose

@[local simp] private theorem mem_pair (x y z : M) : z ∈ pair x y ↔ z = x ∨ z = y :=
  (zf_pair M.sat x y).choose_spec z

private noncomputable def join (x : M) : M := (zf_union M.sat x).choose

@[local simp] private theorem mem_join (x z : M) : z ∈ join x ↔ ∃ w : M, w ∈ x ∧ z ∈ w :=
  (zf_union M.sat x).choose_spec z

private noncomputable def upair (x y : M) : M := join (pair x y)

@[local simp] private theorem mem_upair (x y z : M) : z ∈ upair x y ↔ z ∈ x ∨ z ∈ y := by
  simp [upair]

private noncomputable def add (x s : M) : M := upair (pair x x) s

@[local simp] private theorem mem_add (x s z : M) : z ∈ add x s ↔ z = x ∨ z ∈ s := by
  simp [add]

private noncomputable def kp (x y : M) : M := pair (pair x x) (pair x y)

@[local simp] private theorem holds_kpair (q x y : M) : Holds M ![q,x,y] kpair.dfn ↔ q = kp x y := by
  have h : Holds M ![kp x y,x,y] kpair.dfn := by
    apply (kpair_eval_iff M.sat _ _ _).mpr
    exact ⟨pair x x, pair x y, fun w => (mem_pair x x w).trans or_self_iff,
      mem_pair x y, mem_pair _ _⟩
  exact ⟨fun g => kpair_uniq M.sat g h, fun e => e.symm ▸ h⟩

private theorem kp_inj {x y a b : M} (h : kp x y = kp a b) : x = a ∧ y = b := by
  exact kpair_inj M.sat ((holds_kpair (kp x y) x y).mpr rfl) ((holds_kpair (kp x y) a b).mpr h)

private def En (R a b : M) : Prop := kp a b ∈ R

private def enF : SetTheorySemisentence 3 := “R a b. ∃ q ∈ R, !kpair.dfn q a b”

private theorem sep {n : ℕ} (φ : SetTheorySemisentence (n + 1)) (e : Fin n → M) (X : M) :
    ∃ Y : M, ∀ x : M, x ∈ Y ↔ x ∈ X ∧ Holds M (x :> e) φ := by
  let ε : ℕ → M := fun i => if h : i < n then e ⟨i, h⟩ else zero M
  let ρ : Rew ℒₛₑₜ Empty (n + 1) ℕ 1 :=
    Rew.bind ((#0 : Semiterm ℒₛₑₜ ℕ 1) :> fun i : Fin n => &i.val) Empty.elim
  obtain ⟨Y, hY⟩ := zf_sep M.sat (ρ ▹ φ) ε X
  refine ⟨Y, fun x => (hY x).trans (and_congr_right fun _ => ?_)⟩
  rw [ev_rew]
  apply ev_congr
  · funext i
    cases i using Fin.cases with
    | zero => exact tv_bvar _ _ _
    | succ i =>
      change exTv.choose ![x] ε (&i.val) = e i
      rw [exTv.choose_spec.2]
      simp [ε, i.isLt]
  · exact Subsingleton.elim _ _

private theorem rep {n : ℕ} (φ : SetTheorySemisentence (n + 2)) (e : Fin n → M)
    (h : ∀ x : M, ∃! y : M, Holds M (x :> y :> e) φ) (X : M) :
    ∃ Y : M, ∀ y : M, y ∈ Y ↔ ∃ x : M, x ∈ X ∧ Holds M (x :> y :> e) φ := by
  let ε : ℕ → M := fun i => if h : i < n then e ⟨i, h⟩ else zero M
  let ρ : Rew ℒₛₑₜ Empty (n + 2) ℕ 2 :=
    Rew.bind ((#0 : Semiterm ℒₛₑₜ ℕ 2) :> #1 :> fun i : Fin n => &i.val) Empty.elim
  have H (x y : M) : exEv.choose M.mem ![x,y] ε (ρ ▹ φ) ↔ Holds M (x :> y :> e) φ := by
    rw [ev_rew]
    apply ev_congr
    · funext i
      cases i using Fin.cases with
      | zero => exact tv_bvar _ _ _
      | succ i =>
        cases i using Fin.cases with
        | zero => exact tv_bvar _ _ _
        | succ i =>
          change exTv.choose ![x,y] ε (&i.val) = e i
          rw [exTv.choose_spec.2]
          simp [ε, i.isLt]
    · exact Subsingleton.elim _ _
  obtain ⟨Y, hY⟩ := zf_rep M.sat (ρ ▹ φ) ε (fun x => (existsUnique_congr (H x ·)).mpr (h x)) X
  exact ⟨Y, fun y => (hY y).trans (exists_congr fun x => and_congr_right fun _ => H x y)⟩

private theorem ev_app1 {m : ℕ} (e : Fin m → M) (φ : SetTheorySemisentence 1)
    (i0 : Fin m) : Holds M e (φ ⇜ ![#i0]) ↔ Holds M ![e i0] φ := by
  unfold Holds
  rw [ev_subst]
  apply ev_congr
  · funext i
    fin_cases i; exact tv_bvar _ _ _
  · rfl

private theorem ev_app2 {m : ℕ} (e : Fin m → M) (φ : SetTheorySemisentence 2)
    (i0 i1 : Fin m) : Holds M e (φ ⇜ ![#i0, #i1]) ↔ Holds M ![e i0, e i1] φ := by
  unfold Holds
  rw [ev_subst]
  apply ev_congr
  · funext i
    fin_cases i <;> exact tv_bvar _ _ _
  · rfl

private theorem ev_app3 {m : ℕ} (e : Fin m → M) (φ : SetTheorySemisentence 3)
    (i0 i1 i2 : Fin m) : Holds M e (φ ⇜ ![#i0, #i1, #i2]) ↔ Holds M ![e i0, e i1, e i2] φ := by
  unfold Holds
  rw [ev_subst]
  apply ev_congr
  · funext i
    fin_cases i <;> exact tv_bvar _ _ _
  · rfl

private theorem ev_app4 {m : ℕ} (e : Fin m → M) (φ : SetTheorySemisentence 4)
    (i0 i1 i2 i3 : Fin m) : Holds M e (φ ⇜ ![#i0, #i1, #i2, #i3]) ↔ Holds M ![e i0, e i1, e i2, e i3] φ := by
  unfold Holds
  rw [ev_subst]
  apply ev_congr
  · funext i
    fin_cases i <;> exact tv_bvar _ _ _
  · rfl

private theorem ev_app5 {m : ℕ} (e : Fin m → M) (φ : SetTheorySemisentence 5)
    (i0 i1 i2 i3 i4 : Fin m) : Holds M e (φ ⇜ ![#i0, #i1, #i2, #i3, #i4]) ↔ Holds M ![e i0, e i1, e i2, e i3, e i4] φ := by
  unfold Holds
  rw [ev_subst]
  apply ev_congr
  · funext i
    fin_cases i <;> exact tv_bvar _ _ _
  · rfl

private theorem ev_app6 {m : ℕ} (e : Fin m → M) (φ : SetTheorySemisentence 6)
    (i0 i1 i2 i3 i4 i5 : Fin m) : Holds M e (φ ⇜ ![#i0, #i1, #i2, #i3, #i4, #i5]) ↔ Holds M ![e i0, e i1, e i2, e i3, e i4, e i5] φ := by
  unfold Holds
  rw [ev_subst]
  apply ev_congr
  · funext i
    fin_cases i <;> exact tv_bvar _ _ _
  · rfl

private theorem ev_app7 {m : ℕ} (e : Fin m → M) (φ : SetTheorySemisentence 7)
    (i0 i1 i2 i3 i4 i5 i6 : Fin m) : Holds M e (φ ⇜ ![#i0, #i1, #i2, #i3, #i4, #i5, #i6]) ↔ Holds M ![e i0, e i1, e i2, e i3, e i4, e i5, e i6] φ := by
  unfold Holds
  rw [ev_subst]
  apply ev_congr
  · funext i
    fin_cases i <;> exact tv_bvar _ _ _
  · rfl

private theorem holds_en (R a b : M) : Holds M ![R,a,b] enF ↔ En R a b := by
  unfold enF Holds
  rw [ev_bexsMem, tv_bvar]
  change (∃ q : M, q ∈ R ∧ Holds M (q :> ![R,a,b]) (kpair.dfn ⇜ ![#0,#2,#3])) ↔ _
  simp only [ev_app3, holds_kpair]
  change (∃ q : M, q ∈ R ∧ q = kp a b) ↔ kp a b ∈ R
  aesop

private abbrev Sub (A B : M) : Prop := ∀ z : M, z ∈ A → z ∈ B

private theorem hSub (A B : M) : Holds M ![A,B] isSubsetOf ↔ Sub A B := by
  unfold Holds isSubsetOf
  rw [ev_ballMem, tv_bvar]
  simp only [ev_mem_op, tv_bvar]
  rfl

private theorem hEmpty (x : M) : Holds M ![x] isEmpty ↔ x = zero M := by
  have h : Holds M ![x] isEmpty ↔ ∀ z : M, z ∉ x := by
    simp only [Holds, isEmpty, ev_all, ev_neg, ev_mem_op, tv_bvar]
    rfl
  refine h.trans ⟨fun h => extensionality fun z => iff_of_false (h z) (not_mem_zero z), ?_⟩
  rintro rfl z
  exact not_mem_zero z

private noncomputable def succ (a : M) : M := add a a

private theorem hSucc (b a : M) : Holds M ![b,a] isSucc ↔ b = succ a := by
  have h : Holds M ![b,a] isSucc ↔ ∀ z : M, z ∈ b ↔ z = a ∨ z ∈ a := by
    simp only [Holds, isSucc, ev_all, ev_iff, ev_or, ev_mem_op, ev_eq_op, tv_bvar]
    rfl
  refine h.trans ⟨fun h => extensionality fun z => (h z).trans (mem_add _ _ _).symm, ?_⟩
  rintro rfl
  exact mem_add _ _

private noncomputable def pow (A : M) : M := (zf_power M.sat A).choose

@[local simp] private theorem mem_pow (A z : M) : z ∈ pow A ↔ Sub z A :=
  (zf_power M.sat A).choose_spec z

private def prodCond : SetTheorySemisentence 3 := “q A B. ∃ a ∈ A, ∃ b ∈ B, !kpair.dfn q a b”

private theorem hProdCond (q A B : M) : Holds M ![q,A,B] prodCond ↔
    ∃ a ∈ A, ∃ b ∈ B, q = kp a b := by
  simp only [prodCond, Holds, ev_bexsMem, tv_bvar, ev_app3, holds_kpair]
  rfl

private theorem prod_exists (A B : M) : ∃ T : M, ∀ q : M,
    q ∈ T ↔ ∃ a ∈ A, ∃ b ∈ B, q = kp a b := by
  obtain ⟨T, hT⟩ := sep prodCond ![A,B] (pow (pow (upair A B)))
  refine ⟨T, fun q => (hT q).trans ?_⟩
  rw [hProdCond]
  refine ⟨And.right, fun h => ⟨?_, h⟩⟩
  obtain ⟨a, ha, b, hb, rfl⟩ := h
  simp only [kp, mem_pow, Sub, mem_pair, mem_upair]
  intro t ht u hu
  rcases ht with rfl | rfl
  · have h := (mem_pair a a u).mp hu
    rcases h with rfl | rfl <;> exact Or.inl ha
  · have h := (mem_pair a b u).mp hu
    rcases h with rfl | rfl
    · exact Or.inl ha
    · exact Or.inr hb

private noncomputable def prod (A B : M) : M := (prod_exists A B).choose

private theorem mem_prod (A B q : M) : q ∈ prod A B ↔ ∃ a ∈ A, ∃ b ∈ B, q = kp a b :=
  (prod_exists A B).choose_spec q

private theorem kp_mem_prod {A B a b : M} : kp a b ∈ prod A B ↔ a ∈ A ∧ b ∈ B := by
  rw [mem_prod]
  refine ⟨?_, fun ⟨ha,hb⟩ => ⟨a,ha,b,hb,rfl⟩⟩
  rintro ⟨u,hu,v,hv,h⟩
  obtain ⟨rfl,rfl⟩ := kp_inj h
  exact ⟨hu,hv⟩

private theorem hProd (T A B : M) : Holds M ![T,A,B] prod.dfn ↔ T = prod A B := by
  have h : Holds M ![T,A,B] prod.dfn ↔ ∀ q : M, q ∈ T ↔ Holds M ![q,A,B] prodCond := by
    simp only [Holds, prod.dfn, prodCond, ev_all, ev_iff, ev_mem_op, ev_bexsMem, tv_bvar,
      ev_app3]
    rfl
  rw [h]
  simp only [hProdCond, ← mem_prod]
  exact ⟨extensionality, fun h q => h ▸ Iff.rfl⟩

private theorem hPair (s a b : M) : Holds M ![s,a,b] doubleton.dfn ↔ s = pair a b := by
  have h : Holds M ![s,a,b] doubleton.dfn ↔ ∀ q : M, q ∈ s ↔ q = a ∨ q = b := by
    simp only [Holds, doubleton.dfn, ev_all, ev_iff, ev_or, ev_eq_op, ev_mem_op, tv_bvar]
    rfl
  rw [h]
  simp only [← mem_pair]
  exact ⟨extensionality, fun h q => h ▸ Iff.rfl⟩

private theorem hJoin (s A : M) : Holds M ![s,A] sUnion.dfn ↔ s = join A := by
  have h : Holds M ![s,A] sUnion.dfn ↔ ∀ q : M, q ∈ s ↔ ∃ b ∈ A, q ∈ b := by
    simp only [Holds, sUnion.dfn, ev_all, ev_iff, ev_bexsMem, ev_mem_op, tv_bvar]
    rfl
  rw [h]
  simp only [← mem_join]
  exact ⟨extensionality, fun h q => h ▸ Iff.rfl⟩

private noncomputable def bound (r : M) : M := join (join r)

private theorem bounds_of_en {r a b : M} (h : En r a b) : a ∈ bound r ∧ b ∈ bound r := by
  have h1 : pair a a ∈ join r := (mem_join _ _).mpr ⟨kp a b, h, (mem_pair _ _ _).mpr (Or.inl rfl)⟩
  have h2 : pair a b ∈ join r := (mem_join _ _).mpr ⟨kp a b, h, (mem_pair _ _ _).mpr (Or.inr rfl)⟩
  exact ⟨(mem_join _ _).mpr ⟨pair a a, h1, (mem_pair _ _ _).mpr (Or.inl rfl)⟩,
    (mem_join _ _).mpr ⟨pair a b, h2, (mem_pair _ _ _).mpr (Or.inr rfl)⟩⟩

private def fstCond : SetTheorySemisentence 2 := “x r. ∃ y, !enF r x y”

private def sndCond : SetTheorySemisentence 2 := “y r. ∃ x, !enF r x y”

private theorem hFstCond (x r : M) : Holds M ![x,r] fstCond ↔ ∃ y : M, En r x y := by
  simp only [fstCond, Holds, ev_exs, ev_app3, holds_en]
  rfl

private theorem hSndCond (y r : M) : Holds M ![y,r] sndCond ↔ ∃ x : M, En r x y := by
  simp only [sndCond, Holds, ev_exs, ev_app3, holds_en]
  rfl

private theorem fst_exists (r : M) : ∃ A : M, ∀ a : M, a ∈ A ↔ ∃ b : M, En r a b := by
  obtain ⟨A,hA⟩ := sep fstCond ![r] (bound r)
  refine ⟨A, fun a => (hA a).trans ?_⟩
  rw [hFstCond]
  exact ⟨And.right, fun ⟨b,h⟩ => ⟨(bounds_of_en h).1,b,h⟩⟩

private theorem snd_exists (r : M) : ∃ A : M, ∀ b : M, b ∈ A ↔ ∃ a : M, En r a b := by
  obtain ⟨A,hA⟩ := sep sndCond ![r] (bound r)
  refine ⟨A, fun b => (hA b).trans ?_⟩
  rw [hSndCond]
  exact ⟨And.right, fun ⟨a,h⟩ => ⟨(bounds_of_en h).2,a,h⟩⟩

private noncomputable def fst (r : M) : M := (fst_exists r).choose
private noncomputable def snd (r : M) : M := (snd_exists r).choose

private theorem mem_fst {a r : M} : a ∈ fst r ↔ ∃ b : M, En r a b := (fst_exists r).choose_spec a
private theorem mem_snd {b r : M} : b ∈ snd r ↔ ∃ a : M, En r a b := (snd_exists r).choose_spec b

private def fstF : SetTheorySemisentence 2 := “A r. ∀ x, x ∈ A ↔ !fstCond x r”
private def sndF : SetTheorySemisentence 2 := “A r. ∀ y, y ∈ A ↔ !sndCond y r”

private theorem hFst (A r : M) : Holds M ![A,r] fstF ↔ A = fst r := by
  have h : Holds M ![A,r] fstF ↔ ∀ x : M, x ∈ A ↔ x ∈ fst r := by
    simp only [fstF, Holds, ev_all, ev_iff, ev_mem_op, tv_bvar, ev_app2, hFstCond, ← mem_fst]
    rfl
  exact h.trans ⟨extensionality, fun e x => e ▸ Iff.rfl⟩

private theorem hSnd (A r : M) : Holds M ![A,r] sndF ↔ A = snd r := by
  have h : Holds M ![A,r] sndF ↔ ∀ x : M, x ∈ A ↔ x ∈ snd r := by
    simp only [sndF, Holds, ev_all, ev_iff, ev_mem_op, tv_bvar, ev_app2, hSndCond, ← mem_snd]
    rfl
  exact h.trans ⟨extensionality, fun e x => e ▸ Iff.rfl⟩

private structure TransEmb (M N : Model) where
  f : M → N
  inj : Function.Injective f
  iff_mem : ∀ {a b : M}, f a ∈ f b ↔ a ∈ b
  down : ∀ {a : M} {b : N}, b ∈ f a → ∃ x : M, f x = b

namespace TransEmb

variable {N : Model} (e : TransEmb M N)

private theorem by_mem {a : M} {b : N}
    (h : ∀ z : M, e.f z ∈ b ↔ z ∈ a)
    (hb : ∀ z : N, z ∈ b → ∃ w : M, e.f w = z) : e.f a = b := by
  apply extensionality
  intro z
  constructor
  · intro hz
    obtain ⟨w, rfl⟩ := e.down hz
    exact (h w).mpr (e.iff_mem.mp hz)
  · intro hz
    obtain ⟨w, rfl⟩ := hb z hz
    exact e.iff_mem.mpr ((h w).mp hz)

private theorem zero_eq : e.f (zero M) = zero N :=
  e.by_mem (by simp) (fun z hz => (not_mem_zero z hz).elim)

private theorem pair_eq (a b : M) : e.f (pair a b) = pair (e.f a) (e.f b) := by
  apply e.by_mem
  · intro z
    simp only [mem_pair, e.inj.eq_iff]
  · intro z hz
    rcases (mem_pair _ _ _).mp hz with rfl | rfl
    · exact ⟨a,rfl⟩
    · exact ⟨b,rfl⟩

private theorem join_eq (a : M) : e.f (join a) = join (e.f a) := by
  apply e.by_mem
  · intro z
    simp only [mem_join]
    constructor
    · rintro ⟨w,hw,hz⟩
      obtain ⟨t,rfl⟩ := e.down hw
      exact ⟨t,e.iff_mem.mp hw,e.iff_mem.mp hz⟩
    · rintro ⟨w,hw,hz⟩
      exact ⟨e.f w,e.iff_mem.mpr hw,e.iff_mem.mpr hz⟩
  · intro z hz
    obtain ⟨w,hw,hz⟩ := (mem_join _ _).mp hz
    obtain ⟨t,rfl⟩ := e.down hw
    exact e.down (a := t) hz

private theorem add_eq (a b : M) : e.f (add a b) = add (e.f a) (e.f b) := by
  simp only [add, upair, e.join_eq, e.pair_eq]

private theorem succ_eq (a : M) : e.f (succ a) = succ (e.f a) := e.add_eq a a

private theorem kp_eq (a b : M) : e.f (kp a b) = kp (e.f a) (e.f b) := by
  simp only [kp, e.pair_eq]

private theorem en_iff {r a b : M} : En (e.f r) (e.f a) (e.f b) ↔ En r a b := by
  unfold En
  rw [← e.kp_eq, e.iff_mem]

private theorem en_down {r : M} {a b : N} (h : En (e.f r) a b) :
    (∃ x : M, e.f x = a) ∧ (∃ y : M, e.f y = b) := by
  have hB := bounds_of_en h
  have H (z : N) (hz : z ∈ bound (e.f r)) : ∃ w : M, e.f w = z := by
    apply e.down (a := bound r)
    simpa only [bound, e.join_eq] using hz
  exact ⟨H a hB.1, H b hB.2⟩

private theorem prod_eq (a b : M) : e.f (prod a b) = prod (e.f a) (e.f b) := by
  have h (z : N) (hz : z ∈ prod (e.f a) (e.f b)) :
      ∃ x y : M, x ∈ a ∧ y ∈ b ∧ z = e.f (kp x y) := by
    obtain ⟨x,hx,y,hy,rfl⟩ := (mem_prod _ _ _).mp hz
    obtain ⟨u,rfl⟩ := e.down hx
    obtain ⟨v,rfl⟩ := e.down hy
    exact ⟨u,v,e.iff_mem.mp hx,e.iff_mem.mp hy,(e.kp_eq _ _).symm⟩
  apply e.by_mem
  · intro z
    constructor
    · intro hz
      obtain ⟨x,y,hx,hy,he⟩ := h _ hz
      exact (mem_prod _ _ _).mpr ⟨x,hx,y,hy,e.inj he⟩
    · intro hz
      obtain ⟨x,hx,y,hy,rfl⟩ := (mem_prod _ _ _).mp hz
      simpa only [e.kp_eq] using kp_mem_prod.mpr ⟨e.iff_mem.mpr hx,e.iff_mem.mpr hy⟩
  · intro z hz
    obtain ⟨x,y,_,_,he⟩ := h z hz
    exact ⟨kp x y,he.symm⟩

private theorem fst_eq (r : M) : e.f (fst r) = fst (e.f r) := by
  apply e.by_mem
  · intro z
    simp only [mem_fst]
    constructor
    · rintro ⟨b,hb⟩
      obtain ⟨y,rfl⟩ := (e.en_down hb).2
      exact ⟨y,e.en_iff.mp hb⟩
    · rintro ⟨b,hb⟩
      exact ⟨e.f b,e.en_iff.mpr hb⟩
  · intro z hz
    obtain ⟨b,hb⟩ := mem_fst.mp hz
    exact (e.en_down hb).1

private theorem snd_eq (r : M) : e.f (snd r) = snd (e.f r) := by
  apply e.by_mem
  · intro z
    simp only [mem_snd]
    constructor
    · rintro ⟨a,ha⟩
      obtain ⟨x,rfl⟩ := (e.en_down ha).1
      exact ⟨x,e.en_iff.mp ha⟩
    · rintro ⟨a,ha⟩
      exact ⟨e.f a,e.en_iff.mpr ha⟩
  · intro z hz
    obtain ⟨a,ha⟩ := mem_snd.mp hz
    exact (e.en_down ha).2

private theorem subset_iff {a b : M} : Sub (e.f a) (e.f b) ↔ Sub a b := by
  constructor
  · intro h x hx
    exact e.iff_mem.mp (h _ (e.iff_mem.mpr hx))
  · intro h x hx
    obtain ⟨z,rfl⟩ := e.down hx
    exact e.iff_mem.mpr (h z (e.iff_mem.mp hx))

end TransEmb

private def InductiveSet (W : M) : Prop := zero M ∈ W ∧ ∀ x ∈ W, succ x ∈ W

private theorem holds_inductive (W : M) : Holds M ![W] IsInductive.dfn ↔ InductiveSet W := by
  simp only [IsInductive.dfn, Holds, ev_all, ev_and, ev_imp, ev_ballMem, ev_mem_op, ev_app1,
    ev_app2, tv_bvar, hEmpty, hSucc]
  change (∀ z : M, z = zero M → z ∈ W) ∧ (∀ x ∈ W, ∀ y : M, y = succ x → y ∈ W) ↔ _
  simp [InductiveSet]

private def inOmegaF : SetTheorySemisentence 1 := “x. ∀ I, !IsInductive.dfn I → x ∈ I”

private theorem holds_inOmega (x : M) : Holds M ![x] inOmegaF ↔ ∀ I : M, InductiveSet I → x ∈ I := by
  simp only [inOmegaF, Holds, ev_all, ev_imp, ev_app1, holds_inductive, ev_mem_op, tv_bvar]
  rfl

private theorem omega_exists (M : Model) : ∃ W : M, ∀ x : M, x ∈ W ↔ ∀ I : M, InductiveSet I → x ∈ I := by
  obtain ⟨I,h0,hs⟩ := zf_inf M.sat
  have hI : InductiveSet I := ⟨h0 _ not_mem_zero, fun x hx => hs x hx _ (mem_add _ _)⟩
  obtain ⟨W,hW⟩ := sep inOmegaF Fin.elim0 I
  refine ⟨W, fun x => (hW x).trans ?_⟩
  rw [show (x :> (Fin.elim0 : Fin 0 → M)) = ![x] from funext fun i => by fin_cases i; rfl, holds_inOmega]
  exact ⟨And.right, fun h => ⟨h I hI,h⟩⟩

private noncomputable def omega (M : Model) : M := (omega_exists M).choose

private theorem mem_omega (x : M) : x ∈ omega M ↔ ∀ I : M, InductiveSet I → x ∈ I :=
  (omega_exists M).choose_spec x

private theorem zero_omega (M : Model) : zero M ∈ omega M := (mem_omega _).mpr fun _ h => h.1

private theorem succ_omega {x : M} (h : x ∈ omega M) : succ x ∈ omega M :=
  (mem_omega _).mpr fun I hi => hi.2 _ ((mem_omega _).mp h I hi)

private theorem holds_omega (w : M) : Holds M ![w] isω ↔ w = omega M := by
  have h : Holds M ![w] isω ↔ ∀ x : M, x ∈ w ↔ x ∈ omega M := by
    simp only [isω, Holds, ev_all, ev_iff, ev_imp, ev_app1, holds_inductive, ev_mem_op, tv_bvar, mem_omega]
    have he (x : M) : (∀ I : M, InductiveSet I → x ∈ I) = ((fun x => ∀ I : M, InductiveSet I → x ∈ I) x) := rfl
    rfl
  exact h.trans ⟨extensionality, fun e x => e ▸ Iff.rfl⟩

private theorem nat_ind {n : ℕ} (φ : SetTheorySemisentence (n + 1)) (e : Fin n → M)
    (h0 : Holds M (zero M :> e) φ)
    (hs : ∀ x ∈ omega M, Holds M (x :> e) φ → Holds M (succ x :> e) φ) :
    ∀ x ∈ omega M, Holds M (x :> e) φ := by
  obtain ⟨C,hC⟩ := sep φ e (omega M)
  have hI : InductiveSet C := by
    refine ⟨(hC _).mpr ⟨zero_omega M,h0⟩, fun x hx => ?_⟩
    obtain ⟨hx,hh⟩ := (hC x).mp hx
    exact (hC _).mpr ⟨succ_omega hx,hs x hx hh⟩
  exact fun x hx => ((hC x).mp ((mem_omega x).mp hx C hI)).2

private abbrev Ord (a : M) : Prop := Holds M ![a] exIsOrd.choose

private theorem nat_ord {a : M} (h : a ∈ omega M) : Ord a := by
  exact nat_ind exIsOrd.choose ![] (ord_empty not_mem_zero)
    (fun x _ hx => ord_succ hx (mem_add x x)) a h

private def predF : SetTheorySemisentence 2 := “x w. !isEmpty x ∨ ∃ p ∈ w, !isSucc x p”

private theorem holds_pred (x w : M) : Holds M ![x,w] predF ↔
    x = zero M ∨ ∃ p ∈ w, x = succ p := by
  simp only [predF, Holds, ev_or, ev_bexsMem, ev_app1, ev_app2, tv_bvar, hEmpty, hSucc]
  rfl

private theorem nat_cases {a : M} (h : a ∈ omega M) : a = zero M ∨ ∃ p ∈ omega M, a = succ p :=
  (holds_pred a _).mp (nat_ind predF ![omega M] ((holds_pred _ _).mpr (Or.inl rfl))
    (fun x hx _ => (holds_pred _ _).mpr (Or.inr ⟨x,hx,rfl⟩)) a h)

private theorem nat_mem_trans {a b : M} (hb : b ∈ omega M) (ha : a ∈ b) : a ∈ omega M := by
  let φ : SetTheorySemisentence 2 := “x w. !isSubsetOf x w”
  have h (x w : M) : Holds M ![x,w] φ ↔ Sub x w := by
    simp only [φ, ev_app2, hSub]
    rfl
  exact (h b _).mp (nat_ind φ ![omega M] ((h _ _).mpr fun y hy => (not_mem_zero y hy).elim)
    (fun x hx ih => (h _ _).mpr fun y hy => by
      rcases (mem_add _ _ _).mp hy with rfl | hy
      · exact hx
      · exact (h x _).mp ih y hy) b hb) a ha

private def lessSuccF : SetTheorySemisentence 3 := “x v n. x ∈ n ∧ !isSucc v x”

private theorem nat_succ_le {i n : M} (hn : Ord n) (hi : i ∈ n) : succ i ∈ succ n := by
  apply (mem_add _ _ _).mpr
  apply ord_subset_le M.sat (ord_succ (ord_mem hn hi) (mem_add i i)) hn
  intro z hz
  rcases (mem_add _ _ _).mp hz with rfl | hz
  · exact hi
  · exact ((exIsOrd.choose_spec _ _ _).mp hn).1 i hi z hz

private theorem succ_le_of_mem {i j : M} (hj : Ord j) (hi : i ∈ j) : succ i ∈ j ∨ succ i = j := by
  rcases (mem_add _ _ _).mp (nat_succ_le hj hi) with h | h
  · exact Or.inr h
  · exact Or.inl h

private theorem succ_inj {a b : M} (h : succ a = succ b) : a = b := by
  have ha := (mem_add a a a).mpr (Or.inl rfl)
  have hb := (mem_add b b b).mpr (Or.inl rfl)
  change a ∈ succ a at ha
  change b ∈ succ b at hb
  rw [h] at ha
  rw [← h] at hb
  rcases (mem_add b b a).mp ha with he | ha
  · exact he
  rcases (mem_add a a b).mp hb with he | hb
  · exact he.symm
  exact (no_two_cycle M.sat ha hb).elim

private theorem succ_ne_zero (a : M) : succ a ≠ zero M := by
  intro h
  exact not_mem_zero a (h ▸ (mem_add a a a).mpr (Or.inl rfl))

private theorem omega_abs {N : Model} (e : TransEmb M N) : e.f (omega M) = omega N := by
  have hI : InductiveSet (e.f (omega M)) := by
    refine ⟨e.zero_eq ▸ e.iff_mem.mpr (zero_omega M), fun x hx => ?_⟩
    obtain ⟨z,rfl⟩ := e.down hx
    rw [← e.succ_eq]
    exact e.iff_mem.mpr (succ_omega (e.iff_mem.mp hx))
  apply extensionality
  intro n
  refine ⟨?_, fun hn => (mem_omega n).mp hn _ hI⟩
  by_contra! h
  let φ : SetTheorySemisentence 2 := “x w. x ∉ w”
  have hφ (x w : N) : Holds N ![x,w] φ ↔ x ∉ w := by
    simp only [φ, Holds, ev_neg, ev_mem_op, tv_bvar]
    rfl
  obtain ⟨B,hB⟩ := sep φ ![omega N] (e.f (omega M))
  have hB' (n : N) : n ∈ B ↔ n ∈ e.f (omega M) ∧ n ∉ omega N := by
    rw [hB, hφ]
  obtain ⟨u,hu,hmin⟩ := zf_found N.sat B ⟨n,(hB' n).mpr h⟩
  obtain ⟨u',rfl⟩ := e.down ((hB' u).mp hu).1
  have hu' := e.iff_mem.mp ((hB' _).mp hu).1
  rcases nat_cases hu' with rfl | ⟨k,hk,rfl⟩
  · exact ((hB' _).mp hu).2 (e.zero_eq ▸ zero_omega N)
  · have hk' : e.f k ∈ e.f (succ k) := e.iff_mem.mpr ((mem_add k k k).mpr (Or.inl rfl))
    have hgood : e.f k ∈ omega N := by
      by_contra hn
      exact hmin _ ((hB' _).mpr ⟨e.iff_mem.mpr hk,hn⟩) hk'
    exact ((hB' _).mp hu).2 ((e.succ_eq k).symm ▸ succ_omega hgood)

private def app {n k : ℕ} (φ : SetTheorySemisentence n) (v : Fin n → Fin k) :
    SetTheorySemisentence k := φ ⇜ (fun i => #(v i))

private theorem hApp {n k : ℕ} (e : Fin k → M) (φ : SetTheorySemisentence n) (v : Fin n → Fin k) :
    Holds M e (app φ v) ↔ Holds M (e ∘ v) φ := by
  unfold Holds app
  rw [ev_subst]
  exact ev_congr _ _ (funext fun i => tv_bvar _ _ _) rfl

private theorem sep_spec {n : ℕ} (φ : SetTheorySemisentence (n + 1)) (e : Fin n → M) (A : M) :
    ∃! C : M, ∀ x : M, x ∈ C ↔ x ∈ A ∧ Holds M (x :> e) φ := by
  obtain ⟨C,hC⟩ := sep φ e A
  exact ⟨C,hC,fun Y hY => extensionality fun x => (hY x).trans (hC x).symm⟩

private theorem rep_on {n : ℕ} (φ : SetTheorySemisentence (n + 2)) (e : Fin n → M)
    (A : M) (h : ∀ x ∈ A, ∃! y : M, Holds M (x :> y :> e) φ) :
    ∃ B : M, ∀ y : M, y ∈ B ↔ ∃ x ∈ A, Holds M (x :> y :> e) φ := by
  let v : Fin (n + 2) → Fin (n + 3) := Fin.cases 0 (Fin.cases 1 fun i => i.succ.succ.succ)
  let t : SetTheorySemisentence (n + 3) := Semiformula.Operator.operator Semiformula.Operator.Mem.mem ![#0,#2]
  let ψ := (t ⋏ app φ v) ⋎ (∼t ⋏ (isEmpty ⇜ ![#1]))
  have he (x y : M) : (x :> y :> A :> e) ∘ v = (x :> y :> e) := by
    funext i
    refine Fin.cases ?_ (fun j => Fin.cases ?_ (fun k => ?_) j) i <;> rfl
  have hψ (x y : M) : Holds M (x :> y :> A :> e) ψ ↔
      (x ∈ A ∧ Holds M (x :> y :> e) φ) ∨ (x ∉ A ∧ y = zero M) := by
    simp only [ψ, t, Holds, ev_or, ev_and, ev_neg, hApp, ev_app1, hEmpty, ev_mem_op, tv_bvar, he]
    rfl
  have hf (x : M) : ∃! y : M, Holds M (x :> y :> A :> e) ψ := by
    by_cases hx : x ∈ A
    · exact (existsUnique_congr fun y => by simp [hψ,hx]).mpr (h x hx)
    · exact ⟨zero M,(hψ _ _).mpr (Or.inr ⟨hx,rfl⟩), fun y hy => by simpa [hψ,hx] using hy⟩
  obtain ⟨B,hB⟩ := rep ψ (A :> e) hf A
  exact ⟨B,fun y => (hB y).trans (exists_congr fun x => by by_cases hx : x ∈ A <;> simp [hψ,hx])⟩

private def Functional (M : Model) (F : SetTheorySemisentence 2) : Prop :=
  ∀ x : M, ∃! y : M, Holds M ![x,y] F

private def Trace (F : SetTheorySemisentence 2) (f n s : M) : Prop :=
  En f (zero M) s ∧
  (∀ q ∈ f, ∃ i ∈ succ n, ∃ v : M, q = kp i v) ∧
  (∀ i ∈ succ n, ∃! v : M, En f i v) ∧
  ∀ i ∈ n, ∀ u v : M, En f i u → En f (succ i) v → Holds M ![u,v] F

private def traceF (F : SetTheorySemisentence 2) : SetTheorySemisentence 3 :=
  “f n s. (∃ z, !isEmpty z ∧ !enF f z s) ∧
    (∀ q ∈ f, ∃ i, (i = n ∨ i ∈ n) ∧ ∃ v, !kpair.dfn q i v) ∧
    (∀ i, (i = n ∨ i ∈ n) → ∃! v, !enF f i v) ∧
    ∀ i ∈ n, ∀ j u v, !isSucc j i → !enF f i u → !enF f j v → !F u v”

private theorem holds_trace (F : SetTheorySemisentence 2) (f n s : M) :
    Holds M ![f,n,s] (traceF F) ↔ Trace F f n s := by
  simp only [traceF, Holds, ev_and, ev_exs, ev_all, ev_ballMem, ev_existsUnique, ev_imp,
    ev_app1, ev_app2, ev_app3, ev_or, ev_eq_op, ev_mem_op, tv_bvar, hEmpty, hSucc, holds_en,
    holds_kpair, Trace, succ, mem_add]
  change ((∃ z : M, z = zero M ∧ En f z s) ∧
      (∀ q ∈ f, ∃ i : M, (i = n ∨ i ∈ n) ∧ ∃ v : M, q = kp i v) ∧
      (∀ i : M, i = n ∨ i ∈ n → ∃! v : M, En f i v) ∧
      ∀ i ∈ n, ∀ j u v : M, j = add i i → En f i u → En f j v → Holds M ![u,v] F) ↔ _
  refine and_congr ?_ (and_congr Iff.rfl (and_congr Iff.rfl ?_))
  · simp
  · exact forall_congr' fun i => imp_congr Iff.rfl ⟨fun h u v => h _ u v rfl,
      fun h j u v hj => hj.symm ▸ h u v⟩

private theorem trace_domain {F : SetTheorySemisentence 2} {f n s i u : M}
    (h : Trace F f n s) (hi : En f i u) : i ∈ succ n := by
  obtain ⟨j,hj,v,he⟩ := h.2.1 (kp i u) hi
  exact (kp_inj he).1.symm ▸ hj

private theorem trace_val_unique {F : SetTheorySemisentence 2} {f n s i u v : M}
    (h : Trace F f n s) (hu : En f i u) (hv : En f i v) : u = v := by
  obtain ⟨w,_,hw⟩ := h.2.2.1 i (trace_domain h hu)
  exact (hw u hu).trans (hw v hv).symm

private theorem en_add {q f i v : M} : En (add q f) i v ↔ kp i v = q ∨ En f i v := mem_add _ _ _

private theorem trace_exists (F : SetTheorySemisentence 2) (hF : Functional M F) (s n : M)
    (hn : n ∈ omega M) : ∃ f : M, Trace F f n s := by
  let φ : SetTheorySemisentence 2 := “n s. ∃ f, !(traceF F) f n s”
  have hφ (n : M) : Holds M ![n,s] φ ↔ ∃ f : M, Trace F f n s := by
    simp only [φ, Holds, ev_exs, ev_app3, holds_trace]
    rfl
  apply (hφ n).mp
  refine nat_ind φ ![s] ?_ ?_ n hn
  · apply (hφ _).mpr
    refine ⟨pair (kp (zero M) s) (kp (zero M) s), (mem_pair _ _ _).mpr (Or.inl rfl), ?_, ?_, ?_⟩
    · intro q hq
      have he := ((mem_pair _ _ _).mp hq).elim id id
      exact ⟨zero M,(mem_add _ _ _).mpr (Or.inl rfl),s,he⟩
    · intro i hi
      have e : i = zero M := ((mem_add _ _ _).mp hi).resolve_right (not_mem_zero i)
      subst i
      refine ⟨s,(mem_pair _ _ _).mpr (Or.inl rfl), fun t ht => ?_⟩
      exact (kp_inj (((mem_pair _ _ _).mp ht).elim id id)).2
    · exact fun i hi => (not_mem_zero i hi).elim
  · intro j hj ih
    obtain ⟨f,hf⟩ := (hφ j).mp ih
    obtain ⟨u,hu,_⟩ := hf.2.2.1 j ((mem_add _ _ _).mpr (Or.inl rfl))
    obtain ⟨v,hv,_⟩ := hF u
    have nof : ∀ v : M, ¬ En f (succ j) v := by
      intro w hw
      exact no_self_mem M.sat _ (trace_domain hf hw)
    refine (hφ _).mpr ⟨add (kp (succ j) v) f, en_add.mpr (Or.inr hf.1), ?_, ?_, ?_⟩
    · intro q hq
      rcases (mem_add _ _ _).mp hq with rfl | hq
      · exact ⟨succ j,(mem_add _ _ _).mpr (Or.inl rfl),v,rfl⟩
      · obtain ⟨i,hi,w,he⟩ := hf.2.1 q hq
        exact ⟨i,(mem_add _ _ _).mpr (Or.inr hi),w,he⟩
    · intro i hi
      rcases (mem_add _ _ _).mp hi with rfl | hi
      · refine ⟨v,en_add.mpr (Or.inl rfl),fun w hw => ?_⟩
        exact (kp_inj ((en_add.mp hw).resolve_right (nof w))).2
      · obtain ⟨w,hw,huniq⟩ := hf.2.2.1 i hi
        refine ⟨w,en_add.mpr (Or.inr hw),fun t ht => huniq t ((en_add.mp ht).resolve_left ?_)⟩
        exact fun h => no_self_mem M.sat _ ((kp_inj h).1 ▸ hi)
    · intro i hi a b ha hb
      have ha' : En f i a := (en_add.mp ha).resolve_left fun h => no_self_mem M.sat _ ((kp_inj h).1 ▸ hi)
      rcases (mem_add _ _ _).mp hi with rfl | hi
      · have hb' := (kp_inj ((en_add.mp hb).resolve_right (nof b))).2
        rwa [trace_val_unique hf ha' hu,hb']
      · have hb' : En f (succ i) b := (en_add.mp hb).resolve_left fun h =>
          no_self_mem M.sat j (succ_inj (kp_inj h).1 ▸ hi)
        exact hf.2.2.2 i hi a b ha' hb'

private def disagreeF : SetTheorySemisentence 3 :=
  “i f g. ∃ u v, !enF f i u ∧ !enF g i v ∧ u ≠ v”

private theorem holds_disagree (i f g : M) : Holds M ![i,f,g] disagreeF ↔
    ∃ u v : M, En f i u ∧ En g i v ∧ u ≠ v := by
  simp only [Holds, disagreeF, ev_exs, ev_and, ev_neg, ev_eq_op, tv_bvar, ev_app3, holds_en]
  rfl

private theorem trace_agree {F : SetTheorySemisentence 2} (hF : Functional M F)
    {f g s n k i u v : M} (hn : n ∈ omega M) (hk : k ∈ omega M)
    (hf : Trace F f n s) (hg : Trace F g k s) (hu : En f i u) (hv : En g i v) : u = v := by
  have hi := trace_domain hf hu
  have hi' := trace_domain hg hv
  have hiω := nat_mem_trans (succ_omega hn) hi
  by_contra hne
  obtain ⟨B,hB⟩ := sep disagreeF ![f,g] (succ i)
  have hB' (j : M) : j ∈ B ↔ j ∈ succ i ∧ ∃ a b : M, En f j a ∧ En g j b ∧ a ≠ b := by
    rw [hB, holds_disagree]
  obtain ⟨j,hj,hmin⟩ := zf_found M.sat B
    ⟨i,(hB' i).mpr ⟨(mem_add _ _ _).mpr (Or.inl rfl),u,v,hu,hv,hne⟩⟩
  obtain ⟨hji,a,b,ha,hb,hab⟩ := (hB' j).mp hj
  rcases nat_cases (nat_mem_trans (succ_omega hiω) hji) with e | ⟨p,hp,e⟩
  · subst j
    exact hab ((trace_val_unique hf ha hf.1).trans (trace_val_unique hg hb hg.1).symm)
  · subst j
    have hpp : p ∈ succ p := (mem_add _ _ _).mpr (Or.inl rfl)
    have hp_i : p ∈ succ i := ((exIsOrd.choose_spec _ _ _).mp (nat_ord (succ_omega hiω))).1 _ hji _ hpp
    have down {m : M} (hm : m ∈ omega M) (h : succ p ∈ succ m) : p ∈ m := by
      rcases (mem_add _ _ _).mp h with e | h
      · exact e ▸ hpp
      · exact ((exIsOrd.choose_spec _ _ _).mp (nat_ord hm)).1 _ h _ hpp
    have hpn := down hn (trace_domain hf ha)
    have hpk := down hk (trace_domain hg hb)
    obtain ⟨x,hx,_⟩ := hf.2.2.1 p ((mem_add _ _ _).mpr (Or.inr hpn))
    obtain ⟨y,hy,_⟩ := hg.2.2.1 p ((mem_add _ _ _).mpr (Or.inr hpk))
    have e : x = y := by
      by_contra hh
      exact hmin p ((hB' p).mpr ⟨hp_i,x,y,hx,hy,hh⟩) hpp
    subst y
    obtain ⟨z,_,hz⟩ := hF x
    exact hab ((hz a (hf.2.2.2 p hpn x a hx ha)).trans (hz b (hg.2.2.2 p hpk x b hy hb)).symm)

private def valueF (F : SetTheorySemisentence 2) : SetTheorySemisentence 3 :=
  “n v s. ∃ f, !(traceF F) f n s ∧ !enF f n v”

private theorem holds_value (F : SetTheorySemisentence 2) (n v s : M) :
    Holds M ![n,v,s] (valueF F) ↔ ∃ f : M, Trace F f n s ∧ En f n v := by
  simp only [valueF, Holds, ev_exs, ev_and, ev_app3, holds_trace, holds_en]
  rfl

private theorem value_exists (F : SetTheorySemisentence 2) (hF : Functional M F) (s n : M)
    (hn : n ∈ omega M) : ∃! v : M, Holds M ![n,v,s] (valueF F) := by
  obtain ⟨f,hf⟩ := trace_exists F hF s n hn
  obtain ⟨v,hv,_⟩ := hf.2.2.1 n ((mem_add _ _ _).mpr (Or.inl rfl))
  refine ⟨v,(holds_value _ _ _ _).mpr ⟨f,hf,hv⟩,fun w hw => ?_⟩
  obtain ⟨g,hg,hw⟩ := (holds_value _ _ _ _).mp hw
  exact trace_agree hF hn hn hg hf hw hv

private noncomputable def stage (F : SetTheorySemisentence 2) (hF : Functional M F) (s n : M)
    (hn : n ∈ omega M) : M := (value_exists F hF s n hn).choose

private theorem stage_spec (F : SetTheorySemisentence 2) (hF : Functional M F) (s n : M)
    (hn : n ∈ omega M) (v : M) : Holds M ![n,v,s] (valueF F) ↔ v = stage F hF s n hn := by
  obtain ⟨hh,hu⟩ := (value_exists F hF s n hn).choose_spec
  exact ⟨hu v,fun h => h.symm ▸ hh⟩

private theorem stage_in_trace {F : SetTheorySemisentence 2} (hF : Functional M F)
    {f s n i : M} (hn : n ∈ omega M) (ht : Trace F f n s) (hi : i ∈ succ n) :
    En f i (stage F hF s i (nat_mem_trans (succ_omega hn) hi)) := by
  have hiω := nat_mem_trans (succ_omega hn) hi
  obtain ⟨g,hg,hv⟩ := (holds_value _ _ _ _).mp ((stage_spec F hF s i hiω _).mpr rfl)
  obtain ⟨v,hv',_⟩ := ht.2.2.1 i hi
  rwa [← trace_agree hF hn hiω ht hg hv' hv]

private theorem stage_zero {F : SetTheorySemisentence 2} (hF : Functional M F) (s : M) :
    stage F hF s (zero M) (zero_omega M) = s := by
  obtain ⟨f,hf,hv⟩ := (holds_value _ _ _ _).mp ((stage_spec F hF s _ (zero_omega M) _).mpr rfl)
  exact trace_val_unique hf hv hf.1

private theorem stage_succ {F : SetTheorySemisentence 2} (hF : Functional M F) (s n : M)
    (hn : n ∈ omega M) : Holds M ![stage F hF s n hn,stage F hF s (succ n) (succ_omega hn)] F := by
  obtain ⟨f,hf,hv⟩ := (holds_value _ _ _ _).mp ((stage_spec F hF s _ (succ_omega hn) _).mpr rfl)
  have h := (mem_add n n n).mpr (Or.inl rfl)
  exact hf.2.2.2 n h _ _ (stage_in_trace hF (succ_omega hn) hf ((mem_add _ _ _).mpr (Or.inr h))) hv

private theorem trace_map {N : Model} (e : TransEmb M N) {F : SetTheorySemisentence 2}
    (hF : ∀ x y, Holds M ![x,y] F → Holds N ![e.f x,e.f y] F)
    {f n s : M} (h : Trace F f n s) : Trace F (e.f f) (e.f n) (e.f s) := by
  refine ⟨e.zero_eq ▸ e.en_iff.mpr h.1, ?_, ?_, ?_⟩
  · intro q hq
    obtain ⟨q',rfl⟩ := e.down hq
    obtain ⟨i,hi,v,he⟩ := h.2.1 q' (e.iff_mem.mp hq)
    exact ⟨e.f i,e.succ_eq n ▸ e.iff_mem.mpr hi,e.f v,e.kp_eq _ _ ▸ congrArg e.f he⟩
  · intro i hi
    rw [← e.succ_eq] at hi
    obtain ⟨i',rfl⟩ := e.down hi
    obtain ⟨v,hv,hu⟩ := h.2.2.1 i' (e.iff_mem.mp hi)
    refine ⟨e.f v,e.en_iff.mpr hv,fun w hw => ?_⟩
    obtain ⟨w',rfl⟩ := (e.en_down hw).2
    exact congrArg e.f (hu w' (e.en_iff.mp hw))
  · intro i hi u v hu hv
    obtain ⟨i',rfl⟩ := e.down hi
    obtain ⟨u',rfl⟩ := (e.en_down hu).2
    obtain ⟨v',rfl⟩ := (e.en_down hv).2
    rw [← e.succ_eq] at hv
    exact hF _ _ (h.2.2.2 i' (e.iff_mem.mp hi) u' v' (e.en_iff.mp hu) (e.en_iff.mp hv))

private theorem stage_map {N : Model} (e : TransEmb M N) {F : SetTheorySemisentence 2}
    (hM : Functional M F) (hN : Functional N F)
    (hF : ∀ x y, Holds M ![x,y] F → Holds N ![e.f x,e.f y] F) (s n : M) (hn : n ∈ omega M) :
    e.f (stage F hM s n hn) = stage F hN (e.f s) (e.f n) (omega_abs e ▸ e.iff_mem.mpr hn) := by
  obtain ⟨f,hf,hv⟩ := (holds_value _ _ _ _).mp ((stage_spec F hM s n hn _).mpr rfl)
  exact (stage_spec F hN _ _ _ _).mp ((holds_value _ _ _ _).mpr ⟨e.f f,trace_map e hF hf,e.en_iff.mpr hv⟩)

private def setF {n : ℕ} (φ : SetTheorySemisentence (n + 1)) : SetTheorySemisentence (n + 1) :=
  ∀¹ ((Semiformula.Operator.operator Semiformula.Operator.Mem.mem ![#0,#1]) 🡘
    app φ (Fin.cases 0 fun j => j.succ.succ))

private theorem hSetF {n : ℕ} (φ : SetTheorySemisentence (n + 1)) (e : Fin n → M) (Y : M) :
    Holds M (Y :> e) (setF φ) ↔ ∀ x : M, x ∈ Y ↔ Holds M (x :> e) φ := by
  simp only [setF, Holds, ev_all, ev_iff, ev_mem_op, tv_bvar, hApp]
  refine forall_congr' fun x => iff_congr Iff.rfl ?_
  apply ev_congr
  · funext i
    exact Fin.cases rfl (fun _ => rfl) i
  · rfl

private def WO (A R : M) : Prop :=
  (∀ q ∈ R, ∃ a ∈ A, ∃ b ∈ A, q = kp a b) ∧
  (∀ a ∈ A, ∀ b ∈ A, ¬ (En R a b ∧ En R b a)) ∧
  ∀ W : M, Sub W A → (∃ w : M, w ∈ W) → ∃ x ∈ W, ∀ y ∈ W, y ≠ x → En R x y

private theorem wo_iff (A R : M) : Holds M ![A,R] exIsWO.choose ↔ WO A R := by
  unfold Holds
  rw [exIsWO.choose_spec]
  simp only [holds_kpair, exists_eq_right, En, WO]
  refine and_congr ?_ (and_congr ?_ Iff.rfl)
  · exact ⟨fun h q hq => by obtain ⟨a,b,ha,hb,he⟩ := h q hq; exact ⟨a,ha,b,hb,he⟩,
      fun h q hq => by obtain ⟨a,ha,b,hb,he⟩ := h q hq; exact ⟨a,b,ha,hb,he⟩⟩
  · exact ⟨fun h a ha b hb => h a b ha hb,fun h a b ha hb => h a ha b hb⟩

private theorem WO.least {A R : M} (h : WO A R) {n : ℕ} (φ : SetTheorySemisentence (n + 1))
    (e : Fin n → M) (hne : ∃ a ∈ A, Holds M (a :> e) φ) :
    ∃ a ∈ A, Holds M (a :> e) φ ∧ ∀ b ∈ A, Holds M (b :> e) φ → b ≠ a → En R a b := by
  obtain ⟨B,hB⟩ := sep φ e A
  obtain ⟨x,hx,hmin⟩ := h.2.2 B (fun b hb => ((hB b).mp hb).1)
    (by obtain ⟨a,ha,hφ⟩ := hne; exact ⟨a,(hB a).mpr ⟨ha,hφ⟩⟩)
  exact ⟨x,((hB x).mp hx).1,((hB x).mp hx).2,fun b hb hφ hne => hmin b ((hB b).mpr ⟨hb,hφ⟩) hne⟩

private noncomputable def cut {n : ℕ} (φ : SetTheorySemisentence (n + 1)) (e : Fin n → M) (A : M) : M :=
  (sep φ e A).choose

private theorem mem_cut {n : ℕ} (φ : SetTheorySemisentence (n + 1)) (e : Fin n → M) (A x : M) :
    x ∈ cut φ e A ↔ x ∈ A ∧ Holds M (x :> e) φ := (sep φ e A).choose_spec x

private theorem cut_map {N : Model} (i : TransEmb M N) {n : ℕ} (φ : SetTheorySemisentence (n + 1))
    (e : Fin n → M) (A : M) (h : ∀ x ∈ A, Holds M (x :> e) φ ↔ Holds N (i.f x :> (i.f ∘ e)) φ) :
    i.f (cut φ e A) = cut φ (i.f ∘ e) (i.f A) := by
  apply i.by_mem
  · intro x
    rw [mem_cut, mem_cut, i.iff_mem]
    exact and_congr_right fun hx => (h x hx).symm
  · intro x hx
    exact i.down ((mem_cut _ _ _ _).mp hx).1

private def relCond {n : ℕ} (φ : SetTheorySemisentence (n + 2)) : SetTheorySemisentence (n + 1) :=
  ∃¹ ∃¹ ((kpair.dfn ⇜ ![#2,#1,#0]) ⋏ app φ (Fin.cases 1 (Fin.cases 0 fun j => j.succ.succ.succ)))

private theorem hRelCond {n : ℕ} (φ : SetTheorySemisentence (n + 2)) (e : Fin n → M) (q : M) :
    Holds M (q :> e) (relCond φ) ↔ ∃ a b : M, q = kp a b ∧ Holds M (a :> b :> e) φ := by
  simp only [relCond, Holds, ev_exs, ev_and, ev_app3, holds_kpair, hApp]
  refine exists_congr fun a => exists_congr fun b => and_congr Iff.rfl ?_
  apply ev_congr
  · funext i
    refine Fin.cases rfl (fun j => Fin.cases rfl (fun _ => rfl) j) i
  · rfl

private noncomputable def rel {n : ℕ} (φ : SetTheorySemisentence (n + 2)) (e : Fin n → M) (A : M) : M :=
  cut (relCond φ) e (prod A A)

private theorem mem_rel {n : ℕ} (φ : SetTheorySemisentence (n + 2)) (e : Fin n → M) (A q : M) :
    q ∈ rel φ e A ↔ ∃ a ∈ A, ∃ b ∈ A, q = kp a b ∧ Holds M (a :> b :> e) φ := by
  rw [rel, mem_cut, hRelCond, mem_prod]
  constructor
  · rintro ⟨⟨a,ha,b,hb,rfl⟩,x,y,h,hφ⟩
    obtain ⟨rfl,rfl⟩ := kp_inj h
    exact ⟨a,ha,b,hb,rfl,hφ⟩
  · rintro ⟨a,ha,b,hb,rfl,h⟩
    exact ⟨⟨a,ha,b,hb,rfl⟩,a,b,rfl,h⟩

private theorem en_rel {n : ℕ} (φ : SetTheorySemisentence (n + 2)) (e : Fin n → M) (A a b : M) :
    En (rel φ e A) a b ↔ a ∈ A ∧ b ∈ A ∧ Holds M (a :> b :> e) φ := by
  unfold En
  rw [mem_rel]
  constructor
  · rintro ⟨x,hx,y,hy,h,hφ⟩
    obtain ⟨rfl,rfl⟩ := kp_inj h
    exact ⟨hx,hy,hφ⟩
  · exact fun ⟨ha,hb,hφ⟩ => ⟨a,ha,b,hb,rfl,hφ⟩

private def relF {n : ℕ} (φ : SetTheorySemisentence (n + 2)) : SetTheorySemisentence (n + 2) :=
  setF (Semiformula.bexsMem #1 (Semiformula.bexsMem #2 ((kpair.dfn ⇜ ![#2,#1,#0]) ⋏
      app φ (Fin.cases 1 (Fin.cases 0 fun j => j.succ.succ.succ.succ)))))

private theorem hRelF {n : ℕ} (φ : SetTheorySemisentence (n + 2)) (e : Fin n → M) (A T : M) :
    Holds M (T :> A :> e) (relF φ) ↔ T = rel φ e A := by
  unfold relF
  rw [hSetF]
  have he (q : M) : Holds M (q :> A :> e)
      (Semiformula.bexsMem #1 (Semiformula.bexsMem #2 ((kpair.dfn ⇜ ![#2,#1,#0]) ⋏
        app φ (Fin.cases 1 (Fin.cases 0 fun j => j.succ.succ.succ.succ))))) ↔ q ∈ rel φ e A := by
    rw [mem_rel]
    simp only [Holds, ev_bexsMem, ev_and, ev_app3, holds_kpair, tv_bvar, hApp]
    refine exists_congr fun a => and_congr Iff.rfl (exists_congr fun b => and_congr Iff.rfl (and_congr Iff.rfl ?_))
    apply ev_congr
    · funext i
      refine Fin.cases rfl (fun j => Fin.cases rfl (fun _ => rfl) j) i
    · rfl
  simp only [he]
  exact ⟨extensionality,fun h x => h ▸ Iff.rfl⟩

private theorem rel_map {N : Model} (i : TransEmb M N) {n : ℕ} (φ : SetTheorySemisentence (n + 2))
    (e : Fin n → M) (A : M) (h : ∀ x ∈ A, ∀ y ∈ A,
      Holds M (x :> y :> e) φ ↔ Holds N (i.f x :> i.f y :> (i.f ∘ e)) φ) :
    i.f (rel φ e A) = rel φ (i.f ∘ e) (i.f A) := by
  have back (q : N) (hq : q ∈ rel φ (i.f ∘ e) (i.f A)) :
      ∃ a ∈ A, ∃ b ∈ A, q = i.f (kp a b) ∧ Holds M (a :> b :> e) φ := by
    obtain ⟨a,ha,b,hb,rfl,ht⟩ := (mem_rel _ _ _ _).mp hq
    obtain ⟨x,rfl⟩ := i.down ha
    obtain ⟨y,rfl⟩ := i.down hb
    have hx := i.iff_mem.mp ha
    have hy := i.iff_mem.mp hb
    exact ⟨x,hx,y,hy,(i.kp_eq _ _).symm,(h x hx y hy).mpr ht⟩
  apply i.by_mem
  · intro z
    constructor
    · intro hz
      obtain ⟨a,ha,b,hb,he,hφ⟩ := back _ hz
      exact (mem_rel _ _ _ _).mpr ⟨a,ha,b,hb,i.inj he,hφ⟩
    · intro hz
      obtain ⟨a,ha,b,hb,rfl,hφ⟩ := (mem_rel _ _ _ _).mp hz
      exact (mem_rel _ _ _ _).mpr ⟨i.f a,i.iff_mem.mpr ha,i.f b,i.iff_mem.mpr hb,i.kp_eq _ _,(h a ha b hb).mp hφ⟩
  · intro z hz
    obtain ⟨a,_,b,_,h,_⟩ := back _ hz
    exact ⟨kp a b,h.symm⟩

private def lexCond : SetTheorySemisentence 4 :=
  “x y R S. ∃ a b c d, !kpair.dfn x a b ∧ !kpair.dfn y c d ∧ (!enF R a c ∨ (a = c ∧ !enF S b d))”

private theorem hLexCond (x y R S : M) : Holds M ![x,y,R,S] lexCond ↔
    ∃ a b c d : M, x = kp a b ∧ y = kp c d ∧ (En R a c ∨ (a = c ∧ En S b d)) := by
  simp only [lexCond, Holds, ev_exs, ev_and, ev_or, ev_eq_op, tv_bvar, ev_app3, holds_kpair, holds_en]
  rfl

private theorem lex_eval {R S a b c d : M} : Holds M ![kp a b,kp c d,R,S] lexCond ↔
    En R a c ∨ a = c ∧ En S b d := by
  rw [hLexCond]
  refine ⟨?_,fun h => ⟨a,b,c,d,rfl,rfl,h⟩⟩
  rintro ⟨x,y,u,v,h1,h2,h⟩
  obtain ⟨rfl,rfl⟩ := kp_inj h1
  obtain ⟨rfl,rfl⟩ := kp_inj h2
  exact h

private noncomputable def lexOrder (A R B S : M) : M := rel lexCond ![R,S] (prod A B)

private def lexF : SetTheorySemisentence 5 :=
  “o A R B S. ∃ D, !prod.dfn D A B ∧ !(relF lexCond) o D R S”

private theorem hLex (o A R B S : M) : Holds M ![o,A,R,B,S] lexF ↔ o = lexOrder A R B S := by
  simp only [lexF, Holds, ev_exs, ev_and, ev_app3, hProd]
  simp only [ev_app4 (M := M), hRelF lexCond]
  change (∃ D : M, D = prod A B ∧ o = rel lexCond ![R,S] D) ↔ _
  simp [lexOrder]

private theorem en_lex {A R B S a b c d : M} (ha : a ∈ A) (hb : b ∈ B) (hc : c ∈ A) (hd : d ∈ B) :
    En (lexOrder A R B S) (kp a b) (kp c d) ↔ En R a c ∨ a = c ∧ En S b d := by
  rw [lexOrder, en_rel, lex_eval]
  exact ⟨fun h => h.2.2, fun h => ⟨kp_mem_prod.mpr ⟨ha,hb⟩,kp_mem_prod.mpr ⟨hc,hd⟩,h⟩⟩

private def fiberCond : SetTheorySemisentence 3 := “b W a. !enF W a b”

private theorem hFiberCond (b W a : M) : Holds M ![b,W,a] fiberCond ↔ En W a b := by
  simp only [fiberCond, ev_app3, holds_en]
  rfl

private theorem wo_lex {A R B S : M} (hR : WO A R) (hS : WO B S) : WO (prod A B) (lexOrder A R B S) := by
  refine ⟨?_,?_,?_⟩
  · intro q hq
    obtain ⟨x,hx,y,hy,e,_⟩ := (mem_rel _ _ _ _).mp hq
    exact ⟨x,hx,y,hy,e⟩
  · intro x hx y hy h
    obtain ⟨a,ha,b,hb,rfl⟩ := (mem_prod _ _ _).mp hx
    obtain ⟨c,hc,d,hd,rfl⟩ := (mem_prod _ _ _).mp hy
    have h1 := (en_lex ha hb hc hd).mp h.1
    have h2 := (en_lex hc hd ha hb).mp h.2
    rcases h1 with h1 | ⟨rfl,h1⟩
    · rcases h2 with h2 | ⟨rfl,_⟩
      · exact hR.2.1 a ha c hc ⟨h1,h2⟩
      · exact hR.2.1 c ha c ha ⟨h1,h1⟩
    · rcases h2 with h2 | ⟨_,h2⟩
      · exact hR.2.1 a ha a ha ⟨h2,h2⟩
      · exact hS.2.1 b hb d hd ⟨h1,h2⟩
  · intro W hW hn
    have hw {a b : M} (h : En W a b) : a ∈ A ∧ b ∈ B := kp_mem_prod.mp (hW _ h)
    have hne : ∃ x : M, x ∈ fst W := by
      obtain ⟨q,hq⟩ := hn
      obtain ⟨a,ha,b,hb,rfl⟩ := (mem_prod _ _ _).mp (hW _ hq)
      exact ⟨a,mem_fst.mpr ⟨b,hq⟩⟩
    obtain ⟨a,ha,hmin⟩ := hR.2.2 _ (fun x hx => (hw (mem_fst.mp hx).choose_spec).1) hne
    obtain ⟨b0,hb0⟩ := mem_fst.mp ha
    obtain ⟨b,hb,hab,hmin'⟩ := hS.least fiberCond ![W,a] ⟨b0,(hw hb0).2,(hFiberCond _ _ _).mpr hb0⟩
    have hab := (hFiberCond _ _ _).mp hab
    refine ⟨kp a b,hab,fun q hq hne => ?_⟩
    obtain ⟨c,hc,d,hd,rfl⟩ := (mem_prod _ _ _).mp (hW _ hq)
    apply (en_lex (hw hab).1 hb hc hd).mpr
    by_cases h : a = c
    · subst c
      exact Or.inr ⟨rfl,hmin' d hd ((hFiberCond _ _ _).mpr hq) (fun e => hne (e ▸ rfl))⟩
    · exact Or.inl (hmin c (mem_fst.mpr ⟨d,hq⟩) (Ne.symm h))

private theorem lex_map {N : Model} (e : TransEmb M N) (A R B S : M) :
    e.f (lexOrder A R B S) = lexOrder (e.f A) (e.f R) (e.f B) (e.f S) := by
  unfold lexOrder
  rw [rel_map e, e.prod_eq]
  · congr 1
    funext j
    fin_cases j <;> rfl
  intro x hx y hy
  obtain ⟨a,ha,b,hb,rfl⟩ := (mem_prod _ _ _).mp hx
  obtain ⟨c,hc,d,hd,rfl⟩ := (mem_prod _ _ _).mp hy
  rw [show e.f ∘ ![R,S] = ![e.f R,e.f S] from funext (fun j => by fin_cases j <;> rfl)]
  change Holds M ![kp a b,kp c d,R,S] lexCond ↔ Holds N ![e.f (kp a b),e.f (kp c d),e.f R,e.f S] lexCond
  rw [e.kp_eq,e.kp_eq,lex_eval,lex_eval,e.en_iff,e.en_iff,e.inj.eq_iff]

private def minPreF : SetTheorySemisentence 4 :=
  “x y G R. !enF G x y ∧ ∀ z, !enF G z y → (z = x ∨ !enF R x z)”

private def MinPre (G R x y : M) : Prop := En G x y ∧ ∀ z : M, En G z y → z = x ∨ En R x z

private theorem hMinPre (x y G R : M) : Holds M ![x,y,G,R] minPreF ↔ MinPre G R x y := by
  simp only [minPreF, Holds, ev_and, ev_all, ev_imp, ev_or, ev_eq_op, tv_bvar, ev_app3, holds_en]
  rfl

private def imLtF : SetTheorySemisentence 4 :=
  “a b G R. ∃ x z, !minPreF x a G R ∧ !minPreF z b G R ∧ !enF R x z”

private theorem hImLt (a b G R : M) : Holds M ![a,b,G,R] imLtF ↔
    ∃ x z : M, MinPre G R x a ∧ MinPre G R z b ∧ En R x z := by
  simp only [imLtF, Holds, ev_exs, ev_and, ev_app4 (M := M), ev_app3, hMinPre, holds_en]
  rfl

private noncomputable def imageOrder (G R : M) : M := rel imLtF ![G,R] (snd G)

private def imageOrderF : SetTheorySemisentence 3 :=
  “O G R. ∃ B, !sndF B G ∧ !(relF imLtF) O B G R”

private theorem hImageOrder (O G R : M) : Holds M ![O,G,R] imageOrderF ↔ O = imageOrder G R := by
  simp only [imageOrderF, Holds, ev_exs, ev_and, ev_app2, hSnd, ev_app4 (M := M), hRelF imLtF]
  change (∃ B : M, B = snd G ∧ O = rel imLtF ![G,R] B) ↔ _
  simp [imageOrder]

private theorem wo_image {A R G : M} (hR : WO A R)
    (hdom : ∀ a b : M, En G a b → a ∈ A)
    (hfunc : ∀ a b c : M, En G a b → En G a c → b = c) : WO (snd G) (imageOrder G R) := by
  have hn {a x z : M} (hx : MinPre G R x a) (hz : MinPre G R z a) : x = z := by
    by_contra h
    exact hR.2.1 x (hdom x _ hx.1) z (hdom z _ hz.1)
      ⟨(hx.2 z hz.1).resolve_left (Ne.symm h),(hz.2 x hx.1).resolve_left h⟩
  refine ⟨?_,?_,?_⟩
  · intro q hq
    obtain ⟨x,hx,y,hy,e,_⟩ := (mem_rel _ _ _ _).mp hq
    exact ⟨x,hx,y,hy,e⟩
  · intro a ha b hb ⟨h₁,h₂⟩
    obtain ⟨x,z,hx,hz,hxz⟩ := (hImLt _ _ _ _).mp ((en_rel _ _ _ _ _).mp h₁).2.2
    obtain ⟨z',x',hz',hx',hzx⟩ := (hImLt _ _ _ _).mp ((en_rel _ _ _ _ _).mp h₂).2.2
    rw [← hn hx hx', ← hn hz hz'] at hzx
    exact hR.2.1 x (hdom x _ hx.1) z (hdom z _ hz.1) ⟨hxz,hzx⟩
  · intro W hW hw
    let φ : SetTheorySemisentence 3 := “x G W. ∃ y ∈ W, !enF G x y”
    have hφ (x : M) : Holds M ![x,G,W] φ ↔ ∃ y ∈ W, En G x y := by
      simp only [φ, Holds, ev_bexsMem, tv_bvar, ev_app3, holds_en]
      rfl
    obtain ⟨b,hb⟩ := hw
    obtain ⟨x,hx⟩ := mem_snd.mp (hW b hb)
    obtain ⟨a,ha,ha',hmin⟩ := hR.least φ ![G,W] ⟨x,hdom _ _ hx,(hφ _).mpr ⟨b,hb,hx⟩⟩
    obtain ⟨y,hy,hay⟩ := (hφ _).mp ha'
    have hmy : MinPre G R a y := ⟨hay,fun z hz => by
      by_cases h : z = a
      · exact Or.inl h
      · exact Or.inr (hmin z (hdom _ _ hz) ((hφ _).mpr ⟨y,hy,hz⟩) h)⟩
    refine ⟨y,hy,fun z hz hne => ?_⟩
    obtain ⟨p,hp⟩ := mem_snd.mp (hW z hz)
    let ψ : SetTheorySemisentence 3 := “x G y. !enF G x y”
    have hψ (x b : M) : Holds M ![x,G,b] ψ ↔ En G x b := by
      simp only [ψ,ev_app3,holds_en]
      rfl
    obtain ⟨q,hq,hq',hl⟩ := hR.least ψ ![G,z] ⟨p,hdom _ _ hp,(hψ _ _).mpr hp⟩
    have hqz := (hψ _ _).mp hq'
    have hmz : MinPre G R q z := ⟨hqz,fun t ht => by
      by_cases h : t = q
      · exact Or.inl h
      · exact Or.inr (hl t (hdom _ _ ht) ((hψ _ _).mpr ht) h)⟩
    refine (en_rel _ _ _ _ _).mpr ⟨hW _ hy,hW _ hz,(hImLt _ _ _ _).mpr ⟨a,q,hmy,hmz,?_⟩⟩
    exact hmin q hq ((hφ _).mpr ⟨z,hz,hqz⟩) (fun h => hne (hfunc _ _ _ (h ▸ hqz) hay))

private theorem minPre_map {N : Model} (e : TransEmb M N) {G R a b : M} :
    MinPre (e.f G) (e.f R) (e.f a) (e.f b) ↔ MinPre G R a b := by
  unfold MinPre
  rw [e.en_iff]
  apply and_congr_right
  intro _
  constructor
  · intro h z hz
    simpa only [e.en_iff,e.inj.eq_iff] using h (e.f z) (e.en_iff.mpr hz)
  · intro h z hz
    obtain ⟨t,rfl⟩ := (e.en_down hz).1
    simpa only [e.en_iff,e.inj.eq_iff] using h t (e.en_iff.mp hz)

private theorem imageOrder_map {N : Model} (e : TransEmb M N) (G R : M) :
    e.f (imageOrder G R) = imageOrder (e.f G) (e.f R) := by
  unfold imageOrder
  rw [rel_map e, e.snd_eq]
  · congr 1
    funext j
    fin_cases j <;> rfl
  intro a ha b hb
  rw [show e.f ∘ ![G,R] = ![e.f G,e.f R] from funext (fun j => by fin_cases j <;> rfl)]
  change Holds M ![a,b,G,R] imLtF ↔ Holds N ![e.f a,e.f b,e.f G,e.f R] imLtF
  rw [hImLt,hImLt]
  constructor
  · rintro ⟨x,z,hx,hz,hxz⟩
    exact ⟨e.f x,e.f z,(minPre_map e).mpr hx,(minPre_map e).mpr hz,e.en_iff.mpr hxz⟩
  · rintro ⟨x,z,hx,hz,hxz⟩
    obtain ⟨u,rfl⟩ := (e.en_down hx.1).1
    obtain ⟨v,rfl⟩ := (e.en_down hz.1).1
    exact ⟨u,v,(minPre_map e).mp hx,(minPre_map e).mp hz,e.en_iff.mp hxz⟩

private theorem hUnion (o A B : M) : Holds M ![o,A,B] union.dfn ↔ o = upair A B := by
  simp only [union.dfn, Holds, ev_all, ev_imp, ev_app3, ev_app2, hPair, hJoin]
  change (∀ z : M, z = pair A B → o = join z) ↔ _
  simp [upair]

private def extCond : SetTheorySemisentence 5 :=
  “a b A R S. (a ∈ A ∧ b ∈ A ∧ !enF R a b) ∨ (a ∈ A ∧ b ∉ A) ∨ (a ∉ A ∧ b ∉ A ∧ !enF S a b)”

private theorem hExtCond (a b A R S : M) : Holds M ![a,b,A,R,S] extCond ↔
    (a ∈ A ∧ b ∈ A ∧ En R a b) ∨ (a ∈ A ∧ b ∉ A) ∨ (a ∉ A ∧ b ∉ A ∧ En S a b) := by
  simp only [extCond, Holds, ev_or, ev_and, ev_neg, ev_mem_op, tv_bvar, ev_app3, holds_en]
  rfl

private noncomputable def extOrder (A R B S : M) : M := rel extCond ![A,R,S] (upair A B)

private def extOrderF : SetTheorySemisentence 5 :=
  “o A R B S. ∃ C, !union.dfn C A B ∧ !(relF extCond) o C A R S”

private theorem hExtOrder (o A R B S : M) : Holds M ![o,A,R,B,S] extOrderF ↔ o = extOrder A R B S := by
  simp only [extOrderF, Holds, ev_exs, ev_and, ev_app3, hUnion, ev_app5 (M := M), hRelF extCond]
  change (∃ C : M, C = upair A B ∧ o = rel extCond ![A,R,S] C) ↔ _
  simp [extOrder]

private def Ext (A R B S : M) : Prop := Sub A B ∧ Sub R S ∧ ∀ a ∈ A, ∀ b ∈ B, b ∉ A → En S a b

private theorem ext_refl (A R : M) : Ext A R A R := ⟨fun _ h => h,fun _ h => h,fun _ _ _ h hn => (hn h).elim⟩

private theorem ext_trans {A R B S C T : M} (h : Ext A R B S) (k : Ext B S C T) : Ext A R C T := by
  refine ⟨fun a ha => k.1 a (h.1 a ha),fun q hq => k.2.1 q (h.2.1 q hq),fun a ha b hb hba => ?_⟩
  by_cases hb' : b ∈ B
  · exact k.2.1 _ (h.2.2 _ ha _ hb' hba)
  · exact k.2.2 _ (h.1 _ ha) _ hb hb'

private theorem extend_wo {A R B S : M} (hR : WO A R) (hS : WO B S) :
    WO (upair A B) (extOrder A R B S) ∧ Ext A R (upair A B) (extOrder A R B S) := by
  have hEn {a b : M} : En (extOrder A R B S) a b ↔
      a ∈ upair A B ∧ b ∈ upair A B ∧ ((a ∈ A ∧ b ∈ A ∧ En R a b) ∨
        (a ∈ A ∧ b ∉ A) ∨ (a ∉ A ∧ b ∉ A ∧ En S a b)) :=
    (en_rel _ _ _ _ _).trans (and_congr_right fun _ => and_congr_right fun _ => hExtCond _ _ _ _ _)
  have subA : Sub A (upair A B) := fun z hz => (mem_upair _ _ _).mpr (Or.inl hz)
  refine ⟨⟨?_,?_,?_⟩,subA,?_,fun a ha b hb hba => hEn.mpr ⟨subA _ ha,hb,Or.inr (Or.inl ⟨ha,hba⟩)⟩⟩
  · intro q hq
    obtain ⟨a,ha,b,hb,e,_⟩ := (mem_rel _ _ _ _).mp hq
    exact ⟨a,ha,b,hb,e⟩
  · intro a ha b hb ⟨h₁,h₂⟩
    have h₁ := (hEn.mp h₁).2.2
    have h₂ := (hEn.mp h₂).2.2
    rw [mem_upair] at ha hb
    have hr := hR.2.1 a
    have hs := hS.2.1 a
    rcases h₁ with ⟨ha',hb',hr'⟩ | ⟨ha',hb'⟩ | ⟨ha',hb',hs'⟩
    · exact (h₂.elim (fun h => hr ha' b hb' ⟨hr',h.2.2⟩) (by tauto))
    · tauto
    · have haB := ha.resolve_left ha'
      have hbB := hb.resolve_left hb'
      exact (h₂.elim (by tauto) (fun h => h.elim (by tauto) (fun h => hs haB b hbB ⟨hs',h.2.2⟩)))
  · intro W hW hne
    have H (z w : M) : Holds M ![z,w] (“x W. x ∈ W”) ↔ z ∈ w := by
      simp only [Holds, ev_mem_op, tv_bvar]
      rfl
    by_cases h : ∃ w ∈ W, w ∈ A
    · obtain ⟨x,hx,hx',hm⟩ := hR.least (“x W. x ∈ W”) ![W] (by
        obtain ⟨w,hw,ha⟩ := h
        exact ⟨w,ha,(H _ _).mpr hw⟩)
      have hxW := (H _ _).mp hx'
      refine ⟨x,hxW,fun y hy hne => hEn.mpr ⟨hW _ hxW,hW _ hy,?_⟩⟩
      by_cases hyA : y ∈ A
      · exact Or.inl ⟨hx,hyA,hm y hyA ((H _ _).mpr hy) hne⟩
      · exact Or.inr (Or.inl ⟨hx,hyA⟩)
    · have hnot (x : M) (hx : x ∈ W) : x ∉ A := fun ha => h ⟨x,hx,ha⟩
      have hB : Sub W B := fun x hx => ((mem_upair _ _ _).mp (hW x hx)).resolve_left (hnot _ hx)
      obtain ⟨x,hx,hm⟩ := hS.2.2 W hB hne
      exact ⟨x,hx,fun y hy hne => hEn.mpr ⟨hW _ hx,hW _ hy,Or.inr (Or.inr ⟨hnot _ hx,hnot _ hy,hm y hy hne⟩)⟩⟩
  · intro q hq
    obtain ⟨a,ha,b,hb,rfl⟩ := hR.1 q hq
    exact hEn.mpr ⟨subA _ ha,subA _ hb,Or.inl ⟨ha,hb,hq⟩⟩

private theorem extOrder_map {N : Model} (i : TransEmb M N) (A R B S : M) :
    i.f (extOrder A R B S) = extOrder (i.f A) (i.f R) (i.f B) (i.f S) := by
  unfold extOrder
  rw [rel_map i]
  · have he : i.f ∘ ![A,R,S] = ![i.f A,i.f R,i.f S] := by funext j; fin_cases j <;> rfl
    rw [he]
    simp only [upair,i.join_eq,i.pair_eq]
  · intro x hx y hy
    rw [show i.f ∘ ![A,R,S] = ![i.f A,i.f R,i.f S] from funext (fun j => by fin_cases j <;> rfl)]
    change Holds M ![x,y,A,R,S] extCond ↔ Holds N ![i.f x,i.f y,i.f A,i.f R,i.f S] extCond
    simp only [hExtCond,i.en_iff,i.iff_mem]

private theorem TransEmb.kp_down {N : Model} (e : TransEmb M N) {s : M} {a b : N}
    (h : e.f s = kp a b) : ∃ x y : M, e.f x = a ∧ e.f y = b ∧ s = kp x y := by
  have ha : pair a a ∈ e.f s := h.symm ▸ (mem_pair _ _ _).mpr (Or.inl rfl)
  have hb : pair a b ∈ e.f s := h.symm ▸ (mem_pair _ _ _).mpr (Or.inr rfl)
  obtain ⟨u,hu⟩ := e.down ha
  obtain ⟨v,hv⟩ := e.down hb
  obtain ⟨x,hx⟩ := e.down (hu.symm ▸ (mem_pair a a a).mpr (Or.inl rfl))
  obtain ⟨y,hy⟩ := e.down (hv.symm ▸ (mem_pair a b b).mpr (Or.inr rfl))
  exact ⟨x,y,hx,hy,e.inj (by rw [e.kp_eq,hx,hy,h])⟩

private structure Recipe where
  form : SetTheorySemisentence 4
  run : (M : Model) → M → M → M → M
  spec : ∀ (M : Model) (a b c y : M), Holds M ![a,b,c,y] form ↔ y = run M a b c
  map : ∀ {M N : Model} (e : TransEmb M N) (a b c : M), e.f (run M a b c) = run N (e.f a) (e.f b) (e.f c)

private def runCodeF (r : Recipe) : SetTheorySemisentence 2 :=
  “x y. ∃ a b c d, !kpair.dfn x a d ∧ !kpair.dfn d b c ∧ !(r.form) a b c y”

private theorem hRunCode (r : Recipe) (q y : M) : Holds M ![q,y] (runCodeF r) ↔
    ∃ a b c : M, q = kp a (kp b c) ∧ y = r.run M a b c := by
  simp only [runCodeF, Holds, ev_exs, ev_and, ev_app3, ev_app4 (M := M), holds_kpair, r.spec]
  change (∃ a b c d : M, q = kp a d ∧ d = kp b c ∧ y = r.run M a b c) ↔ _
  aesop

private theorem runCode_eq (r : Recipe) (a b c y : M) :
    Holds M ![kp a (kp b c),y] (runCodeF r) ↔ y = r.run M a b c := by
  rw [hRunCode]
  refine ⟨?_,fun h => ⟨a,b,c,rfl,h⟩⟩
  rintro ⟨x,z,w,h,hy⟩
  have hx := kp_inj h
  have hz := kp_inj hx.2
  rw [← hx.1, ← hz.1, ← hz.2] at hy
  exact hy

private noncomputable def tripleDom (A : M) := prod A (prod A A)

private theorem triple_cases {A q : M} (h : q ∈ tripleDom A) :
    ∃ a ∈ A, ∃ b ∈ A, ∃ c ∈ A, q = kp a (kp b c) := by
  obtain ⟨a,ha,d,hd,rfl⟩ := (mem_prod _ _ _).mp h
  obtain ⟨b,hb,c,hc,rfl⟩ := (mem_prod _ _ _).mp hd
  exact ⟨a,ha,b,hb,c,hc,rfl⟩

private def graphCond (r : Recipe) : SetTheorySemisentence 2 :=
  “x q. ∃ y, !(runCodeF r) x y ∧ !kpair.dfn q x y”

private theorem hGraphCond (r : Recipe) (x q : M) : Holds M ![x,q] (graphCond r) ↔
    ∃ y : M, Holds M ![x,y] (runCodeF r) ∧ q = kp x y := by
  simp only [graphCond, Holds, ev_exs, ev_and, ev_app2, ev_app3, holds_kpair]
  rfl

private theorem graph_exists (r : Recipe) (A : M) : ∃ G : M, ∀ q : M,
    q ∈ G ↔ ∃ x ∈ tripleDom A, ∃ y : M, Holds M ![x,y] (runCodeF r) ∧ q = kp x y := by
  obtain ⟨G,hG⟩ := rep_on (graphCond r) ![] (tripleDom A) (by
    intro x hx
    obtain ⟨a,ha,b,hb,c,hc,rfl⟩ := triple_cases hx
    refine ⟨kp (kp a (kp b c)) (r.run M a b c),(hGraphCond _ _ _).mpr ⟨_,(runCode_eq _ _ _ _ _).mpr rfl,rfl⟩,?_⟩
    intro q hq
    obtain ⟨y,hy,hq⟩ := (hGraphCond _ _ _).mp hq
    rwa [(runCode_eq _ _ _ _ _).mp hy] at hq)
  exact ⟨G,fun q => (hG q).trans (exists_congr fun x => and_congr_right fun _ => hGraphCond _ _ _)⟩

private noncomputable def graph (r : Recipe) (A : M) : M := (graph_exists r A).choose

private theorem graph_mem (r : Recipe) (A q : M) : q ∈ graph r A ↔
    ∃ x ∈ tripleDom A, ∃ y : M, Holds M ![x,y] (runCodeF r) ∧ q = kp x y := (graph_exists r A).choose_spec q

private theorem en_graph (r : Recipe) (A x y : M) : En (graph r A) x y ↔
    x ∈ tripleDom A ∧ Holds M ![x,y] (runCodeF r) := by
  unfold En
  rw [graph_mem]
  refine ⟨?_,fun ⟨hx,hy⟩ => ⟨x,hx,y,hy,rfl⟩⟩
  rintro ⟨u,hu,v,hv,h⟩
  obtain ⟨rfl,rfl⟩ := kp_inj h
  exact ⟨hu,hv⟩

private def graphF (r : Recipe) : SetTheorySemisentence 2 :=
  “G A. ∃ D E, !prod.dfn E A A ∧ !prod.dfn D A E ∧
    ∀ q, q ∈ G ↔ ∃ x ∈ D, ∃ y, !(runCodeF r) x y ∧ !kpair.dfn q x y”

private theorem hGraph (r : Recipe) (G A : M) : Holds M ![G,A] (graphF r) ↔ G = graph r A := by
  simp only [graphF, Holds, ev_exs, ev_and, ev_all, ev_iff, ev_bexsMem, ev_mem_op, tv_bvar,
    ev_app3, ev_app2, hProd, holds_kpair]
  change (∃ D E : M, E = prod A A ∧ D = prod A E ∧
    ∀ q : M, q ∈ G ↔ ∃ x ∈ D, ∃ y : M, Holds M ![x,y] (runCodeF r) ∧ q = kp x y) ↔ _
  refine ⟨?_,?_⟩
  · rintro ⟨D,E,rfl,rfl,h⟩
    exact extensionality fun q => (h q).trans (graph_mem r A q).symm
  · rintro rfl
    exact ⟨tripleDom A,prod A A,rfl,rfl,graph_mem r A⟩

private theorem graph_map {N : Model} (i : TransEmb M N) (r : Recipe) (A : M) :
    i.f (graph r A) = graph r (i.f A) := by
  have hm {q : M} (h : q ∈ graph r A) : i.f q ∈ graph r (i.f A) := by
    obtain ⟨x,hx,y,hy,rfl⟩ := (graph_mem _ _ _).mp h
    obtain ⟨a,ha,b,hb,c,hc,rfl⟩ := triple_cases hx
    rw [runCode_eq] at hy
    subst y
    apply (graph_mem _ _ _).mpr
    refine ⟨kp (i.f a) (kp (i.f b) (i.f c)),kp_mem_prod.mpr ⟨i.iff_mem.mpr ha,
      kp_mem_prod.mpr ⟨i.iff_mem.mpr hb,i.iff_mem.mpr hc⟩⟩,r.run N (i.f a) (i.f b) (i.f c),
      (runCode_eq _ _ _ _ _).mpr rfl,?_⟩
    simp only [i.kp_eq,r.map]
  have hr {q : N} (h : q ∈ graph r (i.f A)) : ∃ w ∈ graph r A, i.f w = q := by
    obtain ⟨x,hx,y,hy,rfl⟩ := (graph_mem _ _ _).mp h
    obtain ⟨a,ha,b,hb,c,hc,rfl⟩ := triple_cases hx
    obtain ⟨a',rfl⟩ := i.down ha
    obtain ⟨b',rfl⟩ := i.down hb
    obtain ⟨c',rfl⟩ := i.down hc
    rw [runCode_eq] at hy
    subst y
    refine ⟨kp (kp a' (kp b' c')) (r.run M a' b' c'),(en_graph _ _ _ _).mpr ⟨kp_mem_prod.mpr
      ⟨i.iff_mem.mp ha,kp_mem_prod.mpr ⟨i.iff_mem.mp hb,i.iff_mem.mp hc⟩⟩,(runCode_eq _ _ _ _ _).mpr rfl⟩,?_⟩
    simp only [i.kp_eq,r.map]
  exact i.by_mem (fun z => ⟨fun h => by obtain ⟨w,hw,he⟩ := hr h; exact i.inj he ▸ hw,hm⟩)
    (fun z hz => by obtain ⟨w,_,he⟩ := hr hz; exact ⟨w,he⟩)

private noncomputable def imageCarrier (r : Recipe) (A : M) : M := snd (graph r A)
private noncomputable def codeOrder (A R : M) : M := lexOrder A R (prod A A) (lexOrder A R A R)
private noncomputable def stepOrder (r : Recipe) (A R : M) : M :=
  extOrder A R (imageCarrier r A) (imageOrder (graph r A) (codeOrder A R))

private def stepPairF (r : Recipe) : SetTheorySemisentence 4 :=
  “A R B S. ∃ G E P Q T U, !((graphF r)) G A ∧ !sndF E G ∧ !prod.dfn P A A ∧
    !lexF Q A R A R ∧ !lexF T A R P Q ∧ !imageOrderF U G T ∧ !union.dfn B A E ∧ !extOrderF S A R E U”

private theorem hStepPair (r : Recipe) (A R B S : M) : Holds M ![A,R,B,S] (stepPairF r) ↔
    B = upair A (imageCarrier r A) ∧ S = stepOrder r A R := by
  simp only [stepPairF, Holds, ev_exs, ev_and, ev_app2, ev_app3, ev_app5 (M := M), hGraph, hSnd,
    hProd, hLex, hImageOrder, hUnion, hExtOrder]
  change (∃ G E P Q T U : M, G = graph r A ∧ E = snd G ∧ P = prod A A ∧ Q = lexOrder A R A R ∧
    T = lexOrder A R P Q ∧ U = imageOrder G T ∧ B = upair A E ∧ S = extOrder A R E U) ↔ _
  simp [imageCarrier,codeOrder,stepOrder]

private theorem step_good (r : Recipe) {A R : M} (h : WO A R) :
    WO (upair A (imageCarrier r A)) (stepOrder r A R) ∧ Ext A R (upair A (imageCarrier r A)) (stepOrder r A R) := by
  apply extend_wo h
  refine wo_image (wo_lex h (wo_lex h h)) (fun a b hab => ((en_graph _ _ _ _).mp hab).1) ?_
  intro x y z hy hz
  obtain ⟨a,ha,b,hb,c,hc,rfl⟩ := triple_cases ((en_graph _ _ _ _).mp hy).1
  exact ((runCode_eq _ _ _ _ _).mp ((en_graph _ _ _ _).mp hy).2).trans
    ((runCode_eq _ _ _ _ _).mp ((en_graph _ _ _ _).mp hz).2).symm

private theorem step_closed (r : Recipe) {A : M} (a b c : M) (ha : a ∈ A) (hb : b ∈ A) (hc : c ∈ A) :
    r.run M a b c ∈ upair A (imageCarrier r A) :=
  (mem_upair _ _ _).mpr (Or.inr (mem_snd.mpr ⟨kp a (kp b c),(en_graph _ _ _ _).mpr
    ⟨kp_mem_prod.mpr ⟨ha,kp_mem_prod.mpr ⟨hb,hc⟩⟩,(runCode_eq _ _ _ _ _).mpr rfl⟩⟩))

private def stepF (r : Recipe) : SetTheorySemisentence 2 :=
  “x y. (∃ A R B S, !kpair.dfn x A R ∧ !kpair.dfn y B S ∧ !(stepPairF r) A R B S) ∨
    ((∀ A R, ¬ !kpair.dfn x A R) ∧ !isEmpty y)”

private theorem hStep (r : Recipe) (x y : M) : Holds M ![x,y] (stepF r) ↔
    (∃ A R : M, x = kp A R ∧ y = kp (upair A (imageCarrier r A)) (stepOrder r A R)) ∨
    ((∀ A R : M, x ≠ kp A R) ∧ y = zero M) := by
  simp only [stepF, Holds, ev_or, ev_exs, ev_and, ev_all, ev_neg, ev_app3, ev_app4 (M := M),
    ev_app1, holds_kpair, hStepPair, hEmpty]
  change ((∃ A R B S : M, x = kp A R ∧ y = kp B S ∧ B = upair A (imageCarrier r A) ∧ S = stepOrder r A R) ∨
    ((∀ A R : M, x ≠ kp A R) ∧ y = zero M)) ↔ _
  aesop

private theorem hStep_kp (r : Recipe) (A R y : M) : Holds M ![kp A R,y] (stepF r) ↔
    y = kp (upair A (imageCarrier r A)) (stepOrder r A R) := by
  rw [hStep]
  refine ⟨?_,fun h => Or.inl ⟨A,R,rfl,h⟩⟩
  rintro (⟨B,S,h,h'⟩ | ⟨h,_⟩)
  · obtain ⟨rfl,rfl⟩ := kp_inj h
    exact h'
  · exact (h A R rfl).elim

private theorem step_func (r : Recipe) : Functional M (stepF r) := by
  intro x
  by_cases hx : ∃ A R : M, x = kp A R
  · obtain ⟨A,R,rfl⟩ := hx
    exact ⟨_,(hStep_kp _ _ _ _).mpr rfl,fun _ => (hStep_kp _ _ _ _).mp⟩
  · refine ⟨zero M,(hStep _ _ _).mpr (Or.inr ⟨fun a b h => hx ⟨a,b,h⟩,rfl⟩),?_⟩
    intro y hy
    rcases (hStep _ _ _).mp hy with ⟨a,b,h,_⟩ | ⟨_,h⟩
    · exact (hx ⟨a,b,h⟩).elim
    · exact h

private theorem step_map {N : Model} (e : TransEmb M N) (r : Recipe) {x y : M}
    (h : Holds M ![x,y] (stepF r)) : Holds N ![e.f x,e.f y] (stepF r) := by
  apply (hStep _ _ _).mpr
  rcases (hStep _ _ _).mp h with ⟨A,R,rfl,rfl⟩ | ⟨hn,rfl⟩
  · refine Or.inl ⟨e.f A,e.f R,e.kp_eq _ _,?_⟩
    simp only [stepOrder,codeOrder,imageCarrier,e.kp_eq,upair,e.join_eq,e.pair_eq,extOrder_map,
      imageOrder_map,graph_map,e.snd_eq,lex_map,e.prod_eq]
  · exact Or.inr ⟨fun A R he => by obtain ⟨a,b,_,_,he'⟩ := e.kp_down he; exact hn a b he',e.zero_eq⟩

private noncomputable def kpRecipe : Recipe where
  form := “a b c y. !kpair.dfn y a b”
  run := fun M a b _ => kp (M := M) a b
  spec := by
    intro M a b c y
    simp only [ev_app3,holds_kpair]
    rfl
  map i a b c := i.kp_eq a b

private noncomputable def singletonRecipe : Recipe where
  form := “a b c y. !doubleton.dfn y a a”
  run := fun M a _ _ => pair (M := M) a a
  spec := by
    intro M a b c y
    simp only [ev_app3,hPair]
    rfl
  map i a b c := i.pair_eq a a

private noncomputable def prodRecipe : Recipe where
  form := “a b c y. !prod.dfn y a b”
  run := fun M a b _ => prod (M := M) a b
  spec := by
    intro M a b c y
    simp only [ev_app3,hProd]
    rfl
  map i a b c := i.prod_eq a b

private noncomputable def unionRecipe : Recipe where
  form := “a b c y. !union.dfn y a b”
  run := fun M a b _ => upair (M := M) a b
  spec := by
    intro M a b c y
    simp only [ev_app3,hUnion]
    rfl
  map i a b c := by simp only [upair,i.join_eq,i.pair_eq]

private noncomputable def sndRecipe : Recipe where
  form := “a b c y. !sndF y a”
  run := fun M a _ _ => snd (M := M) a
  spec := by
    intro M a b c y
    simp only [ev_app2,hSnd]
    rfl
  map i a b c := i.snd_eq a

private def Absolute4 (φ : SetTheorySemisentence 4) : Prop :=
  ∀ {M N : Model} (i : TransEmb M N) (x a b c : M),
    Holds M ![x,a,b,c] φ ↔ Holds N ![i.f x,i.f a,i.f b,i.f c] φ

private noncomputable def cutRecipe (φ : SetTheorySemisentence 4) (hφ : Absolute4 φ) : Recipe where
  form := “a b c y. !(setF (“x a b c. x ∈ a ∧ !φ x a b c”)) y a b c”
  run := fun M a b c => cut (M := M) φ ![a,b,c] a
  spec := by
    intro M a b c y
    rw [ev_app4 (M := M), hSetF]
    have h (x : M) : Holds M ![x,a,b,c] (“x a b c. x ∈ a ∧ !φ x a b c”) ↔
        x ∈ a ∧ Holds M ![x,a,b,c] φ := by
      simp only [Holds,ev_and,ev_mem_op,tv_bvar,ev_app4 (M := M)]
      rfl
    refine ⟨fun hY => extensionality fun x => (hY x).trans ((h x).trans (mem_cut φ ![a,b,c] a x).symm),?_⟩
    intro he x
    rw [he]
    exact (mem_cut φ ![a,b,c] a x).trans (h x).symm
  map := by
    intro M N i a b c
    rw [cut_map i]
    · congr 1
      funext j
      fin_cases j <;> rfl
    · intro x hx
      rw [show i.f ∘ ![a,b,c] = ![i.f a,i.f b,i.f c] from funext (fun j => by fin_cases j <;> rfl)]
      exact hφ i x a b c

private noncomputable def prodCutRecipe (φ : SetTheorySemisentence 4) (hφ : Absolute4 φ) : Recipe where
  form := “a b c y. !(setF (“x a b c. !prodCond x a b ∧ !φ x a b c”)) y a b c”
  run := fun M a b c => cut (M := M) φ ![a,b,c] (prod a b)
  spec := by
    intro M a b c y
    rw [ev_app4 (M := M), hSetF]
    have h (x : M) : Holds M ![x,a,b,c] (“x a b c. !prodCond x a b ∧ !φ x a b c”) ↔
        x ∈ prod a b ∧ Holds M ![x,a,b,c] φ := by
      simp only [Holds,ev_and,ev_app3,ev_app4 (M := M),hProdCond,← mem_prod]
      rfl
    refine ⟨fun hY => extensionality fun x => (hY x).trans ((h x).trans (mem_cut φ ![a,b,c] (prod a b) x).symm),?_⟩
    intro he x
    rw [he]
    exact (mem_cut φ ![a,b,c] (prod a b) x).trans (h x).symm
  map := by
    intro M N i a b c
    rw [cut_map i, i.prod_eq]
    · congr 1
      funext j
      fin_cases j <;> rfl
    · intro x hx
      rw [show i.f ∘ ![a,b,c] = ![i.f a,i.f b,i.f c] from funext (fun j => by fin_cases j <;> rfl)]
      exact hφ i x a b c

private def diffCond : SetTheorySemisentence 4 := “x a b c. x ∉ b”
private theorem hDiffCond (x a b c : M) : Holds M ![x,a,b,c] diffCond ↔ x ∉ b := by
  simp only [diffCond,Holds,ev_neg,ev_mem_op,tv_bvar]
  rfl
private noncomputable def diffRecipe : Recipe := cutRecipe diffCond (by
  intro M N i x a b c
  simp only [hDiffCond,i.iff_mem])

private def sliceCond : SetTheorySemisentence 4 := “x a b c. !enF b x c”
private theorem hSliceCond (x a b c : M) : Holds M ![x,a,b,c] sliceCond ↔ En b x c := by
  simp only [sliceCond,ev_app3,holds_en]
  rfl
private noncomputable def sliceRecipe : Recipe := cutRecipe sliceCond (by
  intro M N i x a b c
  simp only [hSliceCond,i.en_iff])

private def headCond : SetTheorySemisentence 4 :=
  “q A X c. ∃ d a t, !kpair.dfn q d a ∧ !kpair.dfn d a t”
private theorem hHeadCond (q A X c : M) : Holds M ![q,A,X,c] headCond ↔ ∃ a t : M, q = kp (kp a t) a := by
  simp only [headCond,Holds,ev_exs,ev_and,ev_app3,holds_kpair]
  change (∃ d a t : M, q = kp d a ∧ d = kp a t) ↔ _
  aesop
private noncomputable def headRecipe : Recipe := prodCutRecipe headCond (by
  intro M N i q A X c
  rw [hHeadCond,hHeadCond]
  constructor
  · rintro ⟨a,t,rfl⟩
    exact ⟨i.f a,i.f t,by simp only [i.kp_eq]⟩
  · rintro ⟨a,t,h⟩
    obtain ⟨d,a',hd,ha,hq⟩ := i.kp_down h
    obtain ⟨b,t',hb,ht,hd'⟩ := i.kp_down hd
    exact ⟨a',t',by rw [hq,hd',i.inj (hb.trans ha.symm)]⟩)

private def liftCond : SetTheorySemisentence 4 :=
  “q A X G. ∃ d u a t, !kpair.dfn q d u ∧ !kpair.dfn d a t ∧ !enF G t u”
private theorem hLiftCond (q A X G : M) : Holds M ![q,A,X,G] liftCond ↔
    ∃ a t u : M, q = kp (kp a t) u ∧ En G t u := by
  simp only [liftCond,Holds,ev_exs,ev_and,ev_app3,holds_kpair,holds_en]
  change (∃ d u a t : M, q = kp d u ∧ d = kp a t ∧ En G t u) ↔ _
  aesop
private noncomputable def liftRecipe : Recipe := prodCutRecipe liftCond (by
  intro M N i q A X G
  rw [hLiftCond,hLiftCond]
  constructor
  · rintro ⟨a,t,u,rfl,h⟩
    exact ⟨i.f a,i.f t,i.f u,by simp only [i.kp_eq],i.en_iff.mpr h⟩
  · rintro ⟨a,t,u,h,he⟩
    obtain ⟨d,u',hd,hu,hq⟩ := i.kp_down h
    obtain ⟨a',t',ha,ht,hd'⟩ := i.kp_down hd
    exact ⟨a',t',u',hq.trans (congrArg (fun d => kp d u') hd'),i.en_iff.mp (ht.symm ▸ hu.symm ▸ he)⟩)

private def atomCond (equality : Bool) : SetTheorySemisentence 4 :=
  if equality then “x A G H. ∃ u v, !enF G x u ∧ !enF H x v ∧ u = v”
  else “x A G H. ∃ u v, !enF G x u ∧ !enF H x v ∧ u ∈ v”

private theorem hAtomCond (equality : Bool) (x A G H : M) : Holds M ![x,A,G,H] (atomCond equality) ↔
    ∃ u v : M, En G x u ∧ En H x v ∧ (if equality then u = v else u ∈ v) := by
  cases equality <;> simp only [atomCond,Bool.false_eq_true,if_false,if_true,Holds,ev_exs,ev_and,
    ev_app3,holds_en,ev_eq_op,ev_mem_op,tv_bvar] <;> rfl

private noncomputable def atomRecipe (equality : Bool) : Recipe := cutRecipe (atomCond equality) (by
  intro M N i x A G H
  rw [hAtomCond,hAtomCond]
  constructor
  · rintro ⟨u,v,hu,hv,h⟩
    refine ⟨i.f u,i.f v,i.en_iff.mpr hu,i.en_iff.mpr hv,?_⟩
    cases equality
    · exact i.iff_mem.mpr h
    · exact congrArg i.f h
  · rintro ⟨u,v,hu,hv,h⟩
    obtain ⟨a,rfl⟩ := (i.en_down hu).2
    obtain ⟨b,rfl⟩ := (i.en_down hv).2
    refine ⟨a,b,i.en_iff.mp hu,i.en_iff.mp hv,?_⟩
    cases equality
    · exact i.iff_mem.mp h
    · exact i.inj h)

private noncomputable def recipes : List Recipe := [kpRecipe,singletonRecipe,prodRecipe,unionRecipe,sndRecipe,
  diffRecipe,sliceRecipe,headRecipe,liftRecipe,atomRecipe true,atomRecipe false]

private def Closed (C : M) : Prop :=
  ∀ r ∈ recipes, ∀ {a b c : M}, a ∈ C → b ∈ C → c ∈ C → r.run M a b c ∈ C

private abbrev Elem (X : M) := {u : M // u ∈ X}

private noncomputable def domain (X : M) : ℕ → M
  | 0 => pair (zero M) (zero M)
  | n+1 => prod X (domain X n)

private noncomputable def tuple (X : M) : ∀ {n : ℕ}, (Fin n → Elem X) → M
  | 0, _ => zero M
  | n+1, e => kp (e 0).1 (tuple X (fun i : Fin n => e i.succ))

private theorem tuple_in_domain (X : M) {n : ℕ} (e : Fin n → Elem X) : tuple X e ∈ domain X n := by
  induction n with
  | zero => exact (mem_pair _ _ _).mpr (Or.inl rfl)
  | succ n ih => exact kp_mem_prod.mpr ⟨(e 0).2,ih _⟩

private theorem domain_closed {X C : M} (h : Closed C) (h0 : zero M ∈ C) (hX : X ∈ C) (n : ℕ) :
    domain X n ∈ C := by
  induction n with
  | zero => exact h singletonRecipe (by simp [recipes]) h0 h0 h0
  | succ n ih => exact h prodRecipe (by simp [recipes]) hX ih h0

private theorem tuple_closed {X C : M} (h : Closed C) (h0 : zero M ∈ C) (hX : Sub X C)
    {n : ℕ} (e : Fin n → Elem X) : tuple X e ∈ C := by
  induction n with
  | zero => exact h0
  | succ n ih => exact h kpRecipe (by simp [recipes]) (hX _ (e 0).2) (ih _) h0

private theorem coordinate {X C : M} (h : Closed C) (h0 : zero M ∈ C) (hX : X ∈ C)
    {n : ℕ} (i : Fin n) : ∃ G ∈ C, ∀ (e : Fin n → Elem X) (u : M), En G (tuple X e) u ↔ u = (e i).1 := by
  induction n with
  | zero => exact i.elim0
  | succ n ih =>
    cases i using Fin.cases with
    | zero =>
      let G := headRecipe.run M (domain X (n+1)) X (zero M)
      refine ⟨G,h headRecipe (by simp [recipes]) (domain_closed h h0 hX _) hX h0,?_⟩
      intro e u
      change kp (tuple X e) u ∈ cut headCond ![domain X (n+1),X,zero M] (prod (domain X (n+1)) X) ↔ _
      rw [mem_cut,hHeadCond,kp_mem_prod]
      refine ⟨?_,fun he => ?_⟩
      · rintro ⟨_,a,t,he⟩
        exact (kp_inj he).2.trans (kp_inj (kp_inj he).1).1.symm
      · subst u
        exact ⟨⟨tuple_in_domain X e,(e 0).2⟩,(e 0).1,tuple X (fun j => e j.succ),rfl⟩
    | succ i =>
      obtain ⟨H,hH,hH'⟩ := ih i
      let G := liftRecipe.run M (domain X (n+1)) X H
      refine ⟨G,h liftRecipe (by simp [recipes]) (domain_closed h h0 hX _) hX hH,?_⟩
      intro e u
      change kp (tuple X e) u ∈ cut liftCond ![domain X (n+1),X,H] (prod (domain X (n+1)) X) ↔ _
      rw [mem_cut,hLiftCond,kp_mem_prod]
      refine ⟨?_,fun he => ?_⟩
      · rintro ⟨_,a,t,v,he,ht⟩
        have hw := kp_inj he
        have hs := kp_inj hw.1
        rw [← hs.2, ← hw.2] at ht
        exact (hH' (fun j => e j.succ) u).mp ht
      · exact ⟨⟨tuple_in_domain X e,he.symm ▸ (e i.succ).2⟩,(e 0).1,tuple X (fun j => e j.succ),u,rfl,
          (hH' (fun j => e j.succ) u).mpr he⟩

private noncomputable def minus (A B : M) : M := diffRecipe.run M A B (zero M)
private theorem mem_minus {A B x : M} : x ∈ minus A B ↔ x ∈ A ∧ x ∉ B := by
  change x ∈ cut diffCond ![A,B,zero M] A ↔ _
  rw [mem_cut,hDiffCond]

private abbrev SatOn (X : M) {n : ℕ} (e : Fin n → Elem X) (φ : SetTheorySemisentence n) : Prop :=
  exEv.choose (fun a b : Elem X => a.1 ∈ b.1) e Empty.elim φ

private def TruthTable {X : M} {n : ℕ} (φ : SetTheorySemisentence n) (A : M) : Prop :=
  Sub A (domain X n) ∧ ∀ e : Fin n → Elem X, tuple X e ∈ A ↔ SatOn X e φ

private theorem var_index {n : ℕ} (t : Semiterm ℒₛₑₜ Empty n) : ∃ i : Fin n, t = #i := by
  cases t with
  | bvar i => exact ⟨i,rfl⟩
  | fvar v => exact v.elim
  | func f _ => exact f.elim

private theorem truth_table {X C : M} (h : Closed C) (h0 : zero M ∈ C) (hX : X ∈ C)
    {n : ℕ} (φ : SetTheorySemisentence n) : ∃ A ∈ C, TruthTable (X := X) φ A := by
  have merge {A B : M} (ha : A ∈ C) (hb : B ∈ C) : upair A B ∈ C :=
    h unionRecipe (by simp [recipes]) ha hb h0
  have remove {A B : M} (ha : A ∈ C) (hb : B ∈ C) : minus A B ∈ C :=
    h diffRecipe (by simp [recipes]) ha hb h0
  have proj {A : M} (ha : A ∈ C) : snd A ∈ C := h sndRecipe (by simp [recipes]) ha h0 h0
  have hsnd {n : ℕ} {A : M} (hd : Sub A (domain X (n+1))) : Sub (snd A) (domain X n) := by
    intro q hq
    obtain ⟨a,ha⟩ := mem_snd.mp hq
    exact (kp_mem_prod.mp (hd _ ha)).2
  have qeval {n : ℕ} {A : M} (hd : Sub A (domain X (n+1))) (e : Fin n → Elem X) :
      tuple X e ∈ snd A ↔ ∃ x : Elem X, tuple X (x :> e) ∈ A := by
    rw [mem_snd]
    refine ⟨?_,fun ⟨x,hx⟩ => ⟨x.1,hx⟩⟩
    rintro ⟨x,hx⟩
    exact ⟨⟨x,(kp_mem_prod.mp (hd _ hx)).1⟩,hx⟩
  have atom {n : ℕ} (r : Bool) (i j : Fin n) : ∃ A ∈ C, Sub A (domain X n) ∧
      ∀ e : Fin n → Elem X, tuple X e ∈ A ↔ if r then (e i).1 = (e j).1 else (e i).1 ∈ (e j).1 := by
    obtain ⟨G,hG,hG'⟩ := coordinate h h0 hX i
    obtain ⟨H,hH,hH'⟩ := coordinate h h0 hX j
    let A := (atomRecipe r).run M (domain X n) G H
    have H₀ (x : M) : x ∈ A ↔ x ∈ domain X n ∧ Holds M ![x,domain X n,G,H] (atomCond r) :=
      mem_cut _ _ _ _
    refine ⟨A,h _ (by cases r <;> simp [recipes]) (domain_closed h h0 hX n) hG hH,
      fun x hx => ((H₀ x).mp hx).1,fun e => ?_⟩
    rw [H₀,hAtomCond,iff_true_intro (tuple_in_domain X e),true_and]
    simp only [hG',hH']
    exact ⟨fun ⟨u,v,hu,hv,hh⟩ => hu ▸ hv ▸ hh,fun h => ⟨_,_,rfl,rfl,h⟩⟩
  induction φ with
  | verum =>
    refine ⟨domain X _,domain_closed h h0 hX _,fun x hx => hx,fun e => ?_⟩
    exact iff_of_true (tuple_in_domain X e) ((exEv.choose_spec.1 _ _ _).mpr trivial)
  | falsum =>
    refine ⟨zero M,h0,fun x hx => (not_mem_zero x hx).elim,fun e => ?_⟩
    exact iff_of_false (not_mem_zero _) (exEv.choose_spec.2.1 _ _ _ |>.mp)
  | rel r v =>
    cases r with
    | eq =>
      obtain ⟨i,hi⟩ := var_index (v 0)
      obtain ⟨j,hj⟩ := var_index (v 1)
      obtain ⟨A,hA,hD,hA'⟩ := atom true i j
      refine ⟨A,hA,hD,fun e => (hA' e).trans ?_⟩
      unfold SatOn
      rw [exEv.choose_spec.2.2.1,hi,hj,tv_bvar,tv_bvar]
      exact Subtype.ext_iff.symm
    | mem =>
      obtain ⟨i,hi⟩ := var_index (v 0)
      obtain ⟨j,hj⟩ := var_index (v 1)
      obtain ⟨A,hA,hD,hA'⟩ := atom false i j
      refine ⟨A,hA,hD,fun e => (hA' e).trans ?_⟩
      unfold SatOn
      rw [exEv.choose_spec.2.2.2.1,hi,hj,tv_bvar,tv_bvar]
      rfl
  | nrel r v =>
    cases r with
    | eq =>
      obtain ⟨i,hi⟩ := var_index (v 0)
      obtain ⟨j,hj⟩ := var_index (v 1)
      obtain ⟨A,hA,hD,hA'⟩ := atom true i j
      refine ⟨minus (domain X _) A,remove (domain_closed h h0 hX _) hA,
        fun x hx => (mem_minus.mp hx).1,fun e => ?_⟩
      unfold SatOn
      rw [mem_minus,iff_true_intro (tuple_in_domain X e),true_and,hA' e,exEv.choose_spec.2.2.2.2.1,hi,hj,tv_bvar,tv_bvar]
      exact not_congr Subtype.ext_iff.symm
    | mem =>
      obtain ⟨i,hi⟩ := var_index (v 0)
      obtain ⟨j,hj⟩ := var_index (v 1)
      obtain ⟨A,hA,hD,hA'⟩ := atom false i j
      refine ⟨minus (domain X _) A,remove (domain_closed h h0 hX _) hA,
        fun x hx => (mem_minus.mp hx).1,fun e => ?_⟩
      unfold SatOn
      rw [mem_minus,iff_true_intro (tuple_in_domain X e),true_and,hA' e,exEv.choose_spec.2.2.2.2.2.1,hi,hj,tv_bvar,tv_bvar]
      rfl
  | and φ ψ hp hq =>
    obtain ⟨A,hA,hDA,hA'⟩ := hp
    obtain ⟨B,hB,hDB,hB'⟩ := hq
    refine ⟨minus A (minus A B),remove hA (remove hA hB),fun x hx => hDA _ (mem_minus.mp hx).1,fun e => ?_⟩
    unfold SatOn
    rw [mem_minus,mem_minus,hA' e,hB' e,exEv.choose_spec.2.2.2.2.2.2.1]
    tauto
  | or φ ψ hp hq =>
    obtain ⟨A,hA,hDA,hA'⟩ := hp
    obtain ⟨B,hB,hDB,hB'⟩ := hq
    refine ⟨upair A B,merge hA hB,fun x hx => ((mem_upair _ _ _).mp hx).elim (hDA x) (hDB x),fun e => ?_⟩
    unfold SatOn
    rw [mem_upair,hA' e,hB' e,exEv.choose_spec.2.2.2.2.2.2.2.1]
  | exs φ hp =>
    obtain ⟨A,hA,hDA,hA'⟩ := hp
    refine ⟨snd A,proj hA,hsnd hDA,fun e => ?_⟩
    unfold SatOn
    rw [qeval hDA e,exEv.choose_spec.2.2.2.2.2.2.2.2.2]
    exact exists_congr fun x => hA' (x :> e)
  | @all n φ hp =>
    obtain ⟨A,hA,hDA,hA'⟩ := hp
    let B := minus (domain X (n+1)) A
    have hB : B ∈ C := remove (domain_closed h h0 hX (n+1)) hA
    have hDB : Sub B (domain X (n+1)) := fun x hx => (mem_minus.mp hx).1
    refine ⟨minus (domain X _) (snd B),remove (domain_closed h h0 hX _) (proj hB),
      fun x hx => (mem_minus.mp hx).1,fun e => ?_⟩
    unfold SatOn
    rw [mem_minus,iff_true_intro (tuple_in_domain X e),true_and,qeval hDB e,exEv.choose_spec.2.2.2.2.2.2.2.2.1]
    simp only [B,mem_minus,tuple_in_domain X _,true_and,hA',not_exists,not_not]

private theorem def_in_closure {X C : M} (h : Closed C) (h0 : zero M ∈ C) (hX : X ∈ C) (hXC : Sub X C)
    {n : ℕ} (φ : SetTheorySemisentence (n+1)) (p : Fin n → Elem X) :
    ∃ Z ∈ C, ∀ u : M, u ∈ Z ↔ ∃ hu : u ∈ X, SatOn X (⟨u,hu⟩ :> p) φ := by
  obtain ⟨A,hA,hD,hA'⟩ := truth_table h h0 hX φ
  let Z := sliceRecipe.run M X A (tuple X p)
  refine ⟨Z,h sliceRecipe (by simp [recipes]) hX hA (tuple_closed h h0 hXC p),fun u => ?_⟩
  change u ∈ cut sliceCond ![X,A,tuple X p] X ↔ _
  rw [mem_cut,hSliceCond]
  exact ⟨fun ⟨hu,hh⟩ => ⟨hu,(hA' (⟨u,hu⟩ :> p)).mp hh⟩,
    fun ⟨hu,hh⟩ => ⟨hu,(hA' (⟨u,hu⟩ :> p)).mpr hh⟩⟩

private noncomputable def chainF : List Recipe → SetTheorySemisentence 2
  | [] => “x y. x = y”
  | r :: rs => “x y. ∃ z, !(stepF r) x z ∧ !(chainF rs) z y”

private theorem hChainNil (x y : M) : Holds M ![x,y] (chainF []) ↔ x = y := by
  simp only [chainF,Holds,ev_eq_op,tv_bvar]
  rfl

private theorem hChainCons (r : Recipe) (rs : List Recipe) (x y : M) :
    Holds M ![x,y] (chainF (r :: rs)) ↔ ∃ z : M, Holds M ![x,z] (stepF r) ∧ Holds M ![z,y] (chainF rs) := by
  simp only [chainF,Holds,ev_exs,ev_and,ev_app2]
  rfl

private theorem chain_func (rs : List Recipe) : Functional M (chainF rs) := by
  induction rs with
  | nil => exact fun x => ⟨x,(hChainNil _ _).mpr rfl,fun _ hy => ((hChainNil _ _).mp hy).symm⟩
  | cons r rs ih =>
    intro x
    obtain ⟨z,hz,hzu⟩ := step_func (M := M) r x
    obtain ⟨y,hy,hyu⟩ := ih z
    refine ⟨y,(hChainCons _ _ _ _).mpr ⟨z,hz,hy⟩,fun w hw => ?_⟩
    obtain ⟨v,hv,hw⟩ := (hChainCons _ _ _ _).mp hw
    exact hyu w (hzu v hv ▸ hw)

private theorem chain_map {N : Model} (e : TransEmb M N) (rs : List Recipe) {x y : M}
    (h : Holds M ![x,y] (chainF rs)) : Holds N ![e.f x,e.f y] (chainF rs) := by
  induction rs generalizing x y with
  | nil => exact (hChainNil _ _).mpr (congrArg e.f ((hChainNil _ _).mp h))
  | cons r rs ih =>
    obtain ⟨z,hz,hy⟩ := (hChainCons _ _ _ _).mp h
    exact (hChainCons _ _ _ _).mpr ⟨e.f z,step_map e r hz,ih hy⟩

private theorem chain_result (rs : List Recipe) {A R y : M} (h : Holds M ![kp A R,y] (chainF rs)) :
    ∃ B S : M, y = kp B S ∧ Sub A B ∧
      (WO A R → WO B S ∧ Ext A R B S) ∧
      ∀ r ∈ rs, ∀ {a b c : M}, a ∈ A → b ∈ A → c ∈ A → r.run M a b c ∈ B := by
  induction rs generalizing A R y with
  | nil => exact ⟨A,R,((hChainNil _ _).mp h).symm,fun _ h => h,fun h => ⟨h,ext_refl _ _⟩,by simp⟩
  | cons r rs ih =>
    obtain ⟨z,hz,hy⟩ := (hChainCons _ _ _ _).mp h
    rw [hStep_kp] at hz
    subst z
    obtain ⟨B,S,he,hsub,hgood,hnew⟩ := ih hy
    have H : Sub A (upair A (imageCarrier r A)) := fun a ha => (mem_upair _ _ _).mpr (Or.inl ha)
    refine ⟨B,S,he,fun a ha => hsub a (H a ha),fun h => ?_,fun d hd a b c ha hb hc => ?_⟩
    · have h₁ := step_good r h
      have h₂ := hgood h₁.1
      exact ⟨h₂.1,ext_trans h₁.2 h₂.2⟩
    · rcases List.mem_cons.mp hd with rfl | hd
      · exact hsub _ (step_closed _ _ _ _ ha hb hc)
      · exact hnew _ hd (H _ ha) (H _ hb) (H _ hc)

private noncomputable def stepAll := chainF recipes
private theorem stepAll_func : Functional M stepAll := chain_func recipes

private noncomputable def seedCarrier (X : M) : M := upair (upair X (pair X X)) (pair (zero M) (zero M))
private noncomputable def seedOrder (X R : M) : M :=
  extOrder (upair X (pair X X)) (extOrder X R (pair X X) (zero M)) (pair (zero M) (zero M)) (zero M)
private noncomputable def seed (X R : M) : M := kp (seedCarrier X) (seedOrder X R)

private def seedF : SetTheorySemisentence 3 :=
  “s X R. ∃ z A B C D S T, !isEmpty z ∧ !doubleton.dfn A X X ∧ !doubleton.dfn B z z ∧
    !union.dfn C X A ∧ !union.dfn D C B ∧ !extOrderF S X R A z ∧
    !extOrderF T C S B z ∧ !kpair.dfn s D T”

private theorem hSeed (s X R : M) : Holds M ![s,X,R] seedF ↔ s = seed X R := by
  simp only [seedF,Holds,ev_exs,ev_and,ev_app1,ev_app3,ev_app5 (M := M),hEmpty,hPair,hUnion,hExtOrder,holds_kpair]
  change (∃ z A B C D S T : M, z = zero M ∧ A = pair X X ∧ B = pair z z ∧
    C = upair X A ∧ D = upair C B ∧ S = extOrder X R A z ∧ T = extOrder C S B z ∧ s = kp D T) ↔ _
  simp [seed,seedCarrier,seedOrder]

private theorem singleton_wo (a : M) : WO (pair a a) (zero M) := by
  refine ⟨fun q h => (not_mem_zero q h).elim,fun x _ y _ h => not_mem_zero _ h.1,?_⟩
  intro W hW hne
  obtain ⟨x,hx⟩ := hne
  exact ⟨x,hx,fun y hy hne => (hne ((((mem_pair _ _ _).mp (hW _ hy)).elim id id).trans
    (((mem_pair _ _ _).mp (hW _ hx)).elim id id).symm)).elim⟩

private theorem seed_good {X R : M} (h : WO X R) : WO (seedCarrier X) (seedOrder X R) ∧ Ext X R (seedCarrier X) (seedOrder X R) := by
  have h₁ := extend_wo h (singleton_wo X)
  have h₂ := extend_wo h₁.1 (singleton_wo (zero M))
  exact ⟨h₂.1,ext_trans h₁.2 h₂.2⟩

private theorem seed_map {N : Model} (i : TransEmb M N) (X R : M) : i.f (seed X R) = seed (i.f X) (i.f R) := by
  simp only [seed,seedCarrier,seedOrder,i.kp_eq,extOrder_map,upair,i.join_eq,i.pair_eq,i.zero_eq]

private noncomputable def atStage (s n : M) (hn : n ∈ omega M) := stage stepAll stepAll_func s n hn

private theorem stages_exists (s : M) : ∃ U : M, ∀ x : M, x ∈ U ↔ ∃ n : M, ∃ hn : n ∈ omega M, x = atStage s n hn := by
  obtain ⟨U,hU⟩ := rep_on (valueF stepAll) ![s] (omega M) (fun n hn => value_exists _ stepAll_func s n hn)
  refine ⟨U,fun x => (hU x).trans ?_⟩
  exact exists_congr fun n => ⟨fun ⟨hn,h⟩ => ⟨hn,(stage_spec _ _ _ _ hn _).mp h⟩,
    fun ⟨hn,h⟩ => ⟨hn,(stage_spec _ _ _ _ hn _).mpr h⟩⟩

private noncomputable def stages (s : M) : M := (stages_exists s).choose

private theorem mem_stages (s x : M) : x ∈ stages s ↔ ∃ n : M, ∃ hn : n ∈ omega M, x = atStage s n hn :=
  (stages_exists s).choose_spec x

private noncomputable def stagesF : SetTheorySemisentence 3 :=
  “U w s. ∀ p, p ∈ U ↔ ∃ n ∈ w, !(valueF stepAll) n p s”

private theorem hStages (s U : M) : Holds M ![U,omega M,s] stagesF ↔ U = stages s := by
  simp only [stagesF,Holds,ev_all,ev_iff,ev_bexsMem,ev_mem_op,tv_bvar,ev_app3]
  change (∀ x : M, x ∈ U ↔ ∃ n ∈ omega M, Holds M ![n,x,s] (valueF stepAll)) ↔ _
  have H (x : M) : (∃ n ∈ omega M, Holds M ![n,x,s] (valueF stepAll)) ↔ x ∈ stages s := by
    rw [mem_stages]
    exact exists_congr fun n => ⟨fun ⟨hn,h⟩ => ⟨hn,(stage_spec _ _ _ _ hn _).mp h⟩,
      fun ⟨hn,h⟩ => ⟨hn,(stage_spec _ _ _ _ hn _).mpr h⟩⟩
  simp only [H]
  exact ⟨extensionality,fun h z => h ▸ Iff.rfl⟩

private theorem atStage_map {N : Model} (i : TransEmb M N) (s n : M) (hn : n ∈ omega M) :
    i.f (atStage s n hn) = atStage (i.f s) (i.f n) (omega_abs i ▸ i.iff_mem.mpr hn) :=
  stage_map i stepAll_func stepAll_func (fun _ _ => chain_map i recipes) s n hn

private theorem stages_map {N : Model} (i : TransEmb M N) (s : M) : i.f (stages s) = stages (i.f s) := by
  have h (x : N) (hx : x ∈ stages (i.f s)) : ∃ z ∈ stages s, i.f z = x := by
    obtain ⟨n,hn,rfl⟩ := (mem_stages _ _).mp hx
    have h' : n ∈ i.f (omega M) := (omega_abs i).symm ▸ hn
    obtain ⟨m,rfl⟩ := i.down h'
    exact ⟨atStage s m (i.iff_mem.mp h'),(mem_stages _ _).mpr ⟨m,_,rfl⟩,atStage_map _ _ _ _⟩
  refine i.by_mem (fun z => ⟨fun hz => ?_,fun hz => ?_⟩) (fun x hx => by obtain ⟨z,_,he⟩ := h x hx; exact ⟨z,he⟩)
  · obtain ⟨w,hw,he⟩ := h _ hz
    exact i.inj he ▸ hw
  · obtain ⟨n,hn,rfl⟩ := (mem_stages _ _).mp hz
    exact (mem_stages _ _).mpr ⟨i.f n,_,atStage_map _ _ _ _⟩

private noncomputable def carrier (s : M) := join (fst (stages s))
private noncomputable def ordering (s : M) := join (snd (stages s))

private theorem carrier_spec (s x : M) : x ∈ carrier s ↔ ∃ (n : M) (hn : n ∈ omega M) (A R : M),
    atStage s n hn = kp A R ∧ x ∈ A := by
  simp only [carrier,mem_join,mem_fst,En,mem_stages]
  exact ⟨fun ⟨a,⟨b,n,hn,h⟩,hx⟩ => ⟨n,hn,a,b,h.symm,hx⟩,
    fun ⟨n,hn,a,b,h,hx⟩ => ⟨a,⟨b,n,hn,h.symm⟩,hx⟩⟩

private theorem ordering_spec (s q : M) : q ∈ ordering s ↔ ∃ (n : M) (hn : n ∈ omega M) (A R : M),
    atStage s n hn = kp A R ∧ q ∈ R := by
  simp only [ordering,mem_join,mem_snd,En,mem_stages]
  exact ⟨fun ⟨b,⟨a,n,hn,h⟩,hx⟩ => ⟨n,hn,a,b,h.symm,hx⟩,
    fun ⟨n,hn,a,b,h,hx⟩ => ⟨b,⟨a,n,hn,h.symm⟩,hx⟩⟩

private def subsetCond : SetTheorySemisentence 2 := isSubsetOf
private def restrictCond : SetTheorySemisentence 3 := “a b T. !enF T a b”
private theorem hRestrict (a b T : M) : Holds M ![a,b,T] restrictCond ↔ En T a b := by
  simp only [restrictCond,ev_app3,holds_en]
  rfl

private noncomputable def outSet (X R : M) : M := cut subsetCond ![X] (carrier (seed X R))
private noncomputable def outOrder (X R : M) : M := rel restrictCond ![ordering (seed X R)] (outSet X R)

private noncomputable def operatorF : SetTheorySemisentence 4 :=
  “X R Y S. ∃ s w U A B C T, !seedF s X R ∧ !isω w ∧ !stagesF U w s ∧
    !fstF A U ∧ !sndF B U ∧ !sUnion.dfn C A ∧ !sUnion.dfn T B ∧
    (∀ x, x ∈ Y ↔ x ∈ C ∧ !isSubsetOf x X) ∧ !(relF restrictCond) S Y T”

private theorem hOperator (X R Y S : M) : Holds M ![X,R,Y,S] operatorF ↔ Y = outSet X R ∧ S = outOrder X R := by
  simp only [operatorF,Holds,ev_exs,ev_and,ev_all,ev_iff,ev_mem_op,tv_bvar,ev_app2,ev_app1,hSeed,
    holds_omega,hFst,hSnd,hJoin,hSub,ev_app3 (M := M),hRelF restrictCond]
  change (∃ s w U A B C T : M, s = seed X R ∧ w = omega M ∧ Holds M ![U,w,s] stagesF ∧
    A = fst U ∧ B = snd U ∧ C = join A ∧ T = join B ∧ (∀ x : M, x ∈ Y ↔ x ∈ C ∧ Sub x X) ∧ S = rel restrictCond ![T] Y) ↔ _
  have h : (∀ x : M, x ∈ Y ↔ x ∈ carrier (seed X R) ∧ Sub x X) ↔ Y = outSet X R := by
    have hs (x : M) : x ∈ outSet X R ↔ x ∈ carrier (seed X R) ∧ Sub x X := by
      rw [outSet,mem_cut,subsetCond,hSub]
    simp only [← hs]
    exact ⟨extensionality,fun e x => e ▸ Iff.rfl⟩
  constructor
  · rintro ⟨s,w,U,A,B,C,T,rfl,rfl,hU,rfl,rfl,rfl,rfl,hY,hS⟩
    rw [hStages] at hU
    subst U
    have he := h.mp hY
    refine ⟨he,?_⟩
    change S = rel restrictCond ![ordering (seed X R)] (outSet X R)
    rw [← he]
    exact hS
  · rintro ⟨rfl,rfl⟩
    exact ⟨_,_,_,_,_,_,_,rfl,rfl,(hStages _ _).mpr rfl,rfl,rfl,rfl,rfl,h.mpr rfl,rfl⟩

private theorem outSet_map {N : Model} (i : TransEmb M N) (X R : M) :
    i.f (outSet X R) = outSet (i.f X) (i.f R) := by
  unfold outSet
  rw [cut_map i]
  · unfold carrier
    simp only [i.join_eq,i.fst_eq,stages_map,seed_map]
    congr 1
    funext j
    fin_cases j; rfl
  · intro x hx
    change Holds M ![x,X] isSubsetOf ↔ Holds N (i.f x :> i.f ∘ ![X]) isSubsetOf
    rw [show i.f ∘ ![X] = ![i.f X] from funext (fun j => by fin_cases j; rfl)]
    simp only [hSub,i.subset_iff]

private theorem outOrder_map {N : Model} (i : TransEmb M N) (X R : M) :
    i.f (outOrder X R) = outOrder (i.f X) (i.f R) := by
  unfold outOrder
  rw [rel_map i, outSet_map i]
  · have H : i.f (ordering (seed X R)) = ordering (seed (i.f X) (i.f R)) := by
      simp only [ordering,i.join_eq,i.snd_eq,stages_map,seed_map]
    rw [show i.f ∘ ![ordering (seed X R)] = ![i.f (ordering (seed X R))] from funext (fun j => by fin_cases j; rfl),H]
  · intro a ha b hb
    rw [show i.f ∘ ![ordering (seed X R)] = ![i.f (ordering (seed X R))] from funext (fun j => by fin_cases j; rfl)]
    simp only [hRestrict,i.en_iff]

private def extF : SetTheorySemisentence 4 :=
  “A R B S. !isSubsetOf A B ∧ !isSubsetOf R S ∧ ∀ a ∈ A, ∀ b ∈ B, b ∉ A → !enF S a b”

private theorem hExt (A R B S : M) : Holds M ![A,R,B,S] extF ↔ Ext A R B S := by
  simp only [extF,Holds,ev_and,ev_ballMem,tv_bvar,ev_app2,hSub,ev_imp,ev_neg,ev_mem_op,ev_app3,holds_en]
  rfl

private noncomputable def pairValF : SetTheorySemisentence 4 :=
  “n A R s. ∃ v, !kpair.dfn v A R ∧ !(valueF stepAll) n v s”

private theorem hPairVal (n A R s : M) : Holds M ![n,A,R,s] pairValF ↔ Holds M ![n,kp A R,s] (valueF stepAll) := by
  simp only [pairValF,Holds,ev_exs,ev_and,ev_app3,holds_kpair]
  change (∃ v : M, v = kp A R ∧ Holds M ![n,v,s] (valueF stepAll)) ↔ _
  simp

private noncomputable def invF : SetTheorySemisentence 2 :=
  “n s. ∃ A R, !pairValF n A R s ∧ !(exIsWO.choose) A R ∧
    ∀ j ∈ n, ∀ B T, !pairValF j B T s → !extF B T A R”

private theorem hInv (n s : M) : Holds M ![n,s] invF ↔
    ∃ A R : M, Holds M ![n,A,R,s] pairValF ∧ WO A R ∧
      ∀ j ∈ n, ∀ B T : M, Holds M ![j,B,T,s] pairValF → Ext B T A R := by
  simp only [invF,Holds,ev_exs,ev_and,ev_app2,wo_iff,ev_ballMem,tv_bvar,ev_all,ev_imp,
    ev_app4 (M := M),hExt]
  rfl

private theorem stage_inv {A R : M} (h : WO A R) {n : M} (hn : n ∈ omega M) :
    ∃ B T : M, atStage (kp A R) n hn = kp B T ∧ WO B T ∧
      ∀ j ∈ n, ∀ C S : M, Holds M ![j,C,S,kp A R] pairValF → Ext C S B T := by
  let s := kp A R
  have stage_eq (i : M) (hi : i ∈ omega M) (B T : M) :
      Holds M ![i,B,T,s] pairValF ↔ atStage s i hi = kp B T :=
    (hPairVal _ _ _ _).trans ((stage_spec _ _ _ _ hi _).trans eq_comm)
  have P := nat_ind (M := M) invF ![s] ?_ ?_ n hn
  · obtain ⟨B,T,he,hwo,hext⟩ := (hInv n s).mp P
    exact ⟨B,T,(stage_eq _ hn _ _).mp he,hwo,hext⟩
  · apply (hInv _ _).mpr
    exact ⟨A,R,(stage_eq _ (zero_omega M) _ _).mpr (stage_zero _ _),h,fun j hj => (not_mem_zero j hj).elim⟩
  · intro j hj ih
    obtain ⟨B,T,he,hwo,hm⟩ := (hInv _ _).mp ih
    have H := stage_succ stepAll_func s j hj
    change Holds M ![atStage s j hj,atStage s (succ j) (succ_omega hj)] stepAll at H
    rw [(stage_eq _ hj _ _).mp he] at H
    obtain ⟨C,S,hC,_,hwo',_⟩ := chain_result recipes H
    obtain ⟨hwo',hExt'⟩ := hwo' hwo
    refine (hInv _ _).mpr ⟨C,S,(stage_eq _ (succ_omega hj) _ _).mpr hC,hwo',fun i hi D U hD => ?_⟩
    rcases (mem_add _ _ _).mp hi with rfl | hi
    · have hEq := kp_inj (((stage_eq _ hj _ _).mp hD).symm.trans ((stage_eq _ hj _ _).mp he))
      exact hEq.1.symm ▸ hEq.2.symm ▸ hExt'
    · exact ext_trans (hm i hi _ _ hD) hExt'

private theorem mem_outSet (X R z : M) : z ∈ outSet X R ↔ z ∈ carrier (seed X R) ∧ Sub z X := by
  rw [outSet,mem_cut,subsetCond,hSub]

private theorem en_outOrder (X R a b : M) : En (outOrder X R) a b ↔
    a ∈ outSet X R ∧ b ∈ outSet X R ∧ En (ordering (seed X R)) a b := by
  rw [outOrder,en_rel,hRestrict]

private theorem union_stage_results {A R : M} (h : WO A R) :
    WO (carrier (kp A R)) (ordering (kp A R)) ∧ Ext A R (carrier (kp A R)) (ordering (kp A R)) ∧
      Closed (carrier (kp A R)) := by
  let s := kp A R
  have liftC {n U T a : M} (hn : n ∈ omega M) (he : atStage s n hn = kp U T) (ha : a ∈ U) : a ∈ carrier s :=
    (carrier_spec _ _).mpr ⟨n,hn,U,T,he,ha⟩
  have liftR {n U T q : M} (hn : n ∈ omega M) (he : atStage s n hn = kp U T) (hq : q ∈ T) : q ∈ ordering s :=
    (ordering_spec _ _).mpr ⟨n,hn,U,T,he,hq⟩
  have good {n U T : M} (hn : n ∈ omega M) (he : atStage s n hn = kp U T) : WO U T := by
    obtain ⟨B,S,hB,hW,_⟩ := stage_inv h hn
    obtain ⟨rfl,rfl⟩ := kp_inj (he.symm.trans hB)
    exact hW
  have mono {n m U T B S : M} (hn : n ∈ omega M) (hm : m ∈ omega M)
      (he : atStage s n hn = kp U T) (hf : atStage s m hm = kp B S) (hle : n = m ∨ n ∈ m) : Ext U T B S := by
    rcases hle with rfl | hnm
    · obtain ⟨rfl,rfl⟩ := kp_inj (he.symm.trans hf)
      exact ext_refl _ _
    · obtain ⟨C,V,hC,_,hmon⟩ := stage_inv h hm
      obtain ⟨rfl,rfl⟩ := kp_inj (hf.symm.trans hC)
      exact hmon n hnm U T ((hPairVal _ _ _ _).mpr ((stage_spec _ _ _ _ hn _).mpr he.symm))
  have hWO : WO (carrier s) (ordering s) := by
    refine ⟨?_,?_,?_⟩
    · intro q hq
      obtain ⟨n,hn,U,T,he,hq⟩ := (ordering_spec _ _).mp hq
      obtain ⟨a,ha,b,hb,e⟩ := (good hn he).1 q hq
      exact ⟨a,liftC hn he ha,b,liftC hn he hb,e⟩
    · intro a ha b hb ⟨hab,hba⟩
      obtain ⟨n,hn,U,T,he,h₁⟩ := (ordering_spec _ _).mp hab
      obtain ⟨m,hm,B,S,hf,h₂⟩ := (ordering_spec _ _).mp hba
      have asym {V W : M} (hwo : WO V W) (h1 : En W a b) (h2 : En W b a) : False := by
        obtain ⟨x,hx,y,hy,he⟩ := hwo.1 _ h1
        obtain ⟨rfl,rfl⟩ := kp_inj he
        exact hwo.2.1 _ hx _ hy ⟨h1,h2⟩
      rcases ord_trichotomy M.sat n m (nat_ord hn) (nat_ord hm) with hnm | hnm | hmn
      · exact asym (good hm hf) ((mono hn hm he hf (Or.inl hnm)).2.1 _ h₁) h₂
      · exact asym (good hm hf) ((mono hn hm he hf (Or.inr hnm)).2.1 _ h₁) h₂
      · exact asym (good hn he) h₁ ((mono hm hn hf he (Or.inr hmn)).2.1 _ h₂)
    · intro W hW hw
      let φ : SetTheorySemisentence 3 := “n s W. ∃ U T, !pairValF n U T s ∧ ∃ x ∈ W, x ∈ U”
      have H (n : M) : Holds M ![n,s,W] φ ↔ ∃ U T : M, Holds M ![n,U,T,s] pairValF ∧ ∃ x ∈ W, x ∈ U := by
        simp only [φ,Holds,ev_exs,ev_and,ev_app4 (M := M),ev_bexsMem,tv_bvar,ev_mem_op]
        rfl
      obtain ⟨I,hI⟩ := sep φ ![s,W] (omega M)
      have IH {n : M} : n ∈ I ↔ ∃ (hn : n ∈ omega M) (U T : M), atStage s n hn = kp U T ∧ ∃ x ∈ W, x ∈ U := by
        rw [hI,H]
        exact ⟨fun ⟨hn,U,T,he,hW⟩ => ⟨hn,U,T,((stage_spec _ _ _ _ hn _).mp ((hPairVal _ _ _ _).mp he)).symm,hW⟩,
          fun ⟨hn,U,T,he,hW⟩ => ⟨hn,U,T,(hPairVal _ _ _ _).mpr ((stage_spec _ _ _ _ hn _).mpr he.symm),hW⟩⟩
      obtain ⟨z,hz⟩ := hw
      obtain ⟨j,hj,B,S,hj',hz'⟩ := (carrier_spec _ _).mp (hW z hz)
      obtain ⟨n,hnI,hmin⟩ := zf_found M.sat I ⟨j,IH.mpr ⟨hj,B,S,hj',z,hz,hz'⟩⟩
      obtain ⟨hn,U,T,he,x,hx,hx'⟩ := IH.mp hnI
      let χ : SetTheorySemisentence 2 := “x W. x ∈ W”
      have Hχ (x : M) : Holds M ![x,W] χ ↔ x ∈ W := by
        simp only [χ,Holds,ev_mem_op,tv_bvar]
        rfl
      obtain ⟨a,ha,ha',hleast⟩ := (good hn he).least χ ![W] ⟨x,hx',(Hχ x).mpr hx⟩
      refine ⟨a,(Hχ a).mp ha',fun b hb hne => ?_⟩
      by_cases hbu : b ∈ U
      · exact liftR hn he (hleast b hbu ((Hχ b).mpr hb) hne)
      · obtain ⟨m,hm,B,S,hf,hb'⟩ := (carrier_spec _ _).mp (hW b hb)
        have hle : n = m ∨ n ∈ m := by
          rcases ord_trichotomy M.sat n m (nat_ord hn) (nat_ord hm) with h | h | h
          · exact Or.inl h
          · exact Or.inr h
          · exact (hmin m (IH.mpr ⟨hm,B,S,hf,b,hb,hb'⟩) h).elim
        exact liftR hm hf ((mono hn hm he hf hle).2.2 a ha b hb' hbu)
  refine ⟨hWO,?_,?_⟩
  · have e0 : atStage s (zero M) (zero_omega M) = kp A R := stage_zero _ _
    refine ⟨fun a ha => liftC (zero_omega M) e0 ha,fun q hq => liftR (zero_omega M) e0 hq,fun a ha b hb hn => ?_⟩
    obtain ⟨n,hn',U,T,he,hb⟩ := (carrier_spec _ _).mp hb
    have hz : zero M = n ∨ zero M ∈ n := by
      rcases ord_trichotomy M.sat (zero M) n (nat_ord (zero_omega M)) (nat_ord hn') with h | h | h
      · exact Or.inl h
      · exact Or.inr h
      · exact (not_mem_zero n h).elim
    exact liftR hn' he ((mono (zero_omega M) hn' e0 he hz).2.2 a ha b hb hn)
  · intro r hr a b c ha hb hc
    have together {a b : M} (ha : a ∈ carrier s) (hb : b ∈ carrier s) :
        ∃ (n : M) (hn : n ∈ omega M) (U T : M), atStage s n hn = kp U T ∧ a ∈ U ∧ b ∈ U := by
      obtain ⟨n,hn,U,T,he,ha⟩ := (carrier_spec _ _).mp ha
      obtain ⟨m,hm,B,S,hf,hb⟩ := (carrier_spec _ _).mp hb
      rcases ord_trichotomy M.sat n m (nat_ord hn) (nat_ord hm) with h | h | h
      · exact ⟨m,hm,B,S,hf,(mono hn hm he hf (Or.inl h)).1 _ ha,hb⟩
      · exact ⟨m,hm,B,S,hf,(mono hn hm he hf (Or.inr h)).1 _ ha,hb⟩
      · exact ⟨n,hn,U,T,he,ha,(mono hm hn hf he (Or.inr h)).1 _ hb⟩
    obtain ⟨n,hn,U,T,he,ha,hb⟩ := together ha hb
    obtain ⟨m,hm,B,S,hf,hc⟩ := (carrier_spec _ _).mp hc
    have finish {j U T : M} (hj : j ∈ omega M) (he : atStage s j hj = kp U T)
        (ha : a ∈ U) (hb : b ∈ U) (hc : c ∈ U) : r.run M a b c ∈ carrier s := by
      have hh := stage_succ stepAll_func s j hj
      change Holds M ![atStage s j hj,atStage s (succ j) (succ_omega hj)] stepAll at hh
      rw [he] at hh
      obtain ⟨V,Z,hV,_,_,hp⟩ := chain_result recipes hh
      exact liftC (succ_omega hj) hV (hp r hr ha hb hc)
    rcases ord_trichotomy M.sat n m (nat_ord hn) (nat_ord hm) with h | h | h
    · have k := (mono hn hm he hf (Or.inl h)).1
      exact finish hm hf (k _ ha) (k _ hb) hc
    · have k := (mono hn hm he hf (Or.inr h)).1
      exact finish hm hf (k _ ha) (k _ hb) hc
    · exact finish hn he ha hb ((mono hm hn hf he (Or.inr h)).1 _ hc)

private theorem out_good {X R : M} (htr : ∀ a ∈ X, Sub a X) (hR : WO X R) :
    (∀ a ∈ outSet X R, Sub a X) ∧ WO (outSet X R) (outOrder X R) ∧
      Ext X R (outSet X R) (outOrder X R) ∧
      ∀ (k : ℕ) (φ : SetTheorySemisentence (k+1)) (p : Fin k → Elem X),
        ∃ Z ∈ outSet X R, ∀ u : M, u ∈ Z ↔ ∃ hu : u ∈ X, SatOn X (⟨u,hu⟩ :> p) φ := by
  obtain ⟨hSeed,hSeedExt⟩ := seed_good hR
  obtain ⟨hWO,hExt,hClosed⟩ := union_stage_results hSeed
  have hExtAll := ext_trans hSeedExt hExt
  have hXY : Sub X (outSet X R) := fun x hx => (mem_outSet _ _ _).mpr ⟨hExtAll.1 _ hx,htr _ hx⟩
  have hYC : Sub (outSet X R) (carrier (seed X R)) := fun x hx => ((mem_outSet _ _ _).mp hx).1
  refine ⟨fun a ha => ((mem_outSet _ _ _).mp ha).2,⟨?_,?_,?_⟩,⟨hXY,?_,?_⟩,?_⟩
  · intro q hq
    obtain ⟨a,ha,b,hb,e,_⟩ := (mem_rel _ _ _ _).mp hq
    exact ⟨a,ha,b,hb,e⟩
  · intro a ha b hb ⟨h1,h2⟩
    exact hWO.2.1 a (hYC _ ha) b (hYC _ hb) ⟨((en_outOrder _ _ _ _).mp h1).2.2,((en_outOrder _ _ _ _).mp h2).2.2⟩
  · intro W hW hw
    obtain ⟨a,ha,hmin⟩ := hWO.2.2 W (fun b hb => hYC _ (hW _ hb)) hw
    exact ⟨a,ha,fun b hb hne => (en_outOrder _ _ _ _).mpr ⟨hW _ ha,hW _ hb,hmin b hb hne⟩⟩
  · intro q hq
    obtain ⟨a,ha,b,hb,rfl⟩ := hR.1 q hq
    exact (en_outOrder _ _ _ _).mpr ⟨hXY _ ha,hXY _ hb,hExtAll.2.1 _ hq⟩
  · intro a ha b hb hba
    exact (en_outOrder _ _ _ _).mpr ⟨hXY _ ha,hb,hExtAll.2.2 a ha b (hYC _ hb) hba⟩
  · intro k φ p
    have hz : zero M ∈ seedCarrier X := (mem_upair _ _ _).mpr (Or.inr ((mem_pair _ _ _).mpr (Or.inl rfl)))
    have hx : X ∈ seedCarrier X := (mem_upair _ _ _).mpr (Or.inl ((mem_upair _ _ _).mpr (Or.inr ((mem_pair _ _ _).mpr (Or.inl rfl)))))
    obtain ⟨Z,hZ,hφ⟩ := def_in_closure hClosed (hExt.1 _ hz) (hExt.1 _ hx) hExtAll.1 φ p
    exact ⟨Z,(mem_outSet _ _ _).mpr ⟨hZ,fun u hu => ((hφ u).mp hu).choose⟩,hφ⟩

private abbrev rawEv {V : Type} (m : V → V → Prop) {n : ℕ} (e : Fin n → V)
    (φ : SetTheorySemisentence n) : Prop :=
  let tv {k} (e : Fin k → V) : Semiterm ℒₛₑₜ Empty k → V :=
    @Semiterm.rec ℒₛₑₜ Empty k (fun _ => V) e Empty.elim (fun {_} f _ _ => f.elim)
  let rl {k j} (r : Language.Set.Rel j) (v : Fin j → Semiterm ℒₛₑₜ Empty k) (e : Fin k → V) : Prop :=
    @Language.Set.Rel.rec (fun j _ => (Fin j → Semiterm ℒₛₑₜ Empty k) → Prop)
      (fun w => tv e (w 0) = tv e (w 1)) (fun w => m (tv e (w 0)) (tv e (w 1))) j r v
  @Semiformula.rec ℒₛₑₜ Empty (fun k _ => (Fin k → V) → Prop)
    (fun _ => True) (fun _ => False) (fun r v e => rl r v e) (fun r v e => ¬ rl r v e)
    (fun _ _ a b e => a e ∧ b e) (fun _ _ a b e => a e ∨ b e)
    (fun _ a e => ∀ d, a (d :> e)) (fun _ a e => ∃ d, a (d :> e)) n φ e

private theorem raw_holds {n : ℕ} (e : Fin n → M) (φ : SetTheorySemisentence n) : rawEv M.mem e φ ↔ Holds M e φ :=
  (ev_eq_raw M.mem φ e).symm

private abbrev rawLT {V : Type} (m : V → V → Prop) (R a b : V) :=
  ∃ q, m q R ∧ rawEv m ![q,a,b] kpair.dfn

private abbrev rawWO {V : Type} (m : V → V → Prop) (X R : V) :=
  (∀ q, m q R → ∃ a b, m a X ∧ m b X ∧ rawEv m ![q,a,b] kpair.dfn) ∧
  (∀ a b, m a X → m b X → ¬ (rawLT m R a b ∧ rawLT m R b a)) ∧
  ∀ W, (∀ w, m w W → m w X) → (∃ w, m w W) → ∃ x, m x W ∧ ∀ y, m y W → y ≠ x → rawLT m R x y

private theorem raw_kp (q a b : M) : rawEv M.mem ![q,a,b] kpair.dfn ↔ q = kp a b :=
  (raw_holds _ _).trans (holds_kpair _ _ _)

private theorem raw_lt (R a b : M) : rawLT M.mem R a b ↔ En R a b := by
  unfold rawLT En
  simp only [raw_kp (M := M),exists_eq_right]
  rfl

private theorem raw_wo (X R : M) : rawWO M.mem X R ↔ WO X R := by
  unfold rawWO WO
  simp only [raw_kp (M := M), raw_lt (M := M)]
  refine and_congr ?_ (and_congr ?_ Iff.rfl)
  · exact ⟨fun h q hq => by obtain ⟨a,b,ha,hb,he⟩ := h q hq; exact ⟨a,ha,b,hb,he⟩,
      fun h q hq => by obtain ⟨a,ha,b,hb,he⟩ := h q hq; exact ⟨a,b,ha,hb,he⟩⟩
  · exact ⟨fun h a ha b hb => h a b ha hb,fun h a b ha hb => h a ha b hb⟩

private theorem assemble (φOp : SetTheorySemisentence 4)
    (hφ : ∀ (M : Model) (X R Y S : M), Holds M ![X,R,Y,S] φOp ↔ Y = outSet X R ∧ S = outOrder X R) :
    OMA.R_Constant14_c14_upper_bound_R1_H2_R1_H1_R1_H1_R1_H1_R1.H1 := by
  unfold OMA.R_Constant14_c14_upper_bound_R1_H2_R1_H1_R1_H1_R1_H1_R1.H1
  refine ⟨φOp,?_⟩
  intro V m hz
  let M : Model := ⟨V,m,fun ψ hp => (ev_eq_raw m ψ Fin.elim0).mpr (hz ψ hp)⟩
  have hOp (X R Y S : M) : rawEv M.mem ![X,R,Y,S] φOp ↔ Y = outSet X R ∧ S = outOrder X R :=
    (raw_holds _ _).trans (hφ M X R Y S)
  refine ⟨?_,?_,?_⟩
  · intro X R
    change ∃! p : M × M, rawEv M.mem ![X,R,p.1,p.2] φOp
    refine ⟨(outSet (M := M) X R,outOrder (M := M) X R),(hOp X R _ _).mpr ⟨rfl,rfl⟩,fun p hp => ?_⟩
    exact Prod.ext ((hOp X R p.1 p.2).mp hp).1 ((hOp X R p.1 p.2).mp hp).2
  · intro X R Y S htr hwo hop
    change rawWO M.mem X R at hwo
    change rawEv M.mem ![X,R,Y,S] φOp at hop
    have h := (hOp X R Y S).mp hop
    rcases h with ⟨rfl,rfl⟩
    obtain ⟨hsub,hwo',hext,hdef⟩ := out_good (M := M) (X := X) (R := R) (fun a ha b hb => htr b a ha hb)
      ((raw_wo (M := M) X R).mp hwo)
    refine ⟨(fun u v hu hv => hsub u hu v hv),(raw_wo (M := M) _ _).mpr hwo',hext.2.1,fun a b ha hb hba => (raw_lt (M := M) _ _ _).mpr (hext.2.2 a ha b hb hba),?_⟩
    intro k φ p
    obtain ⟨Z,hZ,h⟩ := hdef k φ p
    refine ⟨Z,hZ,fun u => (h u).trans (exists_congr fun hu => ?_)⟩
    exact ev_eq_raw (fun a b : Elem (M := M) X => M.mem a.1 b.1) φ (⟨u,hu⟩ :> p)
  · intro P hP mP hZFI X R Y S
    let N : Model := ⟨{x : V // P x},fun a b => m a.1 b.1,fun ψ hp => (ev_eq_raw _ ψ Fin.elim0).mpr (hZFI ψ hp)⟩
    let i : TransEmb N M := ⟨Subtype.val,Subtype.val_injective,Iff.rfl,fun {a b} h => ⟨⟨b,hP b a.1 a.2 h⟩,rfl⟩⟩
    change rawEv N.mem ![X,R,Y,S] φOp ↔ rawEv M.mem ![i.f X,i.f R,i.f Y,i.f S] φOp
    have hn : rawEv N.mem ![X,R,Y,S] φOp ↔ Y = outSet (M := N) X R ∧ S = outOrder (M := N) X R :=
      (raw_holds (M := N) _ _).trans (hφ N X R Y S)
    rw [hn, hOp (i.f X) (i.f R) (i.f Y) (i.f S), ← outSet_map i X R, ← outOrder_map i X R, i.inj.eq_iff, i.inj.eq_iff]

end OMA.Constant14Step

open OMA.Constant14Step

theorem OMA.solution : OMA.R_Constant14_c14_upper_bound_R1_H2_R1_H1_R1_H1_R1_H1_R1.H1 := by
  exact assemble operatorF (fun M => @hOperator M)
