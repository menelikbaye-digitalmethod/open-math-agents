-- Adapted from lefttosolve2/open-math-agents#120238 (Apache-2.0); modified.
import OMAStatements.S_mo_464037
import Mathlib

open OMA.S_mo_464037

universe u

def lgV : Vocab where
  Func := fun n => match n with
    | 0 => ℕ
    | _ + 1 => PEmpty
  Rel := fun _ => PEmpty

def lgC {Γ : List Kind} (i : ℕ) : Term lgV Γ :=
  Term.sym (n := 0) (show lgV.Func 0 from i) (fun k => Fin.elim0 k)

def lgK {D : Type u} (M : Interp lgV D) (i : ℕ) : D :=
  M.func (n := 0) (show lgV.Func 0 from i) (fun k => Fin.elim0 k)

def lgI {D : Type u} (c : ℕ → D) : Interp lgV D where
  func := fun {n} s _ => match n, s with
    | 0, s => c s
    | _ + 1, s => (show PEmpty from s).elim
  rel := fun {n} r _ => (show PEmpty from r).elim

def lgPrem (i j : ℕ) : Formula lgV [] :=
  Formula.ex (Kind.fn 1)
    (Formula.conj
      (Formula.eqv (Term.app (n := 1) Var.here (fun _ => lgC i)) (lgC 0))
      (Formula.eqv (Term.app (n := 1) Var.here (fun _ => lgC j)) (lgC 1)))

def lgP : Formula lgV [] :=
  Formula.disj (Formula.eqv (lgC 0) (lgC 1))
    (Formula.ex (Kind.fn 1) (Formula.ex (Kind.fn 1)
      (Formula.conj
        (Formula.all Kind.obj
          (Formula.eqv
            (Term.app (n := 1) (Var.there Var.here)
              (fun _ => Term.app (n := 1) (Var.there (Var.there Var.here))
                (fun _ => Term.var Var.here)))
            (Term.var Var.here)))
        (Formula.ex Kind.obj (Formula.ex (Kind.fn 1)
          (Formula.conj
            (Formula.eqv
              (Term.app (n := 1) Var.here (fun _ => Term.var (Var.there Var.here)))
              (lgC 1))
            (Formula.all Kind.obj
              (Formula.eqv
                (Term.app (n := 1) (Var.there Var.here)
                  (fun _ => Term.app (n := 1)
                    (Var.there (Var.there (Var.there (Var.there Var.here))))
                    (fun _ => Term.var Var.here)))
                (lgC 0)))))))))

def lgT : Set (Formula lgV []) := {q | ∃ i j, i < j ∧ q = lgPrem i j}

theorem lg_evc {D : Type u} (M : Interp lgV D) {Γ : List Kind} (e : Env D Γ) (i : ℕ) :
    (lgC i : Term lgV Γ).eval M e = lgK M i := by
  show M.func (n := 0) (show lgV.Func 0 from i)
      (fun k => (Fin.elim0 k : Term lgV Γ).eval M e)
    = M.func (n := 0) (show lgV.Func 0 from i) (fun k => Fin.elim0 k)
  exact congrArg (M.func _) (Subsingleton.elim _ _)

theorem lg_prem_iff {D : Type u} (M : Interp lgV D) (i j : ℕ) :
    TrueIn M (lgPrem i j) ↔ ∃ f : (Fin 1 → D) → D,
      f (fun _ => lgK M i) = lgK M 0 ∧ f (fun _ => lgK M j) = lgK M 1 := by
  simp only [lgPrem, TrueIn, Formula.holds, Term.eval, lg_evc] <;> exact Iff.rfl

theorem lg_p_iff {D : Type u} (M : Interp lgV D) :
    TrueIn M lgP ↔ lgK M 0 = lgK M 1 ∨
      ∃ F G : (Fin 1 → D) → D,
        (∀ x : D, G (fun _ => F (fun _ => x)) = x) ∧
        ∃ y : D, ∃ H : (Fin 1 → D) → D,
          H (fun _ => y) = lgK M 1 ∧ ∀ x : D, H (fun _ => F (fun _ => x)) = lgK M 0 := by
  simp only [lgP, TrueIn, Formula.holds, Term.eval, lg_evc] <;> exact Iff.rfl

theorem lg_bound (S : Finset (Formula lgV []))
    (hS : (↑S : Set (Formula lgV [])) ⊆ lgT) :
    ∃ N0 : ℕ, ∀ q ∈ S, ∃ i j, i < j ∧ j < N0 ∧ q = lgPrem i j := by
  classical
  revert hS
  refine Finset.induction_on S ?_ ?_
  · intro _
    exact ⟨0, by simp⟩
  · intro a s ha ih hsub
    have ha' : a ∈ lgT := hsub (by simp only [Finset.coe_insert]; exact Set.mem_insert _ _)
    have hs' : (↑s : Set (Formula lgV [])) ⊆ lgT := fun q hq =>
      hsub (by simp only [Finset.coe_insert]; exact Set.mem_insert_of_mem _ hq)
    obtain ⟨i, j, hij, rfl⟩ := ha'
    obtain ⟨N, hN⟩ := ih hs'
    refine ⟨max N (j + 1), ?_⟩
    intro q hq
    rcases Finset.mem_insert.mp hq with rfl | hq'
    · exact ⟨i, j, hij, lt_of_lt_of_le (Nat.lt_succ_self j) (le_max_right _ _), rfl⟩
    · obtain ⟨i', j', h1, h2, h3⟩ := hN q hq'
      exact ⟨i', j', h1, lt_of_lt_of_le h2 (le_max_left _ _), h3⟩

theorem lg_partA : Entails.{u} lgT lgP := by
  classical
  intro D hD M hT
  have hpr : ∀ i j, i < j → lgK M i ≠ lgK M j ∨ lgK M 0 = lgK M 1 := by
    intro i j hij
    obtain ⟨f, h1, h2⟩ := (lg_prem_iff M i j).mp (hT _ ⟨i, j, hij, rfl⟩)
    by_cases e : lgK M i = lgK M j
    · right
      rw [← h1, ← h2, e]
    · left
      exact e
  by_cases h01 : lgK M 0 = lgK M 1
  · exact (lg_p_iff M).mpr (Or.inl h01)
  have hinj : Function.Injective (lgK M) := by
    intro i j hij
    rcases lt_trichotomy i j with hlt | he | hgt
    · exact False.elim (((hpr i j hlt).resolve_right h01) hij)
    · exact he
    · exact False.elim (((hpr j i hgt).resolve_right h01) hij.symm)
  haveI : Infinite D := Infinite.of_injective _ hinj
  haveI := hD
  let f := Infinite.natEmbedding D
  let shift : D → D := fun x => if hx : x ∈ Set.range f then f (Classical.choose hx + 1) else x
  have hs1 : ∀ x (hx : x ∈ Set.range f), shift x = f (Classical.choose hx + 1) :=
    fun x hx => dif_pos hx
  have hs2 : ∀ x, x ∉ Set.range f → shift x = x := fun x hx => dif_neg hx
  have hshift (n : ℕ) : shift (f n) = f (n + 1) := by
    have hn : f n ∈ Set.range f := ⟨n, rfl⟩
    have he := f.injective (Classical.choose_spec hn)
    rw [hs1 _ hn, he]
  have hi : Function.Injective shift := by
    intro x y hxy
    by_cases hx : x ∈ Set.range f <;> by_cases hy : y ∈ Set.range f
    · obtain ⟨m, rfl⟩ := hx
      obtain ⟨n, rfl⟩ := hy
      rw [hshift, hshift] at hxy
      exact congrArg f (by have := f.injective hxy; omega)
    · exfalso
      rw [hs1 x hx, hs2 y hy] at hxy
      exact hy ⟨_, hxy⟩
    · exfalso
      rw [hs2 x hx, hs1 y hy] at hxy
      exact hx ⟨_, hxy.symm⟩
    · rw [hs2 x hx, hs2 y hy] at hxy
      exact hxy
  have hy : ∀ x, shift x ≠ f 0 := by
    intro x hx
    by_cases hm : x ∈ Set.range f
    · obtain ⟨n, rfl⟩ := hm
      rw [hshift] at hx
      have := f.injective hx
      omega
    · rw [hs2 x hm] at hx
      exact hm ⟨0, hx.symm⟩
  refine (lg_p_iff M).mpr (Or.inr ⟨fun a => shift (a 0),
    fun a => Function.invFun shift (a 0),
    fun x => Function.leftInverse_invFun hi x, f 0,
    fun a => if a 0 = f 0 then lgK M 1 else lgK M 0, ?_, ?_⟩)
  · show (if f 0 = f 0 then lgK M 1 else lgK M 0) = lgK M 1
    exact if_pos rfl
  · intro x
    show (if shift x = f 0 then lgK M 1 else lgK M 0) = lgK M 0
    exact if_neg (hy x)

theorem lg_partB (S : Finset (Formula lgV [])) (N0 : ℕ)
    (hN0 : ∀ q ∈ S, ∃ i j, i < j ∧ j < N0 ∧ q = lgPrem i j)
    (hE : Entails.{u} (↑S : Set (Formula lgV [])) lgP) : False := by
  classical
  obtain ⟨N, hN⟩ : ∃ N, N = N0 + 2 := ⟨_, rfl⟩
  have hNpos : 0 < N := by omega
  let c : ℕ → ULift.{u} (Fin N) := fun i => ULift.up ⟨i % N, Nat.mod_lt _ hNpos⟩
  have hv : ∀ i, i < N → (c i).down.val = i := fun i hi => Nat.mod_eq_of_lt hi
  have hne : ∀ i j, i < N → j < N → i ≠ j → c i ≠ c j := by
    intro i j hi hj hij e
    have e2 : (c i).down.val = (c j).down.val :=
      congrArg (fun x : ULift.{u} (Fin N) => x.down.val) e
    rw [hv i hi, hv j hj] at e2
    exact hij e2
  have hT : ∀ q ∈ (↑S : Set (Formula lgV [])), TrueIn (lgI c) q := by
    intro q hq
    obtain ⟨i, j, hij, hjN, rfl⟩ := hN0 q (Finset.mem_coe.mp hq)
    rw [lg_prem_iff]
    refine ⟨fun a => if a 0 = c i then c 0 else c 1, ?_, ?_⟩
    · show (if c i = c i then c 0 else c 1) = c 0
      exact if_pos rfl
    · show (if c j = c i then c 0 else c 1) = c 1
      exact if_neg (hne j i (by omega) (by omega) (by omega))
  have hP := hE (ULift.{u} (Fin N)) ⟨c 0⟩ (lgI c) hT
  rcases (lg_p_iff _).mp hP with h01 | ⟨F, G, hG, y, H, hH1, hH2⟩
  · exact hne 0 1 (by omega) (by omega) (by omega) h01
  · have hinj : Function.Injective (fun x : ULift.{u} (Fin N) => F (fun _ => x)) :=
      Function.LeftInverse.injective (g := fun z => G (fun _ => z)) hG
    obtain ⟨x, hx⟩ := Finite.surjective_of_injective hinj y
    have hx' : F (fun _ => x) = y := hx
    have h2 := hH2 x
    rw [hx'] at h2
    have h3 : lgK (lgI c) 0 = lgK (lgI c) 1 := h2.symm.trans hH1
    exact hne 0 1 (by omega) (by omega) (by omega) h3

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_464037.main) := by
  intro h
  obtain ⟨S, hS, hE⟩ := h lgV lgT lgP lg_partA
  obtain ⟨N0, hN0⟩ := lg_bound S hS
  exact lg_partB S N0 hN0 hE
