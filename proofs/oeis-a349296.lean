import OMAStatements.S_oeis_a349296
import Mathlib.Data.Sym.Sym2
import Mathlib.Data.Fintype.Perm
import Mathlib.GroupTheory.GroupAction.Quotient
import Mathlib.Data.Set.Card
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.FinCases
import Mathlib.Logic.Function.Iterate
import Mathlib.Data.Fintype.Pi
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Tactic.Positivity

namespace TetrahedronOrbit

abbrev Vertex := Fin 4
abbrev Edge := Sym2 Vertex
abbrev Labels := Edge → ℕ
abbrev G := Equiv.Perm Vertex

/-- Four edges meeting every edge orbit of a nonidentity vertex relabeling. -/
def representatives (u v w z : Vertex) : Fin 4 → Vertex × Vertex :=
  match u, v, w, z with
  | 0, 1, 3, 2 => ![(0, 1), (0, 2), (1, 2), (2, 3)]
  | 0, 2, 1, 3 => ![(0, 1), (0, 3), (1, 2), (1, 3)]
  | 0, 2, 3, 1 => ![(0, 1), (1, 2), (0, 1), (0, 1)]
  | 0, 3, 1, 2 => ![(0, 1), (1, 2), (0, 1), (0, 1)]
  | 0, 3, 2, 1 => ![(0, 1), (0, 2), (1, 2), (1, 3)]
  | 1, 0, 2, 3 => ![(0, 1), (0, 2), (0, 3), (2, 3)]
  | 1, 0, 3, 2 => ![(0, 1), (0, 2), (0, 3), (2, 3)]
  | 1, 2, 0, 3 => ![(0, 1), (0, 3), (0, 1), (0, 1)]
  | 1, 2, 3, 0 => ![(0, 1), (0, 2), (0, 1), (0, 1)]
  | 1, 3, 0, 2 => ![(0, 1), (0, 3), (0, 1), (0, 1)]
  | 1, 3, 2, 0 => ![(0, 1), (0, 2), (0, 1), (0, 1)]
  | 2, 0, 1, 3 => ![(0, 1), (0, 3), (0, 1), (0, 1)]
  | 2, 0, 3, 1 => ![(0, 1), (0, 3), (0, 1), (0, 1)]
  | 2, 1, 0, 3 => ![(0, 1), (0, 2), (0, 3), (1, 3)]
  | 2, 1, 3, 0 => ![(0, 1), (0, 2), (0, 1), (0, 1)]
  | 2, 3, 0, 1 => ![(0, 1), (0, 2), (0, 3), (1, 3)]
  | 2, 3, 1, 0 => ![(0, 1), (0, 2), (0, 1), (0, 1)]
  | 3, 0, 1, 2 => ![(0, 1), (0, 2), (0, 1), (0, 1)]
  | 3, 0, 2, 1 => ![(0, 1), (0, 2), (0, 1), (0, 1)]
  | 3, 1, 0, 2 => ![(0, 1), (0, 2), (0, 1), (0, 1)]
  | 3, 1, 2, 0 => ![(0, 1), (0, 2), (0, 3), (1, 2)]
  | 3, 2, 0, 1 => ![(0, 1), (0, 2), (0, 1), (0, 1)]
  | 3, 2, 1, 0 => ![(0, 1), (0, 2), (0, 3), (1, 2)]
  | _, _, _, _ => ![(0,1), (0,2), (0,3), (1,2)]

def edgeCover (u v w z : Vertex) : Prop :=
  let t : Vertex → Vertex := ![u,v,w,z]
  Function.Injective t → t ≠ id → ∀ i j : Vertex, i = j ∨
    ∃ r e : Fin 4, let ab := representatives u v w z r
        s(i,j) = s(t^[e.val] ab.1, t^[e.val] ab.2)

instance (u v w z : Vertex) : Decidable (edgeCover u v w z) := by
  unfold edgeCover
  infer_instance

set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
theorem cover_all (u v w z : Vertex) : edgeCover u v w z := by
  fin_cases u <;> fin_cases v <;> fin_cases w <;> fin_cases z <;> decide

end TetrahedronOrbit

namespace TetrahedronOrbit

def relabel (σ : G) (f : Labels) (e : Edge) : ℕ := f (e.map σ.symm)

def stable (S : Set Labels) : Prop := ∀ σ : G, ∀ f ∈ S, relabel σ f ∈ S

def action (S : Set Labels) (hS : stable S) : MulAction G S where
  smul σ f := ⟨relabel σ f.1, hS σ f.1 f.2⟩
  one_smul f := by
    apply Subtype.ext
    funext e
    refine Sym2.inductionOn e (fun i j => ?_)
    rfl
  mul_smul σ τ f := by
    apply Subtype.ext
    funext e
    refine Sym2.inductionOn e (fun i j => ?_)
    rfl

def orbitSet (f : Labels) : Set Labels :=
  {g | ∃ σ : G, ∀ e, g (e.map σ) = f e}

lemma sameOrbit (f g : Labels) : g ∈ orbitSet f ↔ ∃ σ : G, relabel σ f = g := by
  constructor
  · rintro ⟨σ, h⟩
    refine ⟨σ, funext (fun e => ?_)⟩
    refine Sym2.inductionOn e (fun i j => ?_)
    simpa [relabel] using (h s(σ.symm i, σ.symm j)).symm
  · rintro ⟨σ, rfl⟩
    refine ⟨σ, fun e => ?_⟩
    refine Sym2.inductionOn e (fun i j => ?_)
    simp [relabel]

lemma stable_finite (n : ℕ) (S : Set Labels) (h : ∀ f ∈ S, ∀ e, f e ≤ n) : S.Finite := by
  classical
  let keys : S → Edge → Fin (n + 1) := fun f e => ⟨f.1 e, Nat.lt_succ_of_le (h f.1 f.2 e)⟩
  have inj : Function.Injective keys := by
    intro f g hfg
    apply Subtype.ext
    funext e
    exact congrArg Fin.val (congrFun hfg e)
  exact Finite.of_injective keys inj

lemma fixed_count (n : ℕ) (S : Set Labels) (hn : ∀ f ∈ S, ∀ e, f e ≤ n)
    (hd : ∀ f ∈ S, ∀ i : Vertex, f s(i,i) = 0)
    (σ : G) (hσ : σ ≠ 1) :
    Nat.card {f : S // relabel σ f.1 = f.1} ≤ (n + 1)^4 := by
  classical
  let rep := representatives (σ 0) (σ 1) (σ 2) (σ 3)
  let key : {f : S // relabel σ f.1 = f.1} → Fin 4 → Fin (n + 1) :=
    fun f j => ⟨f.1.1 s((rep j).1,(rep j).2), Nat.lt_succ_of_le (hn _ f.1.2 _)⟩
  have hvec : (![σ 0,σ 1,σ 2,σ 3] : Vertex → Vertex) = σ := by
    funext i
    fin_cases i <;> rfl
  have hc := cover_all (σ 0) (σ 1) (σ 2) (σ 3)
  unfold edgeCover at hc
  dsimp only at hc
  rw [hvec] at hc
  have ht : (σ : Vertex → Vertex) ≠ id := by
    intro bad
    apply hσ
    exact Equiv.ext (fun i => congrFun bad i)
  have key_inj : Function.Injective key := by
    intro f g hfg
    apply Subtype.ext
    apply Subtype.ext
    funext e
    refine Sym2.inductionOn e (fun i j => ?_)
    have invariant (u : {f : S // relabel σ f.1 = f.1}) (k : ℕ) (i j : Vertex) :
        u.1.1 s(σ^[k] i, σ^[k] j) = u.1.1 s(i,j) := by
      induction k with
      | zero => rfl
      | succ k ih =>
        rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
        have he := congrFun u.2 s(σ (σ^[k] i), σ (σ^[k] j))
        have hu : u.1.1 s(σ (σ^[k] i), σ (σ^[k] j)) = u.1.1 s(σ^[k] i, σ^[k] j) := by
          simpa [relabel] using he.symm
        exact hu.trans ih
    rcases hc σ.injective ht i j with h | ⟨r,k,h⟩
    · subst j
      exact (hd _ f.1.2 i).trans (hd _ g.1.2 i).symm
    · change s(i,j) = s(σ^[k.val] (rep r).1, σ^[k.val] (rep r).2) at h
      rw [h, invariant f, invariant g]
      exact congrArg Fin.val (congrFun hfg r)
  haveI : Finite S := stable_finite n S hn
  have hh := Nat.card_le_card_of_injective key key_inj
  simpa [Nat.card_eq_fintype_card, Fintype.card_pi] using hh


lemma orbit_count_bounds (n : ℕ) (S : Set Labels) (hs : stable S)
    (hn : ∀ f ∈ S, ∀ e, f e ≤ n) (hd : ∀ f ∈ S, ∀ i : Vertex, f s(i,i) = 0) :
    S.ncard ≤ 24 * (orbitSet '' S).ncard ∧
    24 * (orbitSet '' S).ncard ≤ S.ncard + 23 * (n + 1)^4 := by
  classical
  letI : Finite S := stable_finite n S hn
  letI : Fintype S := Fintype.ofFinite _
  letI groupAction : MulAction G S := action S hs
  let Q := MulAction.orbitRel.Quotient G S
  letI : Fintype Q := Fintype.ofFinite _
  let repr : Q → Set Labels := fun u => Subtype.val '' u.orbit
  have hini : Function.Injective repr :=
    Subtype.val_injective.image_injective.comp MulAction.orbitRel.Quotient.orbit_injective
  have himg (f : S) : repr (Quotient.mk (MulAction.orbitRel G S) f) = orbitSet f.1 := by
    ext g
    constructor
    · rintro ⟨u, hu, rfl⟩
      change u ∈ MulAction.orbit G f at hu
      obtain ⟨σ, hσ⟩ := hu
      exact (sameOrbit _ _).2 ⟨σ, congrArg Subtype.val hσ⟩
    · intro hg
      obtain ⟨σ, rfl⟩ := (sameOrbit _ _).1 hg
      exact ⟨σ • f, ⟨σ, rfl⟩, rfl⟩
  have hrange : Set.range repr = orbitSet '' S := by
    ext u
    constructor
    · rintro ⟨q,rfl⟩
      induction q using Quotient.inductionOn with
      | _ x => exact ⟨x.1,x.2,(himg x).symm⟩
    · rintro ⟨f,hf,rfl⟩
      exact ⟨Quotient.mk (MulAction.orbitRel G S) ⟨f,hf⟩, himg ⟨f,hf⟩⟩
  have hcard : (orbitSet '' S).ncard = Fintype.card Q := by
    rw [← hrange, Set.ncard_range_of_injective hini, Nat.card_eq_fintype_card]
  haveI (σ : G) : Fintype (MulAction.fixedBy S σ) := Fintype.ofFinite _
  let cnt (σ : G) := Fintype.card (MulAction.fixedBy S σ)
  have hcardG : Fintype.card G = 24 := by
    change Fintype.card (Equiv.Perm (Fin 4)) = 24
    rw [Fintype.card_perm, Fintype.card_fin]
    decide
  have hburn : (∑ σ : G, cnt σ) = (orbitSet '' S).ncard * 24 := by
    rw [hcard, ← hcardG]
    exact MulAction.sum_card_fixedBy_eq_card_orbits_mul_card_group G S
  have hone : cnt 1 = S.ncard := by
    have hh : MulAction.fixedBy S (1 : G) = Set.univ := by ext f; simp [MulAction.fixedBy]
    change Fintype.card _ = S.ncard
    rw [← Nat.card_eq_fintype_card, hh]
    exact Nat.card_congr (Equiv.Set.univ S)
  have hbound (σ : G) (hσ : σ ≠ 1) : cnt σ ≤ (n+1)^4 := by
    change Fintype.card _ ≤ _
    rw [← Nat.card_eq_fintype_card]
    have hh : MulAction.fixedBy S σ = {f : S | relabel σ f.1 = f.1} := by
      ext f
      change (σ • f = f) ↔ _
      exact Subtype.ext_iff
    rw [hh]
    exact fixed_count n S hn hd σ hσ
  have split := Finset.sum_erase_add (s := (Finset.univ : Finset G)) cnt (Finset.mem_univ (1 : G))
  have sum_bound :
      (∑ σ ∈ (Finset.univ : Finset G).erase 1, cnt σ) ≤ 23 * (n+1)^4 := by
    calc
      _ ≤ ∑ σ ∈ (Finset.univ : Finset G).erase 1, (n+1)^4 :=
        Finset.sum_le_sum fun σ hσ => hbound σ (Finset.mem_erase.mp hσ).1
      _ = _ := by simp [Finset.card_erase_of_mem, hcardG]
  rw [hone, hburn, Nat.mul_comm _ 24] at split
  omega

end TetrahedronOrbit

namespace TetrahedronOrbit

open OMA.S_oeis_a349296

lemma cm_relabel (σ : G) (f : Labels) :
    cm (relabel σ f) = (cm f).submatrix (Equiv.optionCongr σ.symm) (Equiv.optionCongr σ.symm) := by
  ext i j
  cases i <;> cases j <;> rfl

lemma isTetra_relabel (σ : G) (f : Labels) (h : IsTetra f) : IsTetra (relabel σ f) := by
  first
  | simpa only [IsTetra, cm_relabel, Matrix.det_submatrix_equiv_self] using h
  | refine ⟨?_, ?_⟩
    · intro i j k hij hjk hik
      exact h.1 _ _ _ (σ.symm.injective.ne hij) (σ.symm.injective.ne hjk) (σ.symm.injective.ne hik)
    · simpa only [cm_relabel, Matrix.det_submatrix_equiv_self] using h.2

lemma tetra_stable (n : ℕ) : stable (Tn n) := by
  intro σ f hf
  rcases hf with ⟨hd, hb, ⟨e, he, hen⟩, ht⟩
  refine ⟨fun x hx => hd _ (hx.map), fun x hx => hb _ (fun h => hx ((Sym2.isDiag_map σ.symm.injective).1 h)), ?_, isTetra_relabel σ f ht⟩
  refine ⟨e.map σ, fun h => he ((Sym2.isDiag_map σ.injective).1 h), ?_⟩
  have cancel : (e.map σ).map σ.symm = e := by
    refine Sym2.inductionOn e (fun i j => ?_)
    simp
  exact (congrArg f cancel).trans hen

lemma tetra_orbit_bounds (n : ℕ) :
    a n ≤ 24 * b n ∧ 24 * b n ≤ a n + 23 * (n+1)^4 := by
  apply orbit_count_bounds n (Tn n) (tetra_stable n)
  · intro f hf e
    by_cases he : e.IsDiag
    · rw [hf.1 e he]
      exact Nat.zero_le n
    · exact (hf.2.1 e he).2
  · intro f hf i
    exact hf.1 _ (Sym2.mk_isDiag_iff.mpr rfl)

end TetrahedronOrbit

/-! A five-dimensional box of tetrahedra with largest edge exactly n. -/

namespace TetrahedronRatio.Interior

open OMA.S_oeis_a349296

private def assignment (a b c d e f : ℕ) (z : Sym2 (Fin 4)) : ℕ :=
  if z = s(0, 1) then a else if z = s(0, 2) then b else if z = s(0, 3) then c
  else if z = s(1, 2) then d else if z = s(1, 3) then e else if z = s(2, 3) then f
  else 0

private def cmFive (a b c d e f : ℤ) : Matrix (Fin 5) (Fin 5) ℤ :=
  !![0, 1, 1, 1, 1; 1, 0, a, b, c; 1, a, 0, d, e; 1, b, d, 0, f; 1, c, e, f, 0]

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 8192 in
/-- The three off-diagonal entries of twice the edge Gram matrix are
    a+b-d, a+c-e, b+c-f, with a through f denoting squared lengths. -/
private theorem det_five (a b c d e f : ℤ) :
    (cmFive a b c d e f).det =
      8*a*b*c + 2*(a+b-d)*(a+c-e)*(b+c-f) -
      2*a*(b+c-f)^2 - 2*b*(a+c-e)^2 - 2*c*(a+b-d)^2 := by
  rw [Matrix.det_succ_row_zero]
  simp only [Matrix.det_succ_row_zero (n := 3), Matrix.det_fin_three,
    Fin.sum_univ_succ, Finset.univ_eq_empty, Finset.sum_empty, Matrix.submatrix_apply]
  norm_num [cmFive, Fin.succAbove, Fin.succ, Fin.castSucc, Fin.castAdd, Fin.castLE,
    Fin.lt_def, Matrix.cons_val]
  ring

private theorem det_assignment (a b c d e f : ℕ) :
    (cm (assignment a b c d e f)).det =
      (cmFive ((a:ℤ)^2) ((b:ℤ)^2) ((c:ℤ)^2) ((d:ℤ)^2) ((e:ℤ)^2) ((f:ℤ)^2)).det := by
  rw [← Matrix.det_submatrix_equiv_self (finSuccEquiv 4) (cm (assignment a b c d e f))]
  congr 1
  ext i j
  fin_cases i <;> fin_cases j <;> rfl

private def near (q x : ℝ) : Prop := (99/100)*q ≤ x ∧ x ≤ q

private theorem gram_positive {q a b c d e f : ℝ} (hq : 0 < q)
    (ha : near q a) (hb : near q b) (hc : near q c) (hd : near q d)
    (he : near q e) (hf : near q f) :
    0 < 8*a*b*c + 2*(a+b-d)*(a+c-e)*(b+c-f) -
      2*a*(b+c-f)^2 - 2*b*(a+c-e)^2 - 2*c*(a+b-d)^2 := by
  have cross {u v w : ℝ} (hu : near q u) (hv : near q v) (hw : near q w) :
      0 ≤ u+v-w ∧ u+v-w ≤ (101/100)*q := by
    constructor <;> linarith [hu.1, hu.2, hv.1, hv.2, hw.1, hw.2]
  have x := cross ha hb hd
  have y := cross ha hc he
  have z := cross hb hc hf
  have ha₀ : 0 ≤ a := by linarith [ha.1]
  have hb₀ : 0 ≤ b := by linarith [hb.1]
  have low : ((99/100)*q)^3 ≤ a*b*c := by
    rw [pow_succ, pow_two]
    gcongr <;> solve_by_elim [mul_nonneg, ha.1, hb.1, hc.1]
  have high {u w : ℝ} (hu : near q u) (hw : 0 ≤ w ∧ w ≤ (101/100)*q) :
      u*w^2 ≤ q*((101/100)*q)^2 := by
    gcongr <;> first | exact hu.2 | exact hw.1 | exact hw.2
  have hxyz := mul_nonneg (mul_nonneg x.1 y.1) z.1
  nlinarith only [low, high ha z, high hb y, high hc x, hxyz, pow_pos hq 3]

private def large (n k : ℕ) : Prop := 999*n ≤ 1000*k ∧ k ≤ n

private theorem near_square {n k : ℕ} (hk : large n k) :
    near ((n:ℝ)^2) ((k:ℝ)^2) := by
  have hlo : 999*(n:ℝ) ≤ 1000*(k:ℝ) := by exact_mod_cast hk.1
  have hratio : (999/1000)*(n:ℝ) ≤ k := by linarith
  have hsq := pow_le_pow_left₀ (by positivity : 0 ≤ (999/1000)*(n:ℝ)) hratio 2
  exact ⟨by nlinarith [sq_nonneg (n:ℝ)], pow_le_pow_left₀ (by positivity) (by exact_mod_cast hk.2) 2⟩

private theorem positive_assignment {n a b c d e f : ℕ} (hn : 0 < n)
    (ha : large n a) (hb : large n b) (hc : large n c)
    (hd : large n d) (he : large n e) (hf : large n f) :
    0 < (cm (assignment a b c d e f)).det := by
  rw [det_assignment, det_five]
  have hq : 0 < (n:ℝ)^2 := pow_pos (by exact_mod_cast hn) 2
  have h := gram_positive hq (near_square ha) (near_square hb) (near_square hc)
    (near_square hd) (near_square he) (near_square hf)
  exact_mod_cast h

private theorem assignment_edges (a b c d e f : ℕ) (z : Sym2 (Fin 4)) :
    (z.IsDiag → assignment a b c d e f z = 0) ∧
    (¬z.IsDiag → assignment a b c d e f z ∈ [a,b,c,d,e,f]) := by
  induction z using Sym2.inductionOn
  rename_i i j
  fin_cases i <;> fin_cases j <;> norm_num [assignment, Sym2.eq_iff, Sym2.mk_isDiag_iff, Fin.ext_iff]

private def box (n : ℕ) (u : Fin 5 → Fin (n/1000)) : Sym2 (Fin 4) → ℕ :=
  assignment n (n-u 0) (n-u 1) (n-u 2) (n-u 3) (n-u 4)

private theorem large_entry (n : ℕ) (i : Fin (n/1000)) : large n (n-i) := by
  have hi := i.isLt
  constructor <;> omega

set_option maxRecDepth 8192 in
private theorem box_mem {n : ℕ} (hn : 1000 ≤ n) (u : Fin 5 → Fin (n/1000)) :
    box n u ∈ Tn n := by
  have hN : large n n := ⟨by omega, le_rfl⟩
  have hnd (z : Sym2 (Fin 4)) (hz : ¬z.IsDiag) : large n (box n u z) := by
    have h := (assignment_edges n (n-u 0) (n-u 1) (n-u 2) (n-u 3) (n-u 4) z).2 hz
    change box n u z ∈ _ at h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with h | h | h | h | h | h <;> rw [h] <;> first | exact hN | apply large_entry
  have tri (i j k : Fin 4) (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k) :
      box n u s(i,k) < box n u s(i,j) + box n u s(j,k) := by
    have h₁ := (hnd s(i,j) (fun h => hij (Sym2.mk_isDiag_iff.mp h))).1
    have h₂ := (hnd s(j,k) (fun h => hjk (Sym2.mk_isDiag_iff.mp h))).1
    have h₃ := (hnd s(i,k) (fun h => hik (Sym2.mk_isDiag_iff.mp h))).2
    omega
  have detpos : 0 < (cm (box n u)).det :=
    positive_assignment (by omega) hN (large_entry n (u 0)) (large_entry n (u 1))
      (large_entry n (u 2)) (large_entry n (u 3)) (large_entry n (u 4))
  refine ⟨fun z => (assignment_edges _ _ _ _ _ _ z).1, ?_, ?_, ?_⟩
  · intro z hz
    obtain ⟨hl, hu⟩ := hnd z hz
    exact ⟨by omega, hu⟩
  · exact ⟨s(0,1), by decide, rfl⟩
  · unfold IsTetra
    solve_by_elim [And.intro]

private theorem box_injective (n : ℕ) : Function.Injective (box n) := by
  let edges : Fin 5 → Sym2 (Fin 4) := ![s(0,2), s(0,3), s(1,2), s(1,3), s(2,3)]
  have readEdge (u : Fin 5 → Fin (n/1000)) (i : Fin 5) : box n u (edges i) = n-u i := by
    fin_cases i <;> rfl
  intro u v h
  funext i
  apply Fin.ext
  have eq := congrFun h (edges i)
  rw [readEdge, readEdge] at eq
  have hu := (u i).isLt
  have hv := (v i).isLt
  omega

private theorem tetra_finite (n : ℕ) : (Tn n).Finite := by
  apply (Set.finite_range (fun v : Sym2 (Fin 4) → Fin (n+1) => fun z => (v z).val)).subset
  intro f hf
  have bounded (z : Sym2 (Fin 4)) : f z ≤ n := by
    by_cases h : z.IsDiag
    · rw [hf.1 z h]
      exact Nat.zero_le _
    · exact (hf.2.1 z h).2
  exact ⟨fun z => ⟨f z, Nat.lt_succ_of_le (bounded z)⟩, rfl⟩

/-- Fix edge 01 at n. Each of the other five edges admits n/1000 independent
    downward offsets, and the resulting assignments satisfy the strict face
    inequalities and have positive Cayley-Menger determinant. -/
theorem interior_lower (n : ℕ) (hn : 1000 ≤ n) :
    (n/1000)^5 ≤ (Tn n).ncard := by
  have bound := Set.ncard_le_ncard (Set.range_subset_iff.mpr (box_mem hn)) (tetra_finite n)
  rw [Set.ncard_range_of_injective (box_injective n)] at bound
  simpa [Nat.card_eq_fintype_card] using bound

end TetrahedronRatio.Interior

namespace TetrahedronRatio

theorem ratio_limit_of_bounds (a b : ℕ → ℕ)
    (box : ∀ n, 1000 ≤ n → (n / 1000)^5 ≤ a n)
    (bounds : ∀ n, a n ≤ 24 * b n ∧ 24 * b n ≤ a n + 23 * (n+1)^4) :
    Filter.Tendsto (fun n => (a n : ℝ) / (b n : ℝ)) Filter.atTop (nhds 24) := by
  apply Metric.tendsto_atTop.mpr
  intro ε hε
  let K : ℝ := 24 * 23 * 16 * 2000^5
  obtain ⟨N, hN⟩ := exists_nat_gt (K / ε)
  refine ⟨max N 2000, ?_⟩
  intro n hn
  have hnN : N ≤ n := le_trans (le_max_left ..) hn
  have hn₂ : 2000 ≤ n := le_trans (le_max_right ..) hn
  have hn₀ : 0 < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hn₁ : 1 ≤ (n : ℝ) := by exact_mod_cast (show 1 ≤ n by omega)
  have hg : K / ε < (n : ℝ) := lt_of_lt_of_le hN (by exact_mod_cast hnN)
  have hK : K < ε * n := by simpa [mul_comm] using (div_lt_iff₀ hε).mp hg
  have hdiv : n ≤ 2000 * (n / 1000) := by omega
  have hbox : (n / 1000 : ℕ)^5 ≤ a n := box n (by omega)
  obtain ⟨ha, hc⟩ := bounds n
  have hba : (a n : ℝ) ≤ 24 * b n := by exact_mod_cast ha
  have hdiff : 24 * (b n : ℝ) - a n ≤ 23 * ((n : ℝ)+1)^4 := by
    have : 24 * (b n : ℝ) ≤ a n + 23 * ((n : ℝ)+1)^4 := by exact_mod_cast hc
    linarith
  have hscale : (n : ℝ)^5 ≤ 2000^5 * (24 * b n : ℝ) := by
    calc
      (n : ℝ)^5 ≤ (2000 * ((n / 1000 : ℕ) : ℝ))^5 :=
        pow_le_pow_left₀ (le_of_lt hn₀) (by exact_mod_cast hdiv) _
      _ = 2000^5 * (((n / 1000 : ℕ) : ℝ))^5 := mul_pow ..
      _ ≤ 2000^5 * (a n : ℝ) := by gcongr; exact_mod_cast hbox
      _ ≤ _ := by gcongr
  have hbpos : 0 < (b n : ℝ) := by
    have : 0 < (n : ℝ)^5 := by positivity
    linarith
  have herr : 24 * (b n : ℝ) - a n ≤ 23 * 16 * (n : ℝ)^4 := by
    calc
      _ ≤ 23 * ((n : ℝ)+1)^4 := hdiff
      _ ≤ 23 * (2*(n : ℝ))^4 := by gcongr; linarith
      _ = _ := by ring
  have hbig : K * (n : ℝ)^4 < ε * (2000^5 * (24 * b n : ℝ)) := by
    calc
      _ < (ε * n) * (n : ℝ)^4 := mul_lt_mul_of_pos_right hK (by positivity)
      _ = ε * (n : ℝ)^5 := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hscale hε.le
  have hsmall : 24 * (b n : ℝ) - a n < ε * b n := by
    dsimp [K] at hbig
    linarith
  rw [Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr ((div_le_iff₀ hbpos).mpr hba))]
  have := (lt_div_iff₀ hbpos).mpr (show (24-ε) * (b n : ℝ) < a n by linarith)
  linarith

end TetrahedronRatio

theorem OMA.solution : type_of% @OMA.S_oeis_a349296.main := by
  exact TetrahedronRatio.ratio_limit_of_bounds OMA.S_oeis_a349296.a OMA.S_oeis_a349296.b
      TetrahedronRatio.Interior.interior_lower TetrahedronOrbit.tetra_orbit_bounds
