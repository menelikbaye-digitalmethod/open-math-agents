import OMAStatements.S_oeis_a333897
import Mathlib.GroupTheory.GroupAction.Quotient
import Mathlib.GroupTheory.Perm.Centralizer
import Mathlib.GroupTheory.Perm.Fin
import Mathlib.GroupTheory.Perm.Cycle.Type
import Mathlib.RingTheory.PowerSeries.Inverse
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Data.Fintype.BigOperators
import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Logic.Relation
import Mathlib.Data.Finite.Perm
import Mathlib.Tactic

/-
Proof of the two formulas of OEIS A333897, for the statement whose graphs are given by the
multiplicities of the three pairs of opposite edges. These graphs, with every degree at most n,
correspond one to one to the symmetric loopless matrices with every row sum at most n, and the
relabelings correspond, so the two numbers of classes agree. For the matrices, the 24
relabelings of the four nodes act and the classes are the orbits, so Burnside's lemma gives
24 a(n) as the sum of the fixed counts. Fixed graphs are counted for every n for one permutation
of each of the five cycle types; for the identity, the edges 01 and 23 are split off and the
remaining 2 by 2 block of cross edges is counted by its row and column sums. The class sum gives
a(n) on each residue class modulo 6, and the recurrence and the generating function follow.
-/

/- Labeled graphs on four nodes as matrices, relabeling, and the number of classes. -/

namespace A333897P

open PowerSeries

/-- A loopless multigraph on the labeled nodes `Fin 4`, every degree at most `n`,
given by its matrix of edge multiplicities. -/
structure Graph4 (n : ℕ) where
  mult : Fin 4 → Fin 4 → ℕ
  symm : ∀ i j, mult i j = mult j i
  loopless : ∀ i, mult i i = 0
  bounded : ∀ i, ∑ j, mult i j ≤ n

/-- Two labeled graphs are isomorphic when a relabeling of the nodes carries one onto the other. -/
def Iso {n : ℕ} (G H : Graph4 n) : Prop :=
  ∃ σ : Equiv.Perm (Fin 4), ∀ i j, G.mult i j = H.mult (σ i) (σ j)

/-- The number of isomorphism classes. -/
noncomputable def a333897 (n : ℕ) : ℕ := Nat.card (Quot (@Iso n))


end A333897P

/- Labeled graphs, the relabeling action, Burnside, and the number of classes. -/

namespace A333897P


variable {n : ℕ}

theorem G4ext {G H : Graph4 n} (h : G.mult = H.mult) : G = H := by
  obtain ⟨m1, s1, l1, b1⟩ := G
  obtain ⟨m2, s2, l2, b2⟩ := H
  have h' : m1 = m2 := h
  subst h'
  rfl

theorem mult_le (G : Graph4 n) (i j : Fin 4) : G.mult i j ≤ n :=
  (Finset.single_le_sum (fun k _ => Nat.zero_le (G.mult i k)) (Finset.mem_univ j)).trans
    (G.bounded i)

instance instFiniteG4 (n : ℕ) : Finite (Graph4 n) := by
  refine Finite.of_injective (fun (G : Graph4 n) (i j : Fin 4) =>
    (⟨G.mult i j, Nat.lt_succ_of_le (mult_le G i j)⟩ : Fin (n + 1))) ?_
  intro G H h
  apply G4ext
  funext i j
  exact congrArg Fin.val (congrFun (congrFun h i) j)

/-- The six edge values of a graph, in the order 01 02 03 12 13 23. -/
def mk6 (x01 x02 x03 x12 x13 x23 : ℕ) : Fin 4 → Fin 4 → ℕ :=
  ![![0, x01, x02, x03], ![x01, 0, x12, x13], ![x02, x12, 0, x23], ![x03, x13, x23, 0]]

theorem mk6_symm (x01 x02 x03 x12 x13 x23 : ℕ) (i j : Fin 4) :
    mk6 x01 x02 x03 x12 x13 x23 i j = mk6 x01 x02 x03 x12 x13 x23 j i := by
  fin_cases i <;> fin_cases j <;> rfl

theorem mk6_loopless (x01 x02 x03 x12 x13 x23 : ℕ) (i : Fin 4) :
    mk6 x01 x02 x03 x12 x13 x23 i i = 0 := by
  fin_cases i <;> rfl

/-- A graph from its six edge values and its four degree bounds. -/
def mkG (x01 x02 x03 x12 x13 x23 : ℕ) (h0 : x01 + x02 + x03 ≤ n) (h1 : x01 + x12 + x13 ≤ n)
    (h2 : x02 + x12 + x23 ≤ n) (h3 : x03 + x13 + x23 ≤ n) : Graph4 n where
  mult := mk6 x01 x02 x03 x12 x13 x23
  symm := mk6_symm _ _ _ _ _ _
  loopless := mk6_loopless _ _ _ _ _ _
  bounded := by
    intro i
    rw [Fin.sum_univ_four]
    fin_cases i
    · show 0 + x01 + x02 + x03 ≤ n
      omega
    · show x01 + 0 + x12 + x13 ≤ n
      omega
    · show x02 + x12 + 0 + x23 ≤ n
      omega
    · show x03 + x13 + x23 + 0 ≤ n
      omega

theorem eq_mk6 (G : Graph4 n) :
    G.mult = mk6 (G.mult 0 1) (G.mult 0 2) (G.mult 0 3) (G.mult 1 2) (G.mult 1 3)
      (G.mult 2 3) := by
  funext i j
  fin_cases i <;> fin_cases j <;>
    first
    | rfl
    | exact G.loopless _
    | exact G.symm _ _

theorem deg (G : Graph4 n) :
    G.mult 0 1 + G.mult 0 2 + G.mult 0 3 ≤ n ∧ G.mult 0 1 + G.mult 1 2 + G.mult 1 3 ≤ n ∧
    G.mult 0 2 + G.mult 1 2 + G.mult 2 3 ≤ n ∧ G.mult 0 3 + G.mult 1 3 + G.mult 2 3 ≤ n := by
  have r0 := G.bounded 0
  have r1 := G.bounded 1
  have r2 := G.bounded 2
  have r3 := G.bounded 3
  simp only [Fin.sum_univ_four] at r0 r1 r2 r3
  have l0 := G.loopless 0
  have l1 := G.loopless 1
  have l2 := G.loopless 2
  have l3 := G.loopless 3
  have s10 := G.symm 1 0
  have s20 := G.symm 2 0
  have s21 := G.symm 2 1
  have s30 := G.symm 3 0
  have s31 := G.symm 3 1
  have s32 := G.symm 3 2
  omega

theorem lower (G : Graph4 n) :
    G.mult 1 0 = G.mult 0 1 ∧ G.mult 2 0 = G.mult 0 2 ∧ G.mult 2 1 = G.mult 1 2 ∧
    G.mult 3 0 = G.mult 0 3 ∧ G.mult 3 1 = G.mult 1 3 ∧ G.mult 3 2 = G.mult 2 3 :=
  ⟨G.symm _ _, G.symm _ _, G.symm _ _, G.symm _ _, G.symm _ _, G.symm _ _⟩

/-- The symmetric group acts on labeled graphs by relabeling the nodes. -/
instance instMulActionG4 (n : ℕ) : MulAction (Equiv.Perm (Fin 4)) (Graph4 n) where
  smul σ G :=
    { mult := fun i j => G.mult (σ⁻¹ i) (σ⁻¹ j)
      symm := fun i j => G.symm _ _
      loopless := fun i => G.loopless _
      bounded := fun i =>
        (Equiv.sum_comp σ⁻¹ (fun j => G.mult (σ⁻¹ i) j)).trans_le (G.bounded _) }
  one_smul G := G4ext rfl
  mul_smul σ τ G := G4ext rfl

theorem pinv_apply (σ : Equiv.Perm (Fin 4)) (x : Fin 4) : σ⁻¹ (σ x) = x := σ.symm_apply_apply x

theorem papply_inv (σ : Equiv.Perm (Fin 4)) (x : Fin 4) : σ (σ⁻¹ x) = x := σ.apply_symm_apply x

@[simp] theorem smul_mult (σ : Equiv.Perm (Fin 4)) (G : Graph4 n) (i j : Fin 4) :
    (σ • G).mult i j = G.mult (σ⁻¹ i) (σ⁻¹ j) := rfl

/-- Burnside's lemma for this action, with `Nat.card`. -/
theorem burnside (n : ℕ) :
    ∑ σ : Equiv.Perm (Fin 4), Nat.card (MulAction.fixedBy (Graph4 n) σ) =
      Nat.card (MulAction.orbitRel.Quotient (Equiv.Perm (Fin 4)) (Graph4 n)) * 24 := by
  classical
  letI : Fintype (Graph4 n) := Fintype.ofFinite _
  letI : Fintype (MulAction.orbitRel.Quotient (Equiv.Perm (Fin 4)) (Graph4 n)) :=
    Fintype.ofFinite _
  have h := MulAction.sum_card_fixedBy_eq_card_orbits_mul_card_group (Equiv.Perm (Fin 4))
    (Graph4 n)
  simp only [← Nat.card_eq_fintype_card] at h
  rw [h, Nat.card_perm, Nat.card_fin]
  rfl

/-- The orbit space. -/
abbrev Orb (n : ℕ) := MulAction.orbitRel.Quotient (Equiv.Perm (Fin 4)) (Graph4 n)

def omk (G : Graph4 n) : Orb n := Quotient.mk (MulAction.orbitRel (Equiv.Perm (Fin 4)) (Graph4 n)) G

theorem omk_eq_iff (G H : Graph4 n) : omk G = omk H ↔ ∃ σ : Equiv.Perm (Fin 4), σ • H = G := by
  constructor
  · intro h
    have h' : G ∈ MulAction.orbit (Equiv.Perm (Fin 4)) H := Quotient.exact h
    exact MulAction.mem_orbit_iff.mp h'
  · intro h
    exact Quotient.sound (MulAction.mem_orbit_iff.mpr h)

/-- Isomorphism classes are the orbits. -/
def toOrb : Quot (@Iso n) → Orb n :=
  Quot.lift omk (by
    intro G H hGH
    obtain ⟨σ, hσ⟩ := hGH
    rw [omk_eq_iff]
    refine ⟨σ⁻¹, ?_⟩
    apply G4ext
    funext i j
    rw [smul_mult, inv_inv]
    exact (hσ i j).symm)

theorem toOrb_bijective : Function.Bijective (@toOrb n) := by
  constructor
  · intro q1 q2 h
    obtain ⟨G, rfl⟩ := Quot.exists_rep q1
    obtain ⟨H, rfl⟩ := Quot.exists_rep q2
    have h' : omk G = omk H := h
    rw [omk_eq_iff] at h'
    obtain ⟨σ, hσ⟩ := h'
    apply Quot.sound
    refine ⟨σ⁻¹, fun i j => ?_⟩
    have := congrArg (fun K : Graph4 n => K.mult i j) hσ
    simp only [smul_mult] at this
    exact this.symm
  · intro ω
    obtain ⟨G, rfl⟩ := Quotient.exists_rep ω
    exact ⟨Quot.mk _ G, rfl⟩

theorem card_orb (n : ℕ) : Nat.card (Orb n) = a333897 n :=
  (Nat.card_eq_of_bijective _ toOrb_bijective).symm

end A333897P

/- Fixed counts are class functions; the 24 permutations by cycle type. -/

namespace A333897P


variable {n : ℕ}

/-- The number of labeled graphs fixed by a permutation. -/
noncomputable def F (n : ℕ) (σ : Equiv.Perm (Fin 4)) : ℕ :=
  Nat.card (MulAction.fixedBy (Graph4 n) σ)

theorem F_conj (n : ℕ) (σ τ : Equiv.Perm (Fin 4)) : F n (τ * σ * τ⁻¹) = F n σ := by
  unfold F
  apply Nat.card_congr
  exact
    { toFun := fun G => ⟨τ⁻¹ • G.1, by
        have hG : (τ * σ * τ⁻¹) • G.1 = G.1 := G.2
        show σ • τ⁻¹ • G.1 = τ⁻¹ • G.1
        calc σ • τ⁻¹ • G.1 = τ⁻¹ • ((τ * σ * τ⁻¹) • G.1) := by
              rw [mul_smul, mul_smul, inv_smul_smul]
          _ = τ⁻¹ • G.1 := by rw [hG]⟩
      invFun := fun G => ⟨τ • G.1, by
        have hG : σ • G.1 = G.1 := G.2
        show (τ * σ * τ⁻¹) • τ • G.1 = τ • G.1
        rw [mul_smul, mul_smul, inv_smul_smul, hG]⟩
      left_inv := fun G => Subtype.ext (smul_inv_smul τ G.1)
      right_inv := fun G => Subtype.ext (inv_smul_smul τ G.1) }

theorem F_of_cycleType {σ ρ : Equiv.Perm (Fin 4)} (h : σ.cycleType = ρ.cycleType) :
    F n σ = F n ρ := by
  obtain ⟨c, hc⟩ := isConj_iff.mp (Equiv.Perm.isConj_iff_cycleType_eq.mpr h)
  rw [← hc, F_conj]

/-- The cycle types of permutations of four points. -/
theorem multiset_cases (m : Multiset ℕ) (h2 : ∀ k ∈ m, 2 ≤ k) (hs : m.sum ≤ 4) :
    m = 0 ∨ m = {2} ∨ m = {2, 2} ∨ m = {3} ∨ m = {4} := by
  induction m using Multiset.induction_on with
  | empty => exact Or.inl rfl
  | cons a s ih =>
    have ha : 2 ≤ a := h2 a (Multiset.mem_cons_self a s)
    have hs' : a + s.sum ≤ 4 := by simpa using hs
    have h2' : ∀ k ∈ s, 2 ≤ k := fun k hk => h2 k (Multiset.mem_cons_of_mem hk)
    rcases ih h2' (by omega) with h | h | h | h | h <;> subst h
    · have ha4 : a ≤ 4 := by simpa using hs'
      interval_cases a <;> decide
    · have ha2 : a ≤ 2 := by
        have : a + 2 ≤ 4 := by simpa using hs'
        omega
      interval_cases a
      decide
    · have : a + 4 ≤ 4 := by simpa using hs'
      exfalso
      omega
    · have : a + 3 ≤ 4 := by simpa using hs'
      exfalso
      omega
    · have : a + 4 ≤ 4 := by simpa using hs'
      exfalso
      omega

theorem cycleType_cases (σ : Equiv.Perm (Fin 4)) :
    σ.cycleType = 0 ∨ σ.cycleType = {2} ∨ σ.cycleType = {2, 2} ∨ σ.cycleType = {3} ∨
      σ.cycleType = {4} := by
  have hs : σ.cycleType.sum ≤ 4 := by
    have := σ.sum_cycleType_le
    simpa using this
  exact multiset_cases _ (fun k hk => Equiv.Perm.two_le_of_mem_cycleType hk) hs

/-! Representatives of the five classes. -/

def r2 : Equiv.Perm (Fin 4) := Equiv.swap 0 1
def r3 : Equiv.Perm (Fin 4) := Equiv.swap 0 1 * Equiv.swap 2 3
def r4 : Equiv.Perm (Fin 4) := Fin.cycleRange 2
def r6 : Equiv.Perm (Fin 4) := Fin.cycleRange 3

theorem ct1 : (1 : Equiv.Perm (Fin 4)).cycleType = 0 := Equiv.Perm.cycleType_one

theorem ct2 : r2.cycleType = {2} := Equiv.Perm.isSwap_iff_cycleType.mp ⟨0, 1, by decide, rfl⟩

theorem ct3 : r3.cycleType = {2, 2} := Equiv.Perm.cycleType_swap_mul_swap_of_nodup (by decide)

theorem ct4 : r4.cycleType = {3} := by
  rw [r4, Fin.cycleType_cycleRange (i := (2 : Fin 4)) (by decide)]
  rfl

theorem ct6 : r6.cycleType = {4} := by
  rw [r6, Fin.cycleType_cycleRange (i := (3 : Fin 4)) (by decide)]
  rfl

/-- A numerical key that separates the five cycle types. -/
def key (m : Multiset ℕ) : ℕ := 3 * m.sum + Multiset.card m

/-- The value of the class function on a cycle type. -/
noncomputable def Phi (n : ℕ) (m : Multiset ℕ) : ℕ :=
  if key m = 0 then F n 1 else if key m = 7 then F n r2 else if key m = 14 then F n r3
  else if key m = 10 then F n r4 else F n r6

theorem Phi0 : Phi n 0 = F n 1 := by simp [Phi, key]
theorem Phi2 : Phi n {2} = F n r2 := by simp [Phi, key]
theorem Phi22 : Phi n {2, 2} = F n r3 := by simp [Phi, key]
theorem Phi3 : Phi n {3} = F n r4 := by simp [Phi, key]
theorem Phi4 : Phi n {4} = F n r6 := by simp [Phi, key]

theorem F_eq_Phi (σ : Equiv.Perm (Fin 4)) : F n σ = Phi n σ.cycleType := by
  rcases cycleType_cases σ with h | h | h | h | h
  · rw [h, F_of_cycleType (h.trans ct1.symm), Phi0]
  · rw [h, F_of_cycleType (h.trans ct2.symm), Phi2]
  · rw [h, F_of_cycleType (h.trans ct3.symm), Phi22]
  · rw [h, F_of_cycleType (h.trans ct4.symm), Phi3]
  · rw [h, F_of_cycleType (h.trans ct6.symm), Phi4]

/-- The five cycle types. -/
def Types : Finset (Multiset ℕ) := {0, {2}, {2, 2}, {3}, {4}}

theorem cycleType_mem (σ : Equiv.Perm (Fin 4)) : σ.cycleType ∈ Types := by
  rcases cycleType_cases σ with h | h | h | h | h <;> rw [h] <;> decide

theorem sum_Types (f : Multiset ℕ → ℕ) :
    ∑ m ∈ Types, f m = f 0 + f {2} + f {2, 2} + f {3} + f {4} := by
  rw [Types, Finset.sum_insert, Finset.sum_insert, Finset.sum_insert, Finset.sum_insert,
    Finset.sum_singleton]
  · ring
  all_goals decide

theorem classCard (m : Multiset ℕ) :
    (Finset.univ.filter fun σ : Equiv.Perm (Fin 4) => σ.cycleType = m).card =
      if m.sum ≤ 4 ∧ ∀ a ∈ m, 2 ≤ a then
        Nat.factorial 4 / (Nat.factorial (4 - m.sum) * m.prod *
          (∏ k ∈ m.toFinset, Nat.factorial (m.count k)))
      else 0 := by
  have := Equiv.Perm.card_of_cycleType (α := Fin 4) m
  rw [Fintype.card_fin] at this
  exact this

theorem classCard0 :
    (Finset.univ.filter fun σ : Equiv.Perm (Fin 4) => σ.cycleType = 0).card = 1 := by
  rw [classCard]; decide
theorem classCard2 :
    (Finset.univ.filter fun σ : Equiv.Perm (Fin 4) => σ.cycleType = {2}).card = 6 := by
  rw [classCard]; decide
theorem classCard22 :
    (Finset.univ.filter fun σ : Equiv.Perm (Fin 4) => σ.cycleType = {2, 2}).card = 3 := by
  rw [classCard]; decide
theorem classCard3 :
    (Finset.univ.filter fun σ : Equiv.Perm (Fin 4) => σ.cycleType = {3}).card = 8 := by
  rw [classCard]; decide
theorem classCard4 :
    (Finset.univ.filter fun σ : Equiv.Perm (Fin 4) => σ.cycleType = {4}).card = 6 := by
  rw [classCard]; decide

theorem sum_F (n : ℕ) :
    ∑ σ : Equiv.Perm (Fin 4), F n σ =
      F n 1 + 6 * F n r2 + 3 * F n r3 + 8 * F n r4 + 6 * F n r6 := by
  have h1 : ∑ σ : Equiv.Perm (Fin 4), F n σ = ∑ σ : Equiv.Perm (Fin 4), Phi n σ.cycleType :=
    Finset.sum_congr rfl (fun σ _ => F_eq_Phi σ)
  have h2 : ∑ m ∈ Types, ∑ σ ∈ Finset.univ.filter (fun σ : Equiv.Perm (Fin 4) =>
      σ.cycleType = m), Phi n σ.cycleType = ∑ σ : Equiv.Perm (Fin 4), Phi n σ.cycleType :=
    Finset.sum_fiberwise_of_maps_to (fun σ _ => cycleType_mem σ) _
  have h3 : ∀ m ∈ Types, ∑ σ ∈ Finset.univ.filter (fun σ : Equiv.Perm (Fin 4) =>
      σ.cycleType = m), Phi n σ.cycleType =
      (Finset.univ.filter fun σ : Equiv.Perm (Fin 4) => σ.cycleType = m).card * Phi n m := by
    intro m _
    have hc : ∀ σ ∈ Finset.univ.filter (fun σ : Equiv.Perm (Fin 4) => σ.cycleType = m),
        Phi n σ.cycleType = Phi n m := fun σ hσ => by rw [(Finset.mem_filter.mp hσ).2]
    rw [Finset.sum_congr rfl hc, Finset.sum_const, smul_eq_mul]
  rw [h1, ← h2, Finset.sum_congr rfl h3, sum_Types, classCard0, classCard2, classCard22,
    classCard3, classCard4, Phi0, Phi2, Phi22, Phi3, Phi4]
  ring

end A333897P

/- Counting lemmas, the fixed-point test, and the values of the representatives. -/

namespace A333897P


variable {n : ℕ}

/-! Counting tools. -/

theorem card_le (K : ℕ) : Nat.card {x : ℕ // x ≤ K} = K + 1 := by
  have e : {x : ℕ // x ≤ K} ≃ Fin (K + 1) :=
    { toFun := fun x => ⟨x.1, Nat.lt_succ_of_le x.2⟩
      invFun := fun x => ⟨x.1, Nat.le_of_lt_succ x.2⟩
      left_inv := fun x => rfl
      right_inv := fun x => rfl }
  rw [Nat.card_congr e, Nat.card_fin]

theorem finite_bdd (P : ℕ → Prop) (K : ℕ) (h : ∀ b, P b → b ≤ K) : Finite {b : ℕ // P b} :=
  Finite.of_injective
    (fun b : {b : ℕ // P b} => (⟨b.1, Nat.lt_succ_of_le (h b.1 b.2)⟩ : Fin (K + 1)))
    (fun a b hab => Subtype.ext (congrArg Fin.val hab))

theorem finite_bdd2 (P : ℕ × ℕ → Prop) (K : ℕ) (h : ∀ q, P q → q.1 ≤ K ∧ q.2 ≤ K) :
    Finite {q : ℕ × ℕ // P q} :=
  Finite.of_injective
    (fun q : {q : ℕ × ℕ // P q} =>
      ((⟨q.1.1, Nat.lt_succ_of_le (h q.1 q.2).1⟩ : Fin (K + 1)),
        (⟨q.1.2, Nat.lt_succ_of_le (h q.1 q.2).2⟩ : Fin (K + 1))))
    (fun a b hab => by
      have h1 := congrArg (fun z => (Prod.fst z).val) hab
      have h2 := congrArg (fun z => (Prod.snd z).val) hab
      exact Subtype.ext (Prod.ext h1 h2))

theorem finite_bdd4 (P : (ℕ × ℕ) × (ℕ × ℕ) → Prop) (K : ℕ)
    (h : ∀ q, P q → q.1.1 ≤ K ∧ q.1.2 ≤ K ∧ q.2.1 ≤ K ∧ q.2.2 ≤ K) :
    Finite {q : (ℕ × ℕ) × (ℕ × ℕ) // P q} :=
  Finite.of_injective
    (fun q : {q : (ℕ × ℕ) × (ℕ × ℕ) // P q} =>
      ((⟨q.1.1.1, Nat.lt_succ_of_le (h q.1 q.2).1⟩ : Fin (K + 1)),
        (⟨q.1.1.2, Nat.lt_succ_of_le (h q.1 q.2).2.1⟩ : Fin (K + 1)),
        (⟨q.1.2.1, Nat.lt_succ_of_le (h q.1 q.2).2.2.1⟩ : Fin (K + 1)),
        (⟨q.1.2.2, Nat.lt_succ_of_le (h q.1 q.2).2.2.2⟩ : Fin (K + 1))))
    (fun a b hab => by
      have h1 := congrArg (fun z => z.1.val) hab
      have h2 := congrArg (fun z => z.2.1.val) hab
      have h3 := congrArg (fun z => z.2.2.1.val) hab
      have h4 := congrArg (fun z => z.2.2.2.val) hab
      exact Subtype.ext (Prod.ext (Prod.ext h1 h2) (Prod.ext h3 h4)))

/-- Counting pairs by their first coordinate. -/
theorem card_fiber {β : Type} (P : ℕ → β → Prop) (N : ℕ) (hN : ∀ x b, P x b → x < N)
    (hfin : ∀ x, Finite {b // P x b}) :
    Nat.card {p : ℕ × β // P p.1 p.2} = ∑ x ∈ Finset.range N, Nat.card {b // P x b} := by
  have e : {p : ℕ × β // P p.1 p.2} ≃ Σ x : Fin N, {b // P x.1 b} :=
    { toFun := fun p => ⟨⟨p.1.1, hN _ _ p.2⟩, ⟨p.1.2, p.2⟩⟩
      invFun := fun q => ⟨(q.1.1, q.2.1), q.2.2⟩
      left_inv := fun p => rfl
      right_inv := fun q => rfl }
  haveI : ∀ x : Fin N, Finite {b // P x.1 b} := fun x => hfin x.1
  rw [Nat.card_congr e, Nat.card_sigma]
  exact Fin.sum_univ_eq_sum_range (fun x => Nat.card {b // P x b}) N

theorem card_add_le (x m : ℕ) (h : x ≤ m) : Nat.card {b : ℕ // x + b ≤ m} = m - x + 1 := by
  rw [← card_le (m - x)]
  exact Nat.card_congr (Equiv.subtypeEquivRight (fun b => by omega))

/-- The number of pairs with sum at most `m`. -/
def PairLe (m : ℕ) (x b : ℕ) : Prop := x + b ≤ m

theorem card_pairs_le (m : ℕ) :
    (Nat.card {q : ℕ × ℕ // PairLe m q.1 q.2} : ℚ) = ((m : ℚ) + 1) * ((m : ℚ) + 2) / 2 := by
  rw [card_fiber (PairLe m) (m + 1) (fun x b h => by unfold PairLe at h; omega)
    (fun x => finite_bdd _ m (fun b h => by unfold PairLe at h; omega))]
  have hx : ∀ x ∈ Finset.range (m + 1),
      ((Nat.card {b // PairLe m x b} : ℕ) : ℚ) = (m : ℚ) - x + 1 := by
    intro x hx
    have hxm : x ≤ m := Nat.le_of_lt_succ (Finset.mem_range.mp hx)
    have : Nat.card {b // PairLe m x b} = m - x + 1 := card_add_le x m hxm
    rw [this]
    push_cast [hxm]
    ring
  rw [Nat.cast_sum, Finset.sum_congr rfl hx]
  have key : ∀ K : ℕ, ∑ x ∈ Finset.range K, ((m : ℚ) - x + 1) =
      (K : ℚ) * (m + 1) - (K : ℚ) * ((K : ℚ) - 1) / 2 := by
    intro K
    induction K with
    | zero => simp
    | succ K ih =>
      rw [Finset.sum_range_succ, ih]
      push_cast
      ring
  rw [key]
  push_cast
  ring

theorem finite_bdd3 (P : ℕ × (ℕ × ℕ) → Prop) (K : ℕ)
    (h : ∀ q, P q → q.1 ≤ K ∧ q.2.1 ≤ K ∧ q.2.2 ≤ K) :
    Finite {q : ℕ × (ℕ × ℕ) // P q} :=
  Finite.of_injective
    (fun q : {q : ℕ × (ℕ × ℕ) // P q} =>
      ((⟨q.1.1, Nat.lt_succ_of_le (h q.1 q.2).1⟩ : Fin (K + 1)),
        (⟨q.1.2.1, Nat.lt_succ_of_le (h q.1 q.2).2.1⟩ : Fin (K + 1)),
        (⟨q.1.2.2, Nat.lt_succ_of_le (h q.1 q.2).2.2⟩ : Fin (K + 1))))
    (fun a b hab => by
      have h1 := congrArg (fun z => z.1.val) hab
      have h2 := congrArg (fun z => z.2.1.val) hab
      have h3 := congrArg (fun z => z.2.2.val) hab
      exact Subtype.ext (Prod.ext h1 (Prod.ext h2 h3)))

/-- Splitting a finite set by a predicate. -/
theorem card_split {α : Type} (P Q : α → Prop) (hfin : Finite {x // P x}) :
    Nat.card {x // P x} = Nat.card {x // P x ∧ Q x} + Nat.card {x // P x ∧ ¬ Q x} := by
  classical
  haveI := hfin
  rw [← Nat.card_congr (Equiv.subtypeSubtypeEquivSubtypeInter P Q),
    ← Nat.card_congr (Equiv.subtypeSubtypeEquivSubtypeInter P (fun x => ¬ Q x)), ← Nat.card_sum]
  exact Nat.card_congr (Equiv.sumCompl (fun y : {x // P x} => Q y.1)).symm

/-- A sum of an affine function over a range. -/
theorem sum_lin (c d : ℚ) (K : ℕ) :
    ∑ x ∈ Finset.range K, (c - d * x) = (K : ℚ) * c - d * (K : ℚ) * ((K : ℚ) - 1) / 2 := by
  induction K with
  | zero => simp
  | succ K ih =>
    rw [Finset.sum_range_succ, ih]
    push_cast
    ring

theorem sum_pairs (h : ℕ → ℚ) (m : ℕ) :
    ∑ k ∈ Finset.range (2 * m), h k = ∑ u ∈ Finset.range m, (h (2 * u) + h (2 * u + 1)) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [show 2 * (m + 1) = 2 * m + 1 + 1 by ring, Finset.sum_range_succ, Finset.sum_range_succ,
      ih, Finset.sum_range_succ]
    ring

/-! The fixed-point test. -/

theorem mem_fixedBy_iff (ρ : Equiv.Perm (Fin 4)) (G : Graph4 n) :
    G ∈ MulAction.fixedBy (Graph4 n) ρ ↔ ∀ i j, G.mult (ρ i) (ρ j) = G.mult i j := by
  rw [MulAction.mem_fixedBy]
  constructor
  · intro h i j
    have := congrArg (fun H : Graph4 n => H.mult (ρ i) (ρ j)) h
    simp only [smul_mult, pinv_apply] at this
    exact this.symm
  · intro h
    apply G4ext
    funext i j
    rw [smul_mult]
    have := h (ρ⁻¹ i) (ρ⁻¹ j)
    rw [papply_inv, papply_inv] at this
    exact this.symm

/-! Values of the representatives. -/

theorem r2_eq : (⇑r2 : Fin 4 → Fin 4) = ![1, 0, 2, 3] := by
  funext x
  fin_cases x <;> first | rfl | decide

theorem r3_eq : (⇑r3 : Fin 4 → Fin 4) = ![1, 0, 3, 2] := by
  funext x
  fin_cases x <;> first | rfl | decide

theorem r4_eq : (⇑r4 : Fin 4 → Fin 4) = ![1, 2, 0, 3] := by
  funext x
  fin_cases x
  · exact (Fin.cycleRange_of_lt (by decide)).trans rfl
  · exact (Fin.cycleRange_of_lt (by decide)).trans rfl
  · exact (Fin.cycleRange_self _).trans rfl
  · exact (Fin.cycleRange_of_gt (by decide)).trans rfl

theorem r6_eq : (⇑r6 : Fin 4 → Fin 4) = ![1, 2, 3, 0] := by
  funext x
  fin_cases x
  · exact (Fin.cycleRange_of_lt (by decide)).trans rfl
  · exact (Fin.cycleRange_of_lt (by decide)).trans rfl
  · exact (Fin.cycleRange_of_lt (by decide)).trans rfl
  · exact (Fin.cycleRange_self _).trans rfl

end A333897P

/- Fixed counts of the four classes other than the identity. -/

namespace A333897P


variable {n : ℕ}

/-- The triangular number `(k+1)(k+2)/2`, as a rational. -/
def Tq (k : ℕ) : ℚ := ((k : ℚ) + 1) * ((k : ℚ) + 2) / 2

/-- The same polynomial at a rational argument. -/
def Tr (t : ℚ) : ℚ := (t + 1) * (t + 2) / 2

theorem card_pairs_le' (m : ℕ) : (Nat.card {q : ℕ × ℕ // PairLe m q.1 q.2} : ℚ) = Tq m :=
  card_pairs_le m

theorem card_le_sub (n x : ℕ) (P : ℕ → Prop) (h : ∀ c, P c ↔ c ≤ n - x) :
    Nat.card {c // P c} = n - x + 1 := by
  rw [← card_le (n - x)]
  exact Nat.card_congr (Equiv.subtypeEquivRight h)

/-! The 4-cycle (0123): cycle edges `a`, diagonals `c`, every degree `2a + c`. -/

def P6 (n a c : ℕ) : Prop := 2 * a + c ≤ n

def fix6Equiv (n : ℕ) : MulAction.fixedBy (Graph4 n) r6 ≃ {p : ℕ × ℕ // P6 n p.1 p.2} where
  toFun G := ⟨(G.1.mult 0 1, G.1.mult 0 2), by
    have hf := (mem_fixedBy_iff r6 G.1).mp G.2
    rw [r6_eq] at hf
    have f1 : G.1.mult 1 2 = G.1.mult 0 1 := hf 0 1
    have f2 : G.1.mult 2 3 = G.1.mult 1 2 := hf 1 2
    have f3 : G.1.mult 3 0 = G.1.mult 2 3 := hf 2 3
    obtain ⟨s10, s20, s21, s30, s31, s32⟩ := lower G.1
    obtain ⟨d0, d1, d2, d3⟩ := deg G.1
    show 2 * G.1.mult 0 1 + G.1.mult 0 2 ≤ n
    omega⟩
  invFun p := ⟨mkG p.1.1 p.1.2 p.1.1 p.1.1 p.1.2 p.1.1
      (by have h := p.2; unfold P6 at h; omega) (by have h := p.2; unfold P6 at h; omega)
      (by have h := p.2; unfold P6 at h; omega) (by have h := p.2; unfold P6 at h; omega), by
    rw [mem_fixedBy_iff, r6_eq]
    intro i j
    fin_cases i <;> fin_cases j <;> rfl⟩
  left_inv G := by
    apply Subtype.ext
    apply G4ext
    have hf := (mem_fixedBy_iff r6 G.1).mp G.2
    rw [r6_eq] at hf
    have f1 : G.1.mult 1 2 = G.1.mult 0 1 := hf 0 1
    have f2 : G.1.mult 2 3 = G.1.mult 1 2 := hf 1 2
    have f3 : G.1.mult 3 0 = G.1.mult 2 3 := hf 2 3
    have f4 : G.1.mult 1 3 = G.1.mult 0 2 := hf 0 2
    obtain ⟨s10, s20, s21, s30, s31, s32⟩ := lower G.1
    show mk6 _ _ _ _ _ _ = G.1.mult
    try dsimp only
    conv_rhs => rw [eq_mk6 G.1]
    congr 1 <;> omega
  right_inv p := rfl

theorem F6_closed (n : ℕ) : (F n r6 : ℚ) =
    ((n / 2 + 1 : ℕ) : ℚ) * ((n : ℚ) + 1) -
      2 * ((n / 2 + 1 : ℕ) : ℚ) * (((n / 2 + 1 : ℕ) : ℚ) - 1) / 2 := by
  unfold F
  rw [Nat.card_congr (fix6Equiv n)]
  rw [card_fiber (P6 n) (n / 2 + 1) (fun a c h => by unfold P6 at h; omega)
    (fun a => finite_bdd _ n (fun c h => by unfold P6 at h; omega))]
  rw [Nat.cast_sum]
  have hx : ∀ a ∈ Finset.range (n / 2 + 1),
      ((Nat.card {c // P6 n a c} : ℕ) : ℚ) = ((n : ℚ) + 1) - 2 * (a : ℚ) := by
    intro a ha
    have ha' : 2 * a ≤ n := by have := Finset.mem_range.mp ha; omega
    rw [card_le_sub n (2 * a) _ (fun c => by unfold P6; omega)]
    push_cast [ha']
    ring
  rw [Finset.sum_congr rfl hx, sum_lin]

/-! The 3-cycle (012): triangle edges `a`, spokes `b`. -/

def P4 (n b a : ℕ) : Prop := 3 * b ≤ n ∧ 2 * a + b ≤ n

def fix4Equiv (n : ℕ) : MulAction.fixedBy (Graph4 n) r4 ≃ {p : ℕ × ℕ // P4 n p.1 p.2} where
  toFun G := ⟨(G.1.mult 0 3, G.1.mult 0 1), by
    have hf := (mem_fixedBy_iff r4 G.1).mp G.2
    rw [r4_eq] at hf
    have f1 : G.1.mult 1 2 = G.1.mult 0 1 := hf 0 1
    have f2 : G.1.mult 2 0 = G.1.mult 1 2 := hf 1 2
    have f3 : G.1.mult 1 3 = G.1.mult 0 3 := hf 0 3
    have f4 : G.1.mult 2 3 = G.1.mult 1 3 := hf 1 3
    obtain ⟨s10, s20, s21, s30, s31, s32⟩ := lower G.1
    obtain ⟨d0, d1, d2, d3⟩ := deg G.1
    show 3 * G.1.mult 0 3 ≤ n ∧ 2 * G.1.mult 0 1 + G.1.mult 0 3 ≤ n
    exact ⟨by omega, by omega⟩⟩
  invFun p := ⟨mkG p.1.2 p.1.2 p.1.1 p.1.2 p.1.1 p.1.1
      (by have h := p.2; unfold P4 at h; omega) (by have h := p.2; unfold P4 at h; omega)
      (by have h := p.2; unfold P4 at h; omega) (by have h := p.2; unfold P4 at h; omega), by
    rw [mem_fixedBy_iff, r4_eq]
    intro i j
    fin_cases i <;> fin_cases j <;> rfl⟩
  left_inv G := by
    apply Subtype.ext
    apply G4ext
    have hf := (mem_fixedBy_iff r4 G.1).mp G.2
    rw [r4_eq] at hf
    have f1 : G.1.mult 1 2 = G.1.mult 0 1 := hf 0 1
    have f2 : G.1.mult 2 0 = G.1.mult 1 2 := hf 1 2
    have f3 : G.1.mult 1 3 = G.1.mult 0 3 := hf 0 3
    have f4 : G.1.mult 2 3 = G.1.mult 1 3 := hf 1 3
    obtain ⟨s10, s20, s21, s30, s31, s32⟩ := lower G.1
    show mk6 _ _ _ _ _ _ = G.1.mult
    try dsimp only
    conv_rhs => rw [eq_mk6 G.1]
    congr 1 <;> omega
  right_inv p := rfl

theorem F4_sum (n : ℕ) :
    F n r4 = ∑ b ∈ Finset.range (n / 3 + 1), ((n - b) / 2 + 1) := by
  unfold F
  rw [Nat.card_congr (fix4Equiv n)]
  rw [card_fiber (P4 n) (n / 3 + 1) (fun b a h => by unfold P4 at h; omega)
    (fun b => finite_bdd _ n (fun a h => by unfold P4 at h; omega))]
  apply Finset.sum_congr rfl
  intro b hb
  have hb' : 3 * b ≤ n := by have := Finset.mem_range.mp hb; omega
  rw [← card_le ((n - b) / 2)]
  exact Nat.card_congr (Equiv.subtypeEquivRight (fun a => by
    unfold P4
    constructor
    · intro h
      omega
    · intro h
      exact ⟨hb', by omega⟩))

/-- The 3-cycle count at `n = 6k + r`. -/
def C4 (k r : ℕ) : ℚ :=
  5 * (k : ℚ) ^ 2 + ((r : ℚ) + 4) * k + ((r / 2 : ℕ) : ℚ) + 1 +
    (if 3 ≤ r then 2 * (k : ℚ) + (((r - 1) / 2 : ℕ) : ℚ) + 1 else 0)

theorem F4_res (k r : ℕ) (hr : r < 6) : (F (6 * k + r) r4 : ℚ) = C4 k r := by
  rw [F4_sum, Nat.cast_sum, show (6 * k + r) / 3 + 1 = 2 * k + (r / 3 + 1) by omega,
    Finset.sum_range_add, sum_pairs]
  have hpair : ∀ u ∈ Finset.range k,
      ((((6 * k + r - 2 * u) / 2 + 1 : ℕ)) : ℚ) + ((((6 * k + r - (2 * u + 1)) / 2 + 1 : ℕ)) : ℚ) =
        ((6 * k + r + 1 : ℕ) : ℚ) - 2 * (u : ℚ) := by
    intro u hu
    have hu' : u < k := Finset.mem_range.mp hu
    have e : (6 * k + r - 2 * u) / 2 + 1 + ((6 * k + r - (2 * u + 1)) / 2 + 1) + 2 * u =
        6 * k + r + 1 := by omega
    have e' := congrArg (fun z : ℕ => (z : ℚ)) e
    push_cast at e' ⊢
    linarith
  rw [Finset.sum_congr rfl hpair, sum_lin]
  unfold C4
  by_cases h3 : 3 ≤ r
  · rw [show r / 3 + 1 = 2 by omega, Finset.sum_range_succ, Finset.sum_range_one, if_pos h3]
    have e1 : (6 * k + r - (2 * k + 0)) / 2 + 1 = 2 * k + r / 2 + 1 := by omega
    have e2 : (6 * k + r - (2 * k + 1)) / 2 + 1 = 2 * k + (r - 1) / 2 + 1 := by omega
    rw [e1, e2]
    push_cast
    ring
  · rw [show r / 3 + 1 = 1 by omega, Finset.sum_range_one, if_neg h3]
    have e1 : (6 * k + r - (2 * k + 0)) / 2 + 1 = 2 * k + r / 2 + 1 := by omega
    rw [e1]
    push_cast
    ring

/-! The double transposition (01)(23): edges 01 = z, 23 = y, 02 = 13 = p, 03 = 12 = s - p. -/

def P3 (n s : ℕ) (t : ℕ × (ℕ × ℕ)) : Prop := t.1 ≤ s ∧ t.2.1 + s ≤ n ∧ t.2.2 + s ≤ n

def fix3Equiv (n : ℕ) :
    MulAction.fixedBy (Graph4 n) r3 ≃ {w : ℕ × (ℕ × (ℕ × ℕ)) // P3 n w.1 w.2} where
  toFun G := ⟨(G.1.mult 0 2 + G.1.mult 0 3, (G.1.mult 0 2, (G.1.mult 0 1, G.1.mult 2 3))), by
    have hf := (mem_fixedBy_iff r3 G.1).mp G.2
    rw [r3_eq] at hf
    have f1 : G.1.mult 1 3 = G.1.mult 0 2 := hf 0 2
    have f2 : G.1.mult 1 2 = G.1.mult 0 3 := hf 0 3
    obtain ⟨d0, d1, d2, d3⟩ := deg G.1
    show G.1.mult 0 2 ≤ G.1.mult 0 2 + G.1.mult 0 3 ∧
      G.1.mult 0 1 + (G.1.mult 0 2 + G.1.mult 0 3) ≤ n ∧
      G.1.mult 2 3 + (G.1.mult 0 2 + G.1.mult 0 3) ≤ n
    exact ⟨by omega, by omega, by omega⟩⟩
  invFun w := ⟨mkG w.1.2.2.1 w.1.2.1 (w.1.1 - w.1.2.1) (w.1.1 - w.1.2.1) w.1.2.1 w.1.2.2.2
      (by have h := w.2; unfold P3 at h; omega) (by have h := w.2; unfold P3 at h; omega)
      (by have h := w.2; unfold P3 at h; omega) (by have h := w.2; unfold P3 at h; omega), by
    rw [mem_fixedBy_iff, r3_eq]
    intro i j
    fin_cases i <;> fin_cases j <;> rfl⟩
  left_inv G := by
    apply Subtype.ext
    apply G4ext
    have hf := (mem_fixedBy_iff r3 G.1).mp G.2
    rw [r3_eq] at hf
    have f1 : G.1.mult 1 3 = G.1.mult 0 2 := hf 0 2
    have f2 : G.1.mult 1 2 = G.1.mult 0 3 := hf 0 3
    show mk6 _ _ _ _ _ _ = G.1.mult
    try dsimp only
    conv_rhs => rw [eq_mk6 G.1]
    congr 1 <;> omega
  right_inv w := by
    have h := w.2
    unfold P3 at h
    apply Subtype.ext
    refine Prod.ext ?_ rfl
    show w.1.2.1 + (w.1.1 - w.1.2.1) = w.1.1
    omega

/-- The closed form of the sum of `(s+1)(N-s+1)^2` over `s < K`. -/
def Wq (N K : ℚ) : ℚ :=
  4 / 3 * K + 1 / 4 * K ^ 2 - 5 / 6 * K ^ 3 + 1 / 4 * K ^ 4 + 5 / 3 * N * K + N * K ^ 2 -
    2 / 3 * N * K ^ 3 + 1 / 2 * N ^ 2 * K + 1 / 2 * N ^ 2 * K ^ 2

theorem sumW (N : ℚ) (K : ℕ) :
    ∑ s ∈ Finset.range K, ((s : ℚ) + 1) * (N - s + 1) ^ 2 = Wq N K := by
  induction K with
  | zero =>
    simp only [Finset.sum_range_zero, Wq, Nat.cast_zero]
    ring
  | succ K ih =>
    rw [Finset.sum_range_succ, ih]
    unfold Wq
    push_cast
    ring

theorem F3_closed (n : ℕ) : (F n r3 : ℚ) = Wq n (n + 1) := by
  unfold F
  rw [Nat.card_congr (fix3Equiv n)]
  rw [card_fiber (P3 n) (n + 1) (fun s t h => by unfold P3 at h; omega)
    (fun s => finite_bdd3 _ n (fun t h => by unfold P3 at h; exact ⟨by omega, by omega, by omega⟩))]
  rw [Nat.cast_sum]
  have hx : ∀ s ∈ Finset.range (n + 1),
      ((Nat.card {t // P3 n s t} : ℕ) : ℚ) = ((s : ℚ) + 1) * ((n : ℚ) - s + 1) ^ 2 := by
    intro s hs
    have hs' : s ≤ n := Nat.le_of_lt_succ (Finset.mem_range.mp hs)
    have e : {t : ℕ × (ℕ × ℕ) // P3 n s t} ≃
        {p : ℕ // p ≤ s} × ({z : ℕ // z ≤ n - s} × {y : ℕ // y ≤ n - s}) :=
      { toFun := fun t => (⟨t.1.1, by have h := t.2; unfold P3 at h; omega⟩,
          (⟨t.1.2.1, by have h := t.2; unfold P3 at h; omega⟩,
            ⟨t.1.2.2, by have h := t.2; unfold P3 at h; omega⟩))
        invFun := fun q => ⟨(q.1.1, (q.2.1.1, q.2.2.1)), by
          have h1 := q.1.2
          have h2 := q.2.1.2
          have h3 := q.2.2.2
          show q.1.1 ≤ s ∧ q.2.1.1 + s ≤ n ∧ q.2.2.1 + s ≤ n
          exact ⟨h1, by omega, by omega⟩⟩
        left_inv := fun t => rfl
        right_inv := fun q => rfl }
    rw [Nat.card_congr e, Nat.card_prod, Nat.card_prod, card_le, card_le]
    push_cast [hs']
    ring
  rw [Finset.sum_congr rfl hx, sumW]
  push_cast
  try ring_nf

/-! The transposition (01): edges 01 = z, 23 = y, 02 = 12 = p, 03 = 13 = q. -/

def P2a (n y : ℕ) (t : ℕ × (ℕ × ℕ)) : Prop :=
  2 * t.1 + y ≤ n ∧ 2 * t.2.1 + y ≤ n ∧ t.2.2 + t.1 + t.2.1 ≤ n

def P2b (n y p : ℕ) (u : ℕ × ℕ) : Prop := 2 * p + y ≤ n ∧ 2 * u.1 + y ≤ n ∧ u.2 + p + u.1 ≤ n

def P2c (n y p q z : ℕ) : Prop := 2 * p + y ≤ n ∧ 2 * q + y ≤ n ∧ z + p + q ≤ n

def fix2Equiv (n : ℕ) :
    MulAction.fixedBy (Graph4 n) r2 ≃ {w : ℕ × (ℕ × (ℕ × ℕ)) // P2a n w.1 w.2} where
  toFun G := ⟨(G.1.mult 2 3, (G.1.mult 0 2, (G.1.mult 0 3, G.1.mult 0 1))), by
    have hf := (mem_fixedBy_iff r2 G.1).mp G.2
    rw [r2_eq] at hf
    have f1 : G.1.mult 1 2 = G.1.mult 0 2 := hf 0 2
    have f2 : G.1.mult 1 3 = G.1.mult 0 3 := hf 0 3
    obtain ⟨d0, d1, d2, d3⟩ := deg G.1
    show 2 * G.1.mult 0 2 + G.1.mult 2 3 ≤ n ∧ 2 * G.1.mult 0 3 + G.1.mult 2 3 ≤ n ∧
      G.1.mult 0 1 + G.1.mult 0 2 + G.1.mult 0 3 ≤ n
    exact ⟨by omega, by omega, by omega⟩⟩
  invFun w := ⟨mkG w.1.2.2.2 w.1.2.1 w.1.2.2.1 w.1.2.1 w.1.2.2.1 w.1.1
      (by have h := w.2; unfold P2a at h; omega) (by have h := w.2; unfold P2a at h; omega)
      (by have h := w.2; unfold P2a at h; omega) (by have h := w.2; unfold P2a at h; omega), by
    rw [mem_fixedBy_iff, r2_eq]
    intro i j
    fin_cases i <;> fin_cases j <;> rfl⟩
  left_inv G := by
    apply Subtype.ext
    apply G4ext
    have hf := (mem_fixedBy_iff r2 G.1).mp G.2
    rw [r2_eq] at hf
    have f1 : G.1.mult 1 2 = G.1.mult 0 2 := hf 0 2
    have f2 : G.1.mult 1 3 = G.1.mult 0 3 := hf 0 3
    show mk6 _ _ _ _ _ _ = G.1.mult
    try dsimp only
    conv_rhs => rw [eq_mk6 G.1]
    congr 1 <;> omega
  right_inv w := rfl

/-- The inner double sum, for one value `y` of the edge 23. -/
theorem card_fiber2 (n y : ℕ) (hy : y < n + 1) :
    ((Nat.card {t // P2a n y t} : ℕ) : ℚ) =
      (((n - y) / 2 + 1 : ℕ) : ℚ) ^ 2 * ((n : ℚ) + 2 - (((n - y) / 2 + 1 : ℕ) : ℚ)) := by
  have e1 : Nat.card {t // P2a n y t} = Nat.card {t : ℕ × (ℕ × ℕ) // P2b n y t.1 t.2} :=
    Nat.card_congr (Equiv.subtypeEquivRight (fun t => Iff.rfl))
  rw [e1, card_fiber (P2b n y) ((n - y) / 2 + 1) (fun p u h => by unfold P2b at h; omega)
    (fun p => finite_bdd2 _ n (fun u h => by unfold P2b at h; exact ⟨by omega, by omega⟩))]
  rw [Nat.cast_sum]
  have hp : ∀ p ∈ Finset.range ((n - y) / 2 + 1),
      ((Nat.card {u // P2b n y p u} : ℕ) : ℚ) =
        (((n - y) / 2 + 1 : ℕ) : ℚ) * ((n : ℚ) + 1 - p) -
          (((n - y) / 2 + 1 : ℕ) : ℚ) * ((((n - y) / 2 + 1 : ℕ) : ℚ) - 1) / 2 := by
    intro p hpr
    have hp' : 2 * p + y ≤ n := by have := Finset.mem_range.mp hpr; omega
    have e2 : Nat.card {u // P2b n y p u} = Nat.card {u : ℕ × ℕ // P2c n y p u.1 u.2} :=
      Nat.card_congr (Equiv.subtypeEquivRight (fun u => Iff.rfl))
    rw [e2, card_fiber (P2c n y p) ((n - y) / 2 + 1) (fun q z h => by unfold P2c at h; omega)
      (fun q => finite_bdd _ n (fun z h => by unfold P2c at h; omega))]
    rw [Nat.cast_sum]
    have hq : ∀ q ∈ Finset.range ((n - y) / 2 + 1),
        ((Nat.card {z // P2c n y p q z} : ℕ) : ℚ) = ((n : ℚ) + 1 - p) - 1 * (q : ℚ) := by
      intro q hqr
      have hq' : 2 * q + y ≤ n := by have := Finset.mem_range.mp hqr; omega
      have hpq : p + q ≤ n := by omega
      rw [card_le_sub n (p + q) _ (fun z => by unfold P2c; omega)]
      push_cast [hpq]
      ring
    rw [Finset.sum_congr rfl hq, sum_lin]
    ring
  rw [Finset.sum_congr rfl hp]
  have hp2 : ∀ p ∈ Finset.range ((n - y) / 2 + 1),
      (((n - y) / 2 + 1 : ℕ) : ℚ) * ((n : ℚ) + 1 - p) -
          (((n - y) / 2 + 1 : ℕ) : ℚ) * ((((n - y) / 2 + 1 : ℕ) : ℚ) - 1) / 2 =
        ((((n - y) / 2 + 1 : ℕ) : ℚ) * ((n : ℚ) + 1) -
          (((n - y) / 2 + 1 : ℕ) : ℚ) * ((((n - y) / 2 + 1 : ℕ) : ℚ) - 1) / 2) -
          (((n - y) / 2 + 1 : ℕ) : ℚ) * (p : ℚ) := by
    intro p _
    ring
  rw [Finset.sum_congr rfl hp2, sum_lin]
  ring

/-- The closed form of the sum of `(u+1)^2 (N-u)` over `u < K`. -/
def Vq (N K : ℚ) : ℚ :=
  1 / 6 * K + 1 / 4 * K ^ 2 - 1 / 6 * K ^ 3 - 1 / 4 * K ^ 4 + 1 / 6 * N * K + 1 / 2 * N * K ^ 2 +
    1 / 3 * N * K ^ 3

theorem sumV (N : ℚ) (K : ℕ) :
    ∑ u ∈ Finset.range K, ((u : ℚ) + 1) ^ 2 * (N - u) = Vq N K := by
  induction K with
  | zero =>
    simp only [Finset.sum_range_zero, Vq, Nat.cast_zero]
    ring
  | succ K ih =>
    rw [Finset.sum_range_succ, ih]
    unfold Vq
    push_cast
    ring

/-- The transposition count by parity. -/
def E2 (n : ℕ) : ℚ :=
  if n % 2 = 0 then
    2 * Vq ((n : ℚ) + 1) ((n / 2 : ℕ) : ℚ) +
      (((n / 2 : ℕ) : ℚ) + 1) ^ 2 * ((n : ℚ) + 1 - ((n / 2 : ℕ) : ℚ))
  else 2 * Vq ((n : ℚ) + 1) (((n / 2 : ℕ) : ℚ) + 1)

theorem F2_closed (n : ℕ) : (F n r2 : ℚ) = E2 n := by
  unfold F
  rw [Nat.card_congr (fix2Equiv n)]
  rw [card_fiber (P2a n) (n + 1) (fun y t h => by unfold P2a at h; omega)
    (fun y => finite_bdd3 _ n (fun t h => by unfold P2a at h; exact ⟨by omega, by omega, by omega⟩))]
  rw [Nat.cast_sum, Finset.sum_congr rfl (fun y hy => card_fiber2 n y (Finset.mem_range.mp hy))]
  rw [← Finset.sum_range_reflect]
  have hr : ∀ t ∈ Finset.range (n + 1),
      (((n - (n + 1 - 1 - t)) / 2 + 1 : ℕ) : ℚ) ^ 2 *
          ((n : ℚ) + 2 - (((n - (n + 1 - 1 - t)) / 2 + 1 : ℕ) : ℚ)) =
        (((t / 2 : ℕ) : ℚ) + 1) ^ 2 * ((n : ℚ) + 1 - ((t / 2 : ℕ) : ℚ)) := by
    intro t ht
    have ht' : t ≤ n := Nat.le_of_lt_succ (Finset.mem_range.mp ht)
    rw [show n - (n + 1 - 1 - t) = t by omega]
    push_cast
    ring
  rw [Finset.sum_congr rfl hr]
  unfold E2
  obtain ⟨m, hm | hm⟩ := Nat.even_or_odd' n
  · subst hm
    rw [if_pos (show 2 * m % 2 = 0 by omega), show 2 * m / 2 = m by omega, Finset.sum_range_succ,
      sum_pairs]
    have hc : ∀ u ∈ Finset.range m,
        (((2 * u / 2 : ℕ) : ℚ) + 1) ^ 2 * (((2 * m : ℕ) : ℚ) + 1 - ((2 * u / 2 : ℕ) : ℚ)) +
          ((((2 * u + 1) / 2 : ℕ) : ℚ) + 1) ^ 2 *
            (((2 * m : ℕ) : ℚ) + 1 - (((2 * u + 1) / 2 : ℕ) : ℚ)) =
        2 * (((u : ℚ) + 1) ^ 2 * ((((2 * m : ℕ) : ℚ) + 1) - u)) := by
      intro u _
      rw [show 2 * u / 2 = u by omega, show (2 * u + 1) / 2 = u by omega]
      ring
    rw [Finset.sum_congr rfl hc, ← Finset.mul_sum, sumV, show 2 * m / 2 = m by omega]
  · subst hm
    rw [if_neg (show ¬ ((2 * m + 1) % 2 = 0) by omega), show (2 * m + 1) / 2 = m by omega,
      show 2 * m + 1 + 1 = 2 * (m + 1) by ring, sum_pairs]
    have hc : ∀ u ∈ Finset.range (m + 1),
        (((2 * u / 2 : ℕ) : ℚ) + 1) ^ 2 * (((2 * m + 1 : ℕ) : ℚ) + 1 - ((2 * u / 2 : ℕ) : ℚ)) +
          ((((2 * u + 1) / 2 : ℕ) : ℚ) + 1) ^ 2 *
            (((2 * m + 1 : ℕ) : ℚ) + 1 - (((2 * u + 1) / 2 : ℕ) : ℚ)) =
        2 * (((u : ℚ) + 1) ^ 2 * ((((2 * m + 1 : ℕ) : ℚ) + 1) - u)) := by
      intro u _
      rw [show 2 * u / 2 = u by omega, show (2 * u + 1) / 2 = u by omega]
      ring
    rw [Finset.sum_congr rfl hc, ← Finset.mul_sum, sumV]
    push_cast
    try ring

end A333897P

/- The identity class. Split off the edges 01 = z and 23 = y; what remains is a 2 by 2
block of the cross edges with row sums at most n - z and column sums at most n - y. -/

namespace A333897P


variable {n : ℕ}

/-- The labeled graphs: `z` on 01, `y` on 23, the block `((p, q), (r, s))` on 02 03 12 13. -/
def PI (n z : ℕ) (t : ℕ × ((ℕ × ℕ) × (ℕ × ℕ))) : Prop :=
  z + t.2.1.1 + t.2.1.2 ≤ n ∧ z + t.2.2.1 + t.2.2.2 ≤ n ∧ t.1 + t.2.1.1 + t.2.2.1 ≤ n ∧
    t.1 + t.2.1.2 + t.2.2.2 ≤ n

def PIy (n z y : ℕ) (M : (ℕ × ℕ) × (ℕ × ℕ)) : Prop :=
  z + M.1.1 + M.1.2 ≤ n ∧ z + M.2.1 + M.2.2 ≤ n ∧ y + M.1.1 + M.2.1 ≤ n ∧ y + M.1.2 + M.2.2 ≤ n

/-- Row sums at most `A`, column sums at most `B`. -/
def NP (A B : ℕ) (M : (ℕ × ℕ) × (ℕ × ℕ)) : Prop :=
  M.1.1 + M.1.2 ≤ A ∧ M.2.1 + M.2.2 ≤ A ∧ M.1.1 + M.2.1 ≤ B ∧ M.1.2 + M.2.2 ≤ B

noncomputable def Ncard (A B : ℕ) : ℕ := Nat.card {M // NP A B M}

def eqvI (n : ℕ) : Graph4 n ≃ {w : ℕ × (ℕ × ((ℕ × ℕ) × (ℕ × ℕ))) // PI n w.1 w.2} where
  toFun G := ⟨(G.mult 0 1, (G.mult 2 3, ((G.mult 0 2, G.mult 0 3), (G.mult 1 2, G.mult 1 3)))), by
    obtain ⟨d0, d1, d2, d3⟩ := deg G
    show G.mult 0 1 + G.mult 0 2 + G.mult 0 3 ≤ n ∧ G.mult 0 1 + G.mult 1 2 + G.mult 1 3 ≤ n ∧
      G.mult 2 3 + G.mult 0 2 + G.mult 1 2 ≤ n ∧ G.mult 2 3 + G.mult 0 3 + G.mult 1 3 ≤ n
    exact ⟨by omega, by omega, by omega, by omega⟩⟩
  invFun w := mkG w.1.1 w.1.2.2.1.1 w.1.2.2.1.2 w.1.2.2.2.1 w.1.2.2.2.2 w.1.2.1
    (by have h := w.2; unfold PI at h; omega) (by have h := w.2; unfold PI at h; omega)
    (by have h := w.2; unfold PI at h; omega) (by have h := w.2; unfold PI at h; omega)
  left_inv G := by
    apply G4ext
    exact (eq_mk6 G).symm
  right_inv w := rfl

theorem finite_M (P : (ℕ × ℕ) × (ℕ × ℕ) → Prop) (K : ℕ)
    (h : ∀ M, P M → M.1.1 ≤ K ∧ M.1.2 ≤ K ∧ M.2.1 ≤ K ∧ M.2.2 ≤ K) :
    Finite {M // P M} := finite_bdd4 P K h

theorem finite_yM (n z : ℕ) : Finite {t : ℕ × ((ℕ × ℕ) × (ℕ × ℕ)) // PI n z t} := by
  refine Finite.of_injective (fun t : {t : ℕ × ((ℕ × ℕ) × (ℕ × ℕ)) // PI n z t} =>
    (((⟨t.1.1, ?_⟩ : Fin (n + 1)), (⟨t.1.2.1.1, ?_⟩ : Fin (n + 1)), (⟨t.1.2.1.2, ?_⟩ : Fin (n + 1)),
      (⟨t.1.2.2.1, ?_⟩ : Fin (n + 1)), (⟨t.1.2.2.2, ?_⟩ : Fin (n + 1))))) ?_
  · have h := t.2; unfold PI at h; omega
  · have h := t.2; unfold PI at h; omega
  · have h := t.2; unfold PI at h; omega
  · have h := t.2; unfold PI at h; omega
  · have h := t.2; unfold PI at h; omega
  · intro a b hab
    have h1 := congrArg (fun z => z.1.val) hab
    have h2 := congrArg (fun z => z.2.1.val) hab
    have h3 := congrArg (fun z => z.2.2.1.val) hab
    have h4 := congrArg (fun z => z.2.2.2.1.val) hab
    have h5 := congrArg (fun z => z.2.2.2.2.val) hab
    exact Subtype.ext (Prod.ext h1 (Prod.ext (Prod.ext h2 h3) (Prod.ext h4 h5)))

/-- A reflection of a sum over `0..n`. -/
theorem sum_reflect (f : ℕ → ℚ) (n : ℕ) :
    ∑ y ∈ Finset.range (n + 1), f (n - y) = ∑ y ∈ Finset.range (n + 1), f y := by
  rw [← Finset.sum_range_reflect f (n + 1)]
  apply Finset.sum_congr rfl
  intro y _
  congr 1
  try omega

/-- The double sum of the block counts. -/
noncomputable def Phi1 (n : ℕ) : ℚ :=
  ∑ A ∈ Finset.range (n + 1), ∑ B ∈ Finset.range (n + 1), (Ncard A B : ℚ)

theorem F1_Phi (n : ℕ) : (F n 1 : ℚ) = Phi1 n := by
  have h1 : F n 1 = Nat.card (Graph4 n) := by
    unfold F
    rw [MulAction.fixedBy_one_eq_univ, Nat.card_univ]
  rw [h1, Nat.card_congr (eqvI n)]
  rw [card_fiber (PI n) (n + 1) (fun z t h => by unfold PI at h; omega) (fun z => finite_yM n z)]
  rw [Nat.cast_sum]
  have hz : ∀ z ∈ Finset.range (n + 1), ((Nat.card {t // PI n z t} : ℕ) : ℚ) =
      ∑ B ∈ Finset.range (n + 1), (Ncard (n - z) B : ℚ) := by
    intro z hz
    have hz' : z ≤ n := Nat.le_of_lt_succ (Finset.mem_range.mp hz)
    have e1 : Nat.card {t // PI n z t} =
        Nat.card {t : ℕ × ((ℕ × ℕ) × (ℕ × ℕ)) // PIy n z t.1 t.2} :=
      Nat.card_congr (Equiv.subtypeEquivRight (fun t => Iff.rfl))
    rw [e1, card_fiber (PIy n z) (n + 1) (fun y M h => by unfold PIy at h; omega)
      (fun y => finite_M _ n (fun M h => by
        unfold PIy at h
        exact ⟨by omega, by omega, by omega, by omega⟩))]
    rw [Nat.cast_sum]
    have hy : ∀ y ∈ Finset.range (n + 1),
        ((Nat.card {M // PIy n z y M} : ℕ) : ℚ) = (Ncard (n - z) (n - y) : ℚ) := by
      intro y hy
      have hy' : y ≤ n := Nat.le_of_lt_succ (Finset.mem_range.mp hy)
      unfold Ncard
      rw [Nat.card_congr (Equiv.subtypeEquivRight (fun M => show PIy n z y M ↔ NP (n - z) (n - y) M by
        unfold PIy NP
        constructor
        · intro h
          exact ⟨by omega, by omega, by omega, by omega⟩
        · intro h
          exact ⟨by omega, by omega, by omega, by omega⟩))]
    rw [Finset.sum_congr rfl hy]
    exact sum_reflect (fun B => (Ncard (n - z) B : ℚ)) n
  rw [Finset.sum_congr rfl hz]
  exact sum_reflect (fun A => ∑ B ∈ Finset.range (n + 1), (Ncard A B : ℚ)) n

theorem Ncard_symm (A B : ℕ) : Ncard A B = Ncard B A := by
  unfold Ncard
  apply Nat.card_congr
  exact
    { toFun := fun M => ⟨((M.1.1.1, M.1.2.1), (M.1.1.2, M.1.2.2)), by
        have h := M.2
        unfold NP at h
        show M.1.1.1 + M.1.2.1 ≤ B ∧ M.1.1.2 + M.1.2.2 ≤ B ∧ M.1.1.1 + M.1.1.2 ≤ A ∧
          M.1.2.1 + M.1.2.2 ≤ A
        exact ⟨h.2.2.1, h.2.2.2, h.1, h.2.1⟩⟩
      invFun := fun M => ⟨((M.1.1.1, M.1.2.1), (M.1.1.2, M.1.2.2)), by
        have h := M.2
        unfold NP at h
        show M.1.1.1 + M.1.2.1 ≤ A ∧ M.1.1.2 + M.1.2.2 ≤ A ∧ M.1.1.1 + M.1.1.2 ≤ B ∧
          M.1.2.1 + M.1.2.2 ≤ B
        exact ⟨h.2.2.1, h.2.2.2, h.1, h.2.1⟩⟩
      left_inv := fun M => rfl
      right_inv := fun M => rfl }

/-- `C(L+4, 4)` at a rational argument. -/
def S4r (L : ℚ) : ℚ := (L + 1) * (L + 2) * (L + 3) * (L + 4) / 24

/-- The blocks whose first column overflows. -/
noncomputable def badq (A B : ℕ) : ℚ := if B + 1 ≤ 2 * A then S4r ((2 * A - B - 1 : ℕ) : ℚ) else 0

def PB (L k : ℕ) (t : ℕ × (ℕ × ℕ)) : Prop := t.1 ≤ k ∧ k + t.2.1 + t.2.2 ≤ L

/-- The closed form of the sum of `(k+1) Tr (L - k)` over `k < K`. -/
def S4sum (L K : ℚ) : ℚ :=
  13 / 12 * K + 3 / 8 * K ^ 2 - 7 / 12 * K ^ 3 + 1 / 8 * K ^ 4 + 13 / 12 * L * K +
    3 / 4 * L * K ^ 2 - 1 / 3 * L * K ^ 3 + 1 / 4 * L ^ 2 * K + 1 / 4 * L ^ 2 * K ^ 2

theorem sumS4 (L : ℚ) (K : ℕ) :
    ∑ k ∈ Finset.range K, ((k : ℚ) + 1) * Tr (L - k) = S4sum L K := by
  induction K with
  | zero =>
    simp only [Finset.sum_range_zero, S4sum, Nat.cast_zero]
    ring
  | succ K ih =>
    rw [Finset.sum_range_succ, ih]
    unfold S4sum Tr
    push_cast
    ring

theorem card_PB (L : ℕ) : (Nat.card {w : ℕ × (ℕ × (ℕ × ℕ)) // PB L w.1 w.2} : ℚ) =
    S4r (L : ℚ) := by
  rw [card_fiber (PB L) (L + 1) (fun k t h => by unfold PB at h; omega)
    (fun k => finite_bdd3 _ L (fun t h => by unfold PB at h; exact ⟨by omega, by omega, by omega⟩))]
  rw [Nat.cast_sum]
  have hk : ∀ k ∈ Finset.range (L + 1), ((Nat.card {t // PB L k t} : ℕ) : ℚ) =
      ((k : ℚ) + 1) * Tr ((L : ℚ) - k) := by
    intro k hk
    have hk' : k ≤ L := Nat.le_of_lt_succ (Finset.mem_range.mp hk)
    have e : {t : ℕ × (ℕ × ℕ) // PB L k t} ≃
        {q : ℕ // q ≤ k} × {u : ℕ × ℕ // PairLe (L - k) u.1 u.2} :=
      { toFun := fun t => (⟨t.1.1, by have h := t.2; unfold PB at h; omega⟩,
          ⟨t.1.2, by have h := t.2; unfold PB at h; unfold PairLe; omega⟩)
        invFun := fun q => ⟨(q.1.1, q.2.1), by
          have h1 := q.1.2
          have h2 := q.2.2
          unfold PairLe at h2
          show q.1.1 ≤ k ∧ k + q.2.1.1 + q.2.1.2 ≤ L
          exact ⟨h1, by omega⟩⟩
        left_inv := fun t => rfl
        right_inv := fun q => rfl }
    rw [Nat.card_congr e, Nat.card_prod, Nat.cast_mul, card_le, card_pairs_le', Tq, Tr]
    push_cast [hk']
    ring
  rw [Finset.sum_congr rfl hk, sumS4]
  unfold S4sum S4r
  push_cast
  ring

/-- Rows at most `A`. -/
def RowP (A : ℕ) (M : (ℕ × ℕ) × (ℕ × ℕ)) : Prop := M.1.1 + M.1.2 ≤ A ∧ M.2.1 + M.2.2 ≤ A

theorem card_rows (A : ℕ) : (Nat.card {M // RowP A M} : ℚ) = Tq A ^ 2 := by
  have e : {M : (ℕ × ℕ) × (ℕ × ℕ) // RowP A M} ≃
      {u : ℕ × ℕ // PairLe A u.1 u.2} × {u : ℕ × ℕ // PairLe A u.1 u.2} :=
    { toFun := fun M => (⟨M.1.1, by have h := M.2; unfold RowP at h; unfold PairLe; omega⟩,
        ⟨M.1.2, by have h := M.2; unfold RowP at h; unfold PairLe; omega⟩)
      invFun := fun q => ⟨(q.1.1, q.2.1), by
        have h1 := q.1.2
        have h2 := q.2.2
        unfold PairLe at h1 h2
        exact ⟨h1, h2⟩⟩
      left_inv := fun M => rfl
      right_inv := fun q => rfl }
  rw [Nat.card_congr e, Nat.card_prod, Nat.cast_mul, card_pairs_le']
  ring

theorem card_bad0 (A B : ℕ) (hAB : A ≤ B) :
    (Nat.card {M // RowP A M ∧ B < M.1.1 + M.2.1} : ℚ) = badq A B := by
  unfold badq
  by_cases hb : B + 1 ≤ 2 * A
  · rw [if_pos hb, ← card_PB (2 * A - B - 1)]
    congr 1
    apply Nat.card_congr
    exact
      { toFun := fun M => ⟨(A - M.1.1.1, (M.1.1.2, (M.1.2.2, A - M.1.2.1 - M.1.2.2))), by
          have h := M.2
          unfold RowP at h
          show M.1.1.2 ≤ A - M.1.1.1 ∧
            A - M.1.1.1 + M.1.2.2 + (A - M.1.2.1 - M.1.2.2) ≤ 2 * A - B - 1
          exact ⟨by omega, by omega⟩⟩
        invFun := fun w => ⟨((A - w.1.1, w.1.2.1), (A - w.1.2.2.1 - w.1.2.2.2, w.1.2.2.1)), by
          have h := w.2
          unfold PB at h
          show (A - w.1.1 + w.1.2.1 ≤ A ∧ A - w.1.2.2.1 - w.1.2.2.2 + w.1.2.2.1 ≤ A) ∧
            B < A - w.1.1 + (A - w.1.2.2.1 - w.1.2.2.2)
          exact ⟨⟨by omega, by omega⟩, by omega⟩⟩
        left_inv := fun M => by
          have h := M.2
          unfold RowP at h
          apply Subtype.ext
          refine Prod.ext (Prod.ext ?_ rfl) (Prod.ext ?_ rfl)
          · show A - (A - M.1.1.1) = M.1.1.1
            omega
          · show A - M.1.2.2 - (A - M.1.2.1 - M.1.2.2) = M.1.2.1
            omega
        right_inv := fun w => by
          have h := w.2
          unfold PB at h
          apply Subtype.ext
          refine Prod.ext ?_ (Prod.ext rfl (Prod.ext rfl ?_))
          · show A - (A - w.1.1) = w.1.1
            omega
          · show A - (A - w.1.2.2.1 - w.1.2.2.2) - w.1.2.2.1 = w.1.2.2.2
            omega }
  · rw [if_neg hb]
    haveI : IsEmpty {M : (ℕ × ℕ) × (ℕ × ℕ) // RowP A M ∧ B < M.1.1 + M.2.1} := ⟨fun M => by
      have h := M.2
      unfold RowP at h
      omega⟩
    rw [Nat.card_of_isEmpty]
    norm_num

theorem Ncard_formula (A B : ℕ) (hAB : A ≤ B) :
    (Ncard A B : ℚ) = Tq A ^ 2 - 2 * badq A B := by
  have hfin : Finite {M // RowP A M} :=
    finite_M _ A (fun M h => by unfold RowP at h; exact ⟨by omega, by omega, by omega, by omega⟩)
  have s1 := card_split (RowP A) (fun M => M.1.1 + M.2.1 ≤ B ∧ M.1.2 + M.2.2 ≤ B) hfin
  have hfin2 : Finite {M // RowP A M ∧ ¬ (M.1.1 + M.2.1 ≤ B ∧ M.1.2 + M.2.2 ≤ B)} :=
    finite_M _ A (fun M h => by unfold RowP at h; exact ⟨by omega, by omega, by omega, by omega⟩)
  have s2 := card_split (fun M => RowP A M ∧ ¬ (M.1.1 + M.2.1 ≤ B ∧ M.1.2 + M.2.2 ≤ B))
    (fun M => B < M.1.1 + M.2.1) hfin2
  have e1 : Nat.card {M // RowP A M ∧ (M.1.1 + M.2.1 ≤ B ∧ M.1.2 + M.2.2 ≤ B)} = Ncard A B := by
    unfold Ncard
    exact Nat.card_congr (Equiv.subtypeEquivRight (fun M => by
      unfold RowP NP
      constructor
      · intro h
        exact ⟨h.1.1, h.1.2, h.2.1, h.2.2⟩
      · intro h
        exact ⟨⟨h.1, h.2.1⟩, h.2.2.1, h.2.2.2⟩))
  have e2 : Nat.card {M // (RowP A M ∧ ¬ (M.1.1 + M.2.1 ≤ B ∧ M.1.2 + M.2.2 ≤ B)) ∧
      B < M.1.1 + M.2.1} = Nat.card {M // RowP A M ∧ B < M.1.1 + M.2.1} :=
    Nat.card_congr (Equiv.subtypeEquivRight (fun M => by
      constructor
      · intro h
        exact ⟨h.1.1, h.2⟩
      · intro h
        exact ⟨⟨h.1, by omega⟩, h.2⟩))
  have e3 : Nat.card {M // (RowP A M ∧ ¬ (M.1.1 + M.2.1 ≤ B ∧ M.1.2 + M.2.2 ≤ B)) ∧
      ¬ B < M.1.1 + M.2.1} = Nat.card {M // RowP A M ∧ B < M.1.1 + M.2.1} := by
    apply Nat.card_congr
    exact
      { toFun := fun M => ⟨((M.1.1.2, M.1.1.1), (M.1.2.2, M.1.2.1)), by
          have h := M.2
          unfold RowP at h
          show (M.1.1.2 + M.1.1.1 ≤ A ∧ M.1.2.2 + M.1.2.1 ≤ A) ∧ B < M.1.1.2 + M.1.2.2
          exact ⟨⟨by omega, by omega⟩, by omega⟩⟩
        invFun := fun M => ⟨((M.1.1.2, M.1.1.1), (M.1.2.2, M.1.2.1)), by
          have h := M.2
          unfold RowP at h
          show ((M.1.1.2 + M.1.1.1 ≤ A ∧ M.1.2.2 + M.1.2.1 ≤ A) ∧
            ¬ (M.1.1.2 + M.1.2.2 ≤ B ∧ M.1.1.1 + M.1.2.1 ≤ B)) ∧ ¬ B < M.1.1.2 + M.1.2.2
          exact ⟨⟨⟨by omega, by omega⟩, by omega⟩, by omega⟩⟩
        left_inv := fun M => rfl
        right_inv := fun M => rfl }
  have hr := card_rows A
  have hb := card_bad0 A B hAB
  rw [s1, e1, s2, e2, e3] at hr
  push_cast at hr
  linarith



theorem Phi1_step (n : ℕ) :
    Phi1 (n + 1) = Phi1 n + 2 * ∑ A ∈ Finset.range (n + 1), (Ncard A (n + 1) : ℚ) +
      (Ncard (n + 1) (n + 1) : ℚ) := by
  unfold Phi1
  have h1 : ∀ A, ∑ B ∈ Finset.range (n + 1 + 1), (Ncard A B : ℚ) =
      ∑ B ∈ Finset.range (n + 1), (Ncard A B : ℚ) + (Ncard A (n + 1) : ℚ) :=
    fun A => Finset.sum_range_succ _ _
  rw [Finset.sum_range_succ (fun A => ∑ B ∈ Finset.range (n + 1 + 1), (Ncard A B : ℚ)) (n + 1)]
  simp only [h1]
  rw [Finset.sum_add_distrib]
  have hs : ∑ B ∈ Finset.range (n + 1), (Ncard (n + 1) B : ℚ) =
      ∑ A ∈ Finset.range (n + 1), (Ncard A (n + 1) : ℚ) :=
    Finset.sum_congr rfl (fun B _ => by rw [Ncard_symm])
  rw [hs]
  ring

/-- The overflow sum along one column. -/
noncomputable def badsum (m : ℕ) : ℚ := ∑ A ∈ Finset.range m, badq A m

theorem badsum_step (m : ℕ) : badsum (m + 2) = badsum m + badq m m := by
  unfold badsum
  rw [show m + 2 = m + 1 + 1 by ring, Finset.sum_range_succ' (fun A => badq A (m + 1 + 1)) (m + 1)]
  have h0 : badq 0 (m + 1 + 1) = 0 := by
    unfold badq
    rw [if_neg (show ¬ (m + 1 + 1 + 1 ≤ 2 * 0) by omega)]
  have hs : ∀ A ∈ Finset.range (m + 1), badq (A + 1) (m + 1 + 1) = badq A m := by
    intro A _
    unfold badq
    by_cases h : m + 1 ≤ 2 * A
    · rw [if_pos (show m + 1 + 1 + 1 ≤ 2 * (A + 1) by omega), if_pos h,
        show 2 * (A + 1) - (m + 1 + 1) - 1 = 2 * A - m - 1 by omega]
    · rw [if_neg (show ¬ (m + 1 + 1 + 1 ≤ 2 * (A + 1)) by omega), if_neg h]
  rw [Finset.sum_congr rfl hs, h0, add_zero, Finset.sum_range_succ]

theorem badq_diag (m : ℕ) : badq m m = S4r ((m : ℚ) - 1) := by
  unfold badq
  by_cases h : m + 1 ≤ 2 * m
  · rw [if_pos h, show 2 * m - m - 1 = m - 1 by omega]
    have hm : 1 ≤ m := by omega
    push_cast [hm]
    try ring_nf
  · rw [if_neg h]
    have hm : m = 0 := by omega
    subst hm
    unfold S4r
    norm_num

def BEq (t : ℚ) : ℚ := 1 / 30 * t - 1 / 6 * t ^ 2 - 1 / 6 * t ^ 3 + 1 / 6 * t ^ 4 + 2 / 15 * t ^ 5

def BOq (t : ℚ) : ℚ := -2 / 15 * t + 1 / 2 * t ^ 3 + 1 / 2 * t ^ 4 + 2 / 15 * t ^ 5

theorem badsum_closed (t : ℕ) : badsum (2 * t) = BEq t ∧ badsum (2 * t + 1) = BOq t := by
  induction t with
  | zero =>
    refine ⟨?_, ?_⟩
    · unfold badsum BEq
      simp
    · show ∑ A ∈ Finset.range 1, badq A 1 = BOq ((0 : ℕ) : ℚ)
      rw [Finset.sum_range_one]
      unfold badq BOq
      rw [if_neg (show ¬ (1 + 1 ≤ 2 * 0) by omega)]
      norm_num
  | succ t ih =>
    obtain ⟨he, ho⟩ := ih
    refine ⟨?_, ?_⟩
    · rw [show 2 * (t + 1) = 2 * t + 2 by ring, badsum_step, he, badq_diag]
      unfold BEq S4r
      push_cast
      ring
    · rw [show 2 * (t + 1) + 1 = (2 * t + 1) + 2 by ring, badsum_step, ho, badq_diag]
      unfold BOq S4r
      push_cast
      ring

/-- The closed form of the sum of `Tq A ^ 2` over `A < K`. -/
theorem sumT2 (K : ℕ) : ∑ A ∈ Finset.range K, Tq A ^ 2 =
    1 / 30 * (K : ℚ) + 1 / 4 * (K : ℚ) ^ 2 + 5 / 12 * (K : ℚ) ^ 3 + 1 / 4 * (K : ℚ) ^ 4 +
      1 / 20 * (K : ℚ) ^ 5 := by
  induction K with
  | zero => simp
  | succ K ih =>
    rw [Finset.sum_range_succ, ih]
    unfold Tq
    push_cast
    ring

theorem colsum (m : ℕ) : ∑ A ∈ Finset.range m, (Ncard A m : ℚ) =
    (1 / 30 * (m : ℚ) + 1 / 4 * (m : ℚ) ^ 2 + 5 / 12 * (m : ℚ) ^ 3 + 1 / 4 * (m : ℚ) ^ 4 +
      1 / 20 * (m : ℚ) ^ 5) - 2 * badsum m := by
  have h : ∀ A ∈ Finset.range m, (Ncard A m : ℚ) = Tq A ^ 2 - 2 * badq A m := by
    intro A hA
    exact Ncard_formula A m (le_of_lt (Finset.mem_range.mp hA))
  unfold badsum
  rw [Finset.sum_congr rfl h, Finset.sum_sub_distrib, ← Finset.mul_sum, sumT2]

theorem Ndiag (m : ℕ) : (Ncard m m : ℚ) = Tq m ^ 2 - 2 * S4r ((m : ℚ) - 1) := by
  rw [Ncard_formula m m le_rfl, badq_diag]

def PhiE (t : ℚ) : ℚ :=
  1 + 16 / 3 * t + 116 / 9 * t ^ 2 + 52 / 3 * t ^ 3 + 119 / 9 * t ^ 4 + 16 / 3 * t ^ 5 +
    8 / 9 * t ^ 6

def PhiO (t : ℚ) : ℚ :=
  10 + 119 / 3 * t + 596 / 9 * t ^ 2 + 178 / 3 * t ^ 3 + 269 / 9 * t ^ 4 + 8 * t ^ 5 +
    8 / 9 * t ^ 6

theorem Phi1_zero : Phi1 0 = 1 := by
  show ∑ A ∈ Finset.range 1, ∑ B ∈ Finset.range 1, (Ncard A B : ℚ) = 1
  rw [Finset.sum_range_one, Finset.sum_range_one, Ndiag]
  unfold Tq S4r
  norm_num

theorem Phi1_closed (t : ℕ) : Phi1 (2 * t) = PhiE t ∧ Phi1 (2 * t + 1) = PhiO t := by
  induction t with
  | zero =>
    have h0 : Phi1 0 = 1 := Phi1_zero
    refine ⟨?_, ?_⟩
    · rw [show 2 * 0 = 0 by rfl, h0]
      unfold PhiE
      norm_num
    · have h1 : Phi1 1 = Phi1 0 + 2 * ∑ A ∈ Finset.range 1, (Ncard A 1 : ℚ) +
          (Ncard 1 1 : ℚ) := Phi1_step 0
      have hb : badsum 1 = 0 := by
        show ∑ A ∈ Finset.range 1, badq A 1 = 0
        rw [Finset.sum_range_one]
        unfold badq
        rw [if_neg (show ¬ (1 + 1 ≤ 2 * 0) by omega)]
      rw [show 2 * 0 + 1 = 1 by rfl, h1, h0, colsum, Ndiag, hb]
      unfold PhiO Tq S4r
      norm_num
  | succ t ih =>
    obtain ⟨he, ho⟩ := ih
    obtain ⟨be, bo⟩ := badsum_closed (t + 1)
    have hE : Phi1 (2 * (t + 1)) = PhiE (t + 1 : ℕ) := by
      rw [show 2 * (t + 1) = (2 * t + 1) + 1 by ring, Phi1_step, ho, colsum, Ndiag,
        show 2 * t + 1 + 1 = 2 * (t + 1) by ring, be]
      unfold PhiO PhiE BEq Tq S4r
      push_cast
      ring
    refine ⟨hE, ?_⟩
    rw [Phi1_step, hE, colsum, Ndiag, bo]
    unfold PhiE PhiO BOq Tq S4r
    push_cast
    ring

/-- The identity count by parity. -/
def E1 (n : ℕ) : ℚ := if n % 2 = 0 then PhiE (n / 2 : ℕ) else PhiO (n / 2 : ℕ)

theorem F1_closed (n : ℕ) : (F n 1 : ℚ) = E1 n := by
  rw [F1_Phi]
  unfold E1
  obtain ⟨m, hm | hm⟩ := Nat.even_or_odd' n
  · subst hm
    rw [if_pos (show 2 * m % 2 = 0 by omega), show 2 * m / 2 = m by omega]
    exact (Phi1_closed m).1
  · subst hm
    rw [if_neg (show ¬ ((2 * m + 1) % 2 = 0) by omega), show (2 * m + 1) / 2 = m by omega]
    exact (Phi1_closed m).2

end A333897P

/- Burnside gives 24 a(n) as the class sum; the closed forms give a(n) on each residue class
modulo 6; the recurrence and the generating function follow. -/

namespace A333897P


theorem key_count (n : ℕ) : 24 * a333897 n = ∑ σ : Equiv.Perm (Fin 4), F n σ := by
  have hb := burnside n
  have hc : Nat.card (MulAction.orbitRel.Quotient (Equiv.Perm (Fin 4)) (Graph4 n)) =
      a333897 n := card_orb n
  unfold F
  rw [hb, hc]
  ring

/-- a(n) on the residue class `r` modulo 6, as a polynomial in `k = n / 6`. -/
def Pr (r : ℕ) (k : ℚ) : ℚ :=
  if r = 0 then 1 + 8 * k + 29 * k ^ 2 + 60 * k ^ 3 + 75 * k ^ 4 + 54 * k ^ 5 + 27 * k ^ 6
  else if r = 1 then
    3 + 47 / 2 * k + 295 / 4 * k ^ 2 + 255 / 2 * k ^ 3 + 525 / 4 * k ^ 4 + 81 * k ^ 5 + 27 * k ^ 6
  else if r = 2 then
    10 + 62 * k + 164 * k ^ 2 + 240 * k ^ 3 + 210 * k ^ 4 + 108 * k ^ 5 + 27 * k ^ 6
  else if r = 3 then
    26 + 281 / 2 * k + 1295 / 4 * k ^ 2 + 825 / 2 * k ^ 3 + 1245 / 4 * k ^ 4 + 135 * k ^ 5 +
      27 * k ^ 6
  else if r = 4 then
    61 + 290 * k + 589 * k ^ 2 + 660 * k ^ 3 + 435 * k ^ 4 + 162 * k ^ 5 + 27 * k ^ 6
  else
    128 + 1097 / 2 * k + 3995 / 4 * k ^ 2 + 1995 / 2 * k ^ 3 + 2325 / 4 * k ^ 4 + 189 * k ^ 5 +
      27 * k ^ 6

def Ea (n : ℕ) : ℚ := Pr (n % 6) ((n / 6 : ℕ) : ℚ)

theorem Ea_shift (k c : ℕ) : Ea (6 * k + c) = Pr (c % 6) ((k + c / 6 : ℕ) : ℚ) := by
  unfold Ea
  rw [show (6 * k + c) % 6 = c % 6 by omega, show (6 * k + c) / 6 = k + c / 6 by omega]

theorem residue (k r : ℕ) (hr : r < 6) :
    24 * Pr r k = E1 (6 * k + r) + 6 * E2 (6 * k + r) +
      3 * Wq ((6 * k + r : ℕ) : ℚ) (((6 * k + r : ℕ) : ℚ) + 1) + 8 * C4 k r +
      6 * (((((6 * k + r) / 2 + 1 : ℕ)) : ℚ) * (((6 * k + r : ℕ) : ℚ) + 1) -
        2 * ((((6 * k + r) / 2 + 1 : ℕ)) : ℚ) * (((((6 * k + r) / 2 + 1 : ℕ)) : ℚ) - 1) / 2) := by
  have hd2 : (6 * k + r) / 2 = 3 * k + r / 2 := by omega
  have hm2 : (6 * k + r) % 2 = r % 2 := by omega
  unfold E1 E2
  rw [hd2, hm2]
  interval_cases r <;> norm_num [Pr, PhiE, PhiO, Vq, Wq, C4] <;> push_cast <;> ring

theorem a_closed (n : ℕ) : (a333897 n : ℚ) = Ea n := by
  have h := key_count n
  rw [sum_F] at h
  have hq := congrArg (fun k : ℕ => (k : ℚ)) h
  simp only [Nat.cast_mul, Nat.cast_add, Nat.cast_ofNat] at hq
  obtain ⟨k, r, hr, rfl⟩ : ∃ k r, r < 6 ∧ n = 6 * k + r :=
    ⟨n / 6, n % 6, Nat.mod_lt _ (by norm_num), (Nat.div_add_mod n 6).symm⟩
  rw [F1_closed, F2_closed, F3_closed, F4_res k r hr, F6_closed] at hq
  have hres := residue k r hr
  rw [Ea_shift, show r % 6 = r by omega, show k + r / 6 = k by omega]
  push_cast at hq hres ⊢
  linarith

/-- Barker's recurrence operator, with nonnegative shifts. -/
def LopS (f : ℕ → ℚ) (j : ℕ) : ℚ :=
  f (j + 14) - 2 * f (j + 13) - 2 * f (j + 12) + 4 * f (j + 11) + 4 * f (j + 10) -
    2 * f (j + 9) - 9 * f (j + 8) + 9 * f (j + 6) + 2 * f (j + 5) - 4 * f (j + 4) -
    4 * f (j + 3) + 2 * f (j + 2) + 2 * f (j + 1) - f j

theorem Ea_rec (j : ℕ) : LopS Ea j = 0 := by
  obtain ⟨k, r, hr, rfl⟩ : ∃ k r, r < 6 ∧ j = 6 * k + r :=
    ⟨j / 6, j % 6, Nat.mod_lt _ (by norm_num), (Nat.div_add_mod j 6).symm⟩
  unfold LopS
  simp only [Nat.add_assoc, Ea_shift]
  interval_cases r <;> norm_num [Pr] <;> push_cast <;> ring

theorem recurrence (n : ℕ) (hn : n > 13) :
    (a333897 n : ℤ) = 2 * a333897 (n - 1) + 2 * a333897 (n - 2) - 4 * a333897 (n - 3) -
      4 * a333897 (n - 4) + 2 * a333897 (n - 5) + 9 * a333897 (n - 6) - 9 * a333897 (n - 8) -
      2 * a333897 (n - 9) + 4 * a333897 (n - 10) + 4 * a333897 (n - 11) -
      2 * a333897 (n - 12) - 2 * a333897 (n - 13) + a333897 (n - 14) := by
  obtain ⟨j, rfl⟩ : ∃ j, n = j + 14 := ⟨n - 14, by omega⟩
  rw [show j + 14 - 1 = j + 13 by omega, show j + 14 - 2 = j + 12 by omega,
    show j + 14 - 3 = j + 11 by omega, show j + 14 - 4 = j + 10 by omega,
    show j + 14 - 5 = j + 9 by omega, show j + 14 - 6 = j + 8 by omega,
    show j + 14 - 8 = j + 6 by omega, show j + 14 - 9 = j + 5 by omega,
    show j + 14 - 10 = j + 4 by omega, show j + 14 - 11 = j + 3 by omega,
    show j + 14 - 12 = j + 2 by omega, show j + 14 - 13 = j + 1 by omega,
    show j + 14 - 14 = j by omega]
  have hL := Ea_rec j
  unfold LopS at hL
  have hq : (a333897 (j + 14) : ℚ) = 2 * a333897 (j + 13) + 2 * a333897 (j + 12) -
      4 * a333897 (j + 11) - 4 * a333897 (j + 10) + 2 * a333897 (j + 9) + 9 * a333897 (j + 8) -
      9 * a333897 (j + 6) - 2 * a333897 (j + 5) + 4 * a333897 (j + 4) + 4 * a333897 (j + 3) -
      2 * a333897 (j + 2) - 2 * a333897 (j + 1) + a333897 j := by
    rw [a_closed, a_closed, a_closed, a_closed, a_closed, a_closed, a_closed, a_closed,
      a_closed, a_closed, a_closed, a_closed, a_closed, a_closed]
    linear_combination hL
  exact_mod_cast hq

/-! The generating function. -/

theorem a_vals : a333897 0 = 1 ∧ a333897 1 = 3 ∧ a333897 2 = 10 ∧ a333897 3 = 26 ∧
    a333897 4 = 61 ∧ a333897 5 = 128 ∧ a333897 6 = 254 ∧ a333897 7 = 467 ∧ a333897 8 = 821 ∧
    a333897 9 = 1376 ∧ a333897 10 = 2224 ∧ a333897 11 = 3470 ∧ a333897 12 = 5269 ∧
    a333897 13 = 7785 := by
  have h0 := a_closed 0
  have h1 := a_closed 1
  have h2 := a_closed 2
  have h3 := a_closed 3
  have h4 := a_closed 4
  have h5 := a_closed 5
  have h6 := a_closed 6
  have h7 := a_closed 7
  have h8 := a_closed 8
  have h9 := a_closed 9
  have h10 := a_closed 10
  have h11 := a_closed 11
  have h12 := a_closed 12
  have h13 := a_closed 13
  norm_num [Ea, Pr] at h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13
  exact ⟨by exact_mod_cast h0, by exact_mod_cast h1, by exact_mod_cast h2, by exact_mod_cast h3,
    by exact_mod_cast h4, by exact_mod_cast h5, by exact_mod_cast h6, by exact_mod_cast h7,
    by exact_mod_cast h8, by exact_mod_cast h9, by exact_mod_cast h10, by exact_mod_cast h11,
    by exact_mod_cast h12, by exact_mod_cast h13⟩









end A333897P

/- The graphs of the statement, the bridge to the matrices, and the two formulas over the
integers. -/

namespace A333897P

open PowerSeries

variable {n : ℕ}

theorem their_deg (g : OMA.S_oeis_a333897.Graph) (h : OMA.S_oeis_a333897.maxDegree g ≤ n) :
    g.1.1 + g.2.1.1 + g.2.2.1 ≤ n ∧ g.1.1 + g.2.1.2 + g.2.2.2 ≤ n ∧
      g.1.2 + g.2.1.1 + g.2.2.2 ≤ n ∧ g.1.2 + g.2.1.2 + g.2.2.1 ≤ n := by
  unfold OMA.S_oeis_a333897.maxDegree at h
  simp only [max_le_iff] at h
  exact ⟨h.1.1, h.1.2, h.2.1, h.2.2⟩

theorem their_maxDeg (G : Graph4 n) :
    OMA.S_oeis_a333897.maxDegree ((G.mult 0 1, G.mult 2 3), (G.mult 0 2, G.mult 1 3),
      (G.mult 0 3, G.mult 1 2)) ≤ n := by
  obtain ⟨h0, h1, h2, h3⟩ := deg G
  unfold OMA.S_oeis_a333897.maxDegree
  simp only [max_le_iff]
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> omega

/-- The matrix of a graph of the statement. -/
def toG (g : {g : OMA.S_oeis_a333897.Graph // OMA.S_oeis_a333897.maxDegree g ≤ n}) : Graph4 n :=
  mkG g.1.1.1 g.1.2.1.1 g.1.2.2.1 g.1.2.2.2 g.1.2.1.2 g.1.1.2 (their_deg g.1 g.2).1
    (by have h := (their_deg g.1 g.2).2.1; omega)
    (by have h := (their_deg g.1 g.2).2.2.1; omega)
    (by have h := (their_deg g.1 g.2).2.2.2; omega)

def gEquiv : {g : OMA.S_oeis_a333897.Graph // OMA.S_oeis_a333897.maxDegree g ≤ n} ≃ Graph4 n where
  toFun := toG
  invFun G := ⟨((G.mult 0 1, G.mult 2 3), (G.mult 0 2, G.mult 1 3), (G.mult 0 3, G.mult 1 2)),
    their_maxDeg G⟩
  left_inv g := by
    obtain ⟨⟨⟨a, b⟩, ⟨c, d⟩, ⟨e, f⟩⟩, h⟩ := g
    rfl
  right_inv G := by
    apply G4ext
    exact (eq_mk6 G).symm

theorem rel_iff (g h : {g : OMA.S_oeis_a333897.Graph // OMA.S_oeis_a333897.maxDegree g ≤ n}) :
    OMA.S_oeis_a333897.Iso g.1 h.1 ↔ Iso (gEquiv g) (gEquiv h) := by
  constructor
  · rintro ⟨p, hp⟩
    exact ⟨p, fun i j => hp i j⟩
  · rintro ⟨p, hp⟩
    exact ⟨p, fun i j => hp i j⟩

theorem a_eq (n : ℕ) : OMA.S_oeis_a333897.a n = a333897 n := by
  unfold OMA.S_oeis_a333897.a a333897
  exact Nat.card_congr (Quot.congr gEquiv (fun g h => rel_iff g h))

theorem C2z : (PowerSeries.C (2 : ℤ)) = (2 : PowerSeries ℤ) := by
  first
  | exact map_ofNat PowerSeries.C 2
  | simp
  | norm_num

theorem C4z : (PowerSeries.C (4 : ℤ)) = (4 : PowerSeries ℤ) := by
  first
  | exact map_ofNat PowerSeries.C 4
  | simp
  | norm_num

theorem C5z : (PowerSeries.C (5 : ℤ)) = (5 : PowerSeries ℤ) := by
  first
  | exact map_ofNat PowerSeries.C 5
  | simp
  | norm_num

theorem C9z : (PowerSeries.C (9 : ℤ)) = (9 : PowerSeries ℤ) := by
  first
  | exact map_ofNat PowerSeries.C 9
  | simp
  | norm_num

theorem denZ : ((1 : PowerSeries ℤ) - X) ^ 7 * (1 + X) ^ 3 * (1 + X + X ^ 2) ^ 2 =
    1 - PowerSeries.C 2 * X ^ 1 - PowerSeries.C 2 * X ^ 2 + PowerSeries.C 4 * X ^ 3 +
      PowerSeries.C 4 * X ^ 4 - PowerSeries.C 2 * X ^ 5 - PowerSeries.C 9 * X ^ 6 +
      PowerSeries.C 9 * X ^ 8 + PowerSeries.C 2 * X ^ 9 - PowerSeries.C 4 * X ^ 10 -
      PowerSeries.C 4 * X ^ 11 + PowerSeries.C 2 * X ^ 12 + PowerSeries.C 2 * X ^ 13 -
      X ^ 14 := by
  rw [C2z, C4z, C9z]
  ring

theorem numZ : ((1 : PowerSeries ℤ) + X + X ^ 2 + X ^ 3 + X ^ 4) *
    (1 + X ^ 2 + 2 * X ^ 3 + X ^ 4 + X ^ 6) =
    1 + X ^ 1 + PowerSeries.C 2 * X ^ 2 + PowerSeries.C 4 * X ^ 3 + PowerSeries.C 5 * X ^ 4 +
      PowerSeries.C 4 * X ^ 5 + PowerSeries.C 5 * X ^ 6 + PowerSeries.C 4 * X ^ 7 +
      PowerSeries.C 2 * X ^ 8 + X ^ 9 + X ^ 10 := by
  rw [C2z, C4z, C5z]
  ring

theorem gfZ : ((1 : PowerSeries ℤ) - X) ^ 7 * (1 + X) ^ 3 * (1 + X + X ^ 2) ^ 2 *
    PowerSeries.mk (fun n => (a333897 n : ℤ)) =
    ((1 : PowerSeries ℤ) + X + X ^ 2 + X ^ 3 + X ^ 4) * (1 + X ^ 2 + 2 * X ^ 3 + X ^ 4 + X ^ 6) := by
  rw [denZ, numZ]
  ext m
  simp only [sub_mul, add_mul, one_mul, mul_assoc, map_sub, map_add, PowerSeries.coeff_mk,
    PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow_mul', PowerSeries.coeff_X_pow,
    PowerSeries.coeff_one]
  by_cases hm : 14 ≤ m
  · simp (disch := omega) only [if_pos, if_neg, mul_zero, add_zero, sub_zero]
    obtain ⟨j, rfl⟩ : ∃ j, m = j + 14 := ⟨m - 14, by omega⟩
    have hr := recurrence (j + 14) (by omega)
    rw [show j + 14 - 1 = j + 13 by omega, show j + 14 - 2 = j + 12 by omega,
      show j + 14 - 3 = j + 11 by omega, show j + 14 - 4 = j + 10 by omega,
      show j + 14 - 5 = j + 9 by omega, show j + 14 - 6 = j + 8 by omega,
      show j + 14 - 8 = j + 6 by omega, show j + 14 - 9 = j + 5 by omega,
      show j + 14 - 10 = j + 4 by omega, show j + 14 - 11 = j + 3 by omega,
      show j + 14 - 12 = j + 2 by omega, show j + 14 - 13 = j + 1 by omega,
      show j + 14 - 14 = j by omega] at hr ⊢
    linear_combination hr
  · push Not at hm
    obtain ⟨v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13⟩ := a_vals
    interval_cases m <;>
      simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13] <;> norm_num

end A333897P

theorem OMA.solution : type_of% @OMA.S_oeis_a333897.main := by
  refine ⟨?_, fun n hn => ?_⟩
  · simp only [A333897P.a_eq]
    exact A333897P.gfZ
  · simp only [A333897P.a_eq]
    exact A333897P.recurrence n hn
