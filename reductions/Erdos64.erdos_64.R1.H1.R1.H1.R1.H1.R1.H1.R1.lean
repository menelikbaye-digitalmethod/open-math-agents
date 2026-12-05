import OMAReductions.R_Erdos64_erdos_64_R1_H1_R1_H1_R1_H1_R1
import Mathlib.Combinatorics.SimpleGraph.CycleGraph
import Mathlib.GroupTheory.GroupAction.Jordan
import Mathlib.GroupTheory.Perm.Cycle.Concrete
import Mathlib.Dynamics.PeriodicPts.Lemmas
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic

/-!
# Smaller bases for nonbipartite cubic graphs without a tetrahedral covering

Credit: @freeedolin.

A simple cycle downstairs has a simple lift whose length is multiplied by a
sheet orbit. Four sheets always give a dyadic orbit. A transitive solvable
action of power-of-two degree does so by the parent reduction's theorem
`TetrahedralPrimeReduction.solvable_dyadic_period`. In eight sheets the only
obstructing partition is 3+5. Its fifth-order element forces primitivity, and
Jordan's three-cycle theorem forces the full alternating group.

Induction on graph order leaves graphs with no qualifying smaller base and
eight-sheet systems with these necessary monodromy conditions.
-/

namespace Erdos64Scout.CoverCycles

open SimpleGraph Function
open scoped Fin.NatCast

/-- Distinct points of a periodic orbit form a simple graph cycle when each
step follows an edge and the period is at least three. -/
theorem orbitCycle {A V : Type*} (G : SimpleGraph V) (f : A → A) (v : A ↪ V)
    (move : ∀ x, G.Adj (v x) (v (f x))) (s : A) (h : 3 ≤ minimalPeriod f s) :
    cycleGraph (minimalPeriod f s) ⊑ G := by
  obtain ⟨m, hm⟩ : ∃ m, minimalPeriod f s = m + 3 := ⟨minimalPeriod f s - 3, by omega⟩
  let row (i : Fin (m + 3)) := v ((f^[i.val]) s)
  have injective : Injective row := by
    intro i j eq
    have hi : i.val < minimalPeriod f s := i.isLt.trans_le hm.ge
    have hj : j.val < minimalPeriod f s := j.isLt.trans_le hm.ge
    exact Fin.ext ((iterate_eq_iterate_iff_of_lt_minimalPeriod hi hj).mp (v.injective eq))
  have forward (i : Fin (m + 3)) : G.Adj (row i) (row (i + 1)) := by
    have index : (i + 1).val = (i.val + 1) % (m + 3) := rfl
    dsimp only [row]
    have period (r : ℕ) : (f^[r % (m+3)]) s = (f^[r]) s := by
      rw [← hm, iterate_mod_minimalPeriod_eq]
    rw [index, period, iterate_succ_apply']
    exact move _
  rw [hm]
  refine ⟨⟨⟨row, ?_⟩, injective⟩⟩
  intro i j edge
  rcases cycleGraph_adj.mp edge with e | e
  · have eq : i = j + 1 := by simpa [add_comm] using sub_eq_iff_eq_add.mp e
    exact eq ▸ (forward j).symm
  · have eq : j = i + 1 := by simpa [add_comm] using sub_eq_iff_eq_add.mp e
    exact eq ▸ forward i

/-- The product of the edge labels around one circuit is its monodromy.
A sheet with return time m gives a simple cycle of length n times a divisor of m. -/
theorem monodromyLift {T S V : Type*} [Group T] [MulAction T S] (G : SimpleGraph V)
    (n : ℕ) [NeZero n] (hn : 3 ≤ n) (label : (Fin n × S) ↪ V) (p : Fin n → T)
    (edge : ∀ i s, G.Adj (label (i, s)) (label (i + 1, p i • s))) :
    ∃ g : T,
      (∀ s : S, ((fun z : Fin n × S => (z.1+1, p z.1 • z.2))^[n]) (0,s) = (0,g • s)) ∧
      ∀ m : ℕ, 0 < m → ∀ s : S, g ^ m • s = s →
        ∃ t : ℕ, t ∣ m ∧ cycleGraph (n * t) ⊑ G := by
  let step (z : Fin n × S) : Fin n × S := (z.1 + 1, p z.1 • z.2)
  have position (r : ℕ) (z : Fin n × S) : ((step^[r]) z).1 = z.1 + (r : Fin n) := by
    induction r with
    | zero => simp
    | succ r ih => simp only [iterate_succ_apply', step, ih, Nat.cast_succ, add_assoc]
  have prefixes (r : ℕ) : ∃ g : T, ∀ s : S, (step^[r]) (0,s) = ((r : Fin n), g • s) := by
    induction r with
    | zero => exact ⟨1,fun _ => by simp⟩
    | succ r ih =>
      obtain ⟨g,hg⟩ := ih
      exact ⟨p (r : Fin n) * g, fun s => by simp [iterate_succ_apply', hg, step, mul_smul]⟩
  obtain ⟨g,hg⟩ := prefixes n
  have lap (s : S) : (step^[n]) (0,s) = (0,g • s) := by simpa using hg s
  have laps (r : ℕ) (s : S) : (step^[n * r]) (0,s) = (0,g^r • s) := by
    induction r with
    | zero => simp
    | succ r ih =>
      rw [Nat.mul_succ, Nat.add_comm, iterate_add_apply, ih, lap, pow_succ', mul_smul]
  refine ⟨g,lap,?_⟩
  intro m hm s hs
  let z : Fin n × S := (0,s)
  let d := minimalPeriod step z
  have closes : IsPeriodicPt step (n * m) z := by
    change (step^[n * m]) (0,s) = (0,s)
    rw [laps,hs]
  have positive : 0 < d := closes.minimalPeriod_pos (by positivity)
  have first : ((d : ℕ) : Fin n) = 0 := by
    have eq := congrArg Prod.fst (iterate_minimalPeriod (f := step) (x := z))
    rw [position] at eq
    simpa [d,z] using eq
  have dn : n ∣ d := Nat.dvd_of_mod_eq_zero (congrArg Fin.val first)
  have long : n ≤ d := Nat.le_of_dvd positive dn
  obtain ⟨t, ht⟩ := dn
  have divides : n * t ∣ n * m := ht ▸ closes.minimalPeriod_dvd
  refine ⟨t, Nat.dvd_of_mul_dvd_mul_left (by omega : 0 < n) divides, ?_⟩
  rw [← ht]
  exact orbitCycle G step label (fun z => edge z.1 z.2) z (hn.trans long)

/-- Four sheets guarantee a fixed point after four laps. A three-cycle in the
return permutation leaves the fourth sheet fixed. -/
theorem fourReturn (f : Fin 4 → Fin 4) (inj : Injective f) :
    ∃ s, (f^[4]) s = s := by
  have finiteCheck : ∀ a b c d : Fin 4, let g : Fin 4 → Fin 4 := ![a,b,c,d]
      (∀ i j, g i = g j → i = j) → ∃ s, g (g (g (g s))) = s := by decide
  have table : (![f 0,f 1,f 2,f 3] : Fin 4 → Fin 4) = f := by
    funext i
    fin_cases i <;> rfl
  have checked := finiteCheck (f 0) (f 1) (f 2) (f 3)
  dsimp only at checked
  rw [table] at checked
  exact checked (fun _ _ h => inj h)

theorem forward_edge (n : ℕ) [NeZero n] (hn : 2 ≤ n) (i : Fin n) :
    (cycleGraph n).Adj i (i+1) := by
  apply cycleGraph_adj'.mpr
  right
  rw [add_sub_cancel_left]
  change 1 % n = 1
  exact Nat.mod_eq_of_lt (by omega : 1 < n)

theorem dyadic_multiple {V : Type*} (G : SimpleGraph V) {k j t : ℕ} (hk : 2 ≤ k)
    (ht : t ∣ 2^j) (copy : cycleGraph (2^k*t) ⊑ G) :
    ∃ r : ℕ, 2 ≤ r ∧ cycleGraph (2^r) ⊑ G := by
  obtain ⟨e,_,rfl⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp ht
  exact ⟨k+e,by omega,by rwa [pow_add]⟩

/-- All matching choices are independent on the different base edges. A copy
of a base cycle restricts their labelling to the sheets above the cycle. -/
theorem onBaseCycle {S W V T : Type*} [Group T] [MulAction T S]
    {B : SimpleGraph W} (G : SimpleGraph V) (n : ℕ) [NeZero n] (hn : 3 ≤ n)
    (c : (cycleGraph n).Copy B) (labels : (W × S) ↪ V) (p : Fin n → T)
    (edges : ∀ i s, G.Adj (labels (c i,s)) (labels (c (i+1),p i • s))) :
    ∃ g : T,
      (∀ s : S, ((fun z : Fin n × S => (z.1+1, p z.1 • z.2))^[n]) (0,s) = (0,g • s)) ∧
      ∀ m : ℕ, 0 < m → ∀ s : S, g ^ m • s = s →
        ∃ t : ℕ, t ∣ m ∧ cycleGraph (n * t) ⊑ G :=
  monodromyLift G n hn ((c.toEmbedding.prodMap (Embedding.refl S)).trans labels) p edges


end Erdos64Scout.CoverCycles

namespace Erdos64Scout.EightMonodromy

open Equiv Equiv.Perm
open Function MulAction
open scoped Pointwise

theorem fixed_power_of_cycle_part {A : Type*} [Fintype A] [DecidableEq A]
    (f : Perm A) {r m : ℕ} (part : r ∈ f.cycleType) (divides : r ∣ m) :
    ∃ x, (f^m) x = x := by
  obtain ⟨c,t,rfl,hd,hc,size⟩ := mem_cycleType_iff.mp part
  have nonempty : c.support.Nonempty := Finset.card_pos.mp (by
    have := two_le_of_mem_cycleType part
    omega)
  obtain ⟨x,hx⟩ := nonempty
  have fixed : t x = x := (hd x).resolve_left (mem_support.mp hx)
  have order : orderOf c ∣ m := by rwa [hc.orderOf, size]
  refine ⟨x,?_⟩
  rw [hd.commute.mul_pow, orderOf_dvd_iff_pow_eq_one.mp order, one_mul,
      pow_apply_eq_self_of_apply_eq_self fixed]

/-- A fixed-point-free eighth power leaves just the partition 3+5. -/
theorem cycleType_of_no_eighth_return (f : Perm (Fin 8)) (absent : ∀ x, (f^8) x ≠ x) :
    f.cycleType = {3,5} := by
  classical
  have full : f.support = Finset.univ := by
    apply Finset.eq_univ_of_forall
    intro i
    apply Equiv.Perm.mem_support.mpr
    exact fun h => absent i (pow_apply_eq_self_of_apply_eq_self h 8)
  have mass : f.cycleType.sum = 8 := by simp [sum_cycleType, full]
  have parts (n : ℕ) (hn : n ∈ f.cycleType) : 3 ≤ n ∧ n ≠ 4 ∧ n ≠ 8 := by
    have noDiv : ¬ n ∣ 8 := fun hd => by
      obtain ⟨x,hx⟩ := fixed_power_of_cycle_part f hn hd
      exact absent x hx
    have two := two_le_of_mem_cycleType hn
    have notTwo : n ≠ 2 := fun h => noDiv (h ▸ (by decide : 2 ∣ 8))
    exact ⟨by omega, fun h => noDiv (h ▸ (by decide : 4 ∣ 8)),
      fun h => noDiv (h ▸ (by decide : 8 ∣ 8))⟩
  let xs := f.cycleType.toList
  have listEq : (xs : Multiset ℕ) = f.cycleType := Multiset.coe_toList _
  have listSum : xs.sum = 8 := by simpa [← listEq] using mass
  have listParts (n) (h : n ∈ xs) := parts n (listEq ▸ h)
  rw [← listEq]
  generalize hx : xs = l at listSum listParts ⊢
  rcases l with _ | ⟨a, l⟩
  · simp at listSum
  rcases l with _ | ⟨b, l⟩
  · have := listParts a (by simp)
    simp at listSum
    omega
  rcases l with _ | ⟨c, l⟩
  · have ha := listParts a (by simp)
    have hb := listParts b (by simp)
    simp at listSum
    have cases : (a=3 ∧ b=5) ∨ (a=5 ∧ b=3) := by omega
    rcases cases with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> decide
  · have ha := listParts a (by simp)
    have hb := listParts b (by simp)
    have hc := listParts c (by simp)
    simp at listSum
    omega

private theorem fixes_small_set {H X : Type*} [Group H] [MulAction H X] [Finite X]
    (size : Nat.card X ≤ 4) (g : H) (torsion : g^5=1) (x : X) : g • x = x := by
  classical
  let _ := Fintype.ofFinite X
  let p := MulAction.toPermHom H X
  have closes : IsPeriodicPt (p g) 5 x := by
    change (((p g : Perm X) : X → X)^[5]) x = x
    rw [← Equiv.Perm.coe_pow, ← map_pow, torsion, map_one, one_apply]
  have small : minimalPeriod (p g) x ≤ 4 :=
    minimalPeriod_le_card.trans ((Nat.card_eq_fintype_card (α := X)) ▸ size)
  have possibilities := (Nat.dvd_prime (by decide : Nat.Prime 5)).mp closes.minimalPeriod_dvd
  exact minimalPeriod_eq_one_iff_isFixedPt.mp (by omega : minimalPeriod (p g) x = 1)

/-- A transitive action on eight points with an element of order five is
primitive. Both sides of a nontrivial block system would have size at most four. -/
theorem primitive_of_order_five (H : Subgroup (Perm (Fin 8))) [IsPretransitive H (Fin 8)]
    (g : H) (order : orderOf g = 5) : IsPreprimitive H (Fin 8) := by
  classical
  have nonid : (g : Perm (Fin 8)) ≠ 1 := by
    intro h
    have hg : g=1 := Subtype.ext h
    simp [hg] at order
  obtain ⟨a,ha⟩ : ∃ a : Fin 8, (g : Perm (Fin 8)) a ≠ a := by
    by_contra! q
    exact nonid (Equiv.ext q)
  have fifth : g^5=1 := order ▸ pow_orderOf_eq_one g
  apply IsPreprimitive.of_isTrivialBlock_base a
  intro B inside block
  by_cases one : B.ncard ≤ 1
  · exact Or.inl (Set.ncard_le_one_iff_subsingleton.mp one)
  by_cases large : 8 < B.ncard * 2
  · exact Or.inr (block.eq_univ_of_card_lt (by simpa using large))
  have product := block.ncard_block_mul_ncard_orbit_eq ⟨a,inside⟩
  have mass : B.ncard * (orbit H B).ncard = 8 := by simpa using product
  have osize : Nat.card (orbit H B) ≤ 4 := by
    change (orbit H B).ncard ≤ 4
    by_contra! h
    nlinarith [Nat.mul_le_mul (by omega : 2 ≤ B.ncard) h]
  let base : orbit H B := ⟨B,mem_orbit_self B⟩
  have fixed : g • B = B := congrArg Subtype.val (fixes_small_set osize g fifth base)
  let restr : stabilizer H B := ⟨g, mem_stabilizer_iff.mpr fixed⟩
  have rt : restr^5=1 := Subtype.ext fifth
  have localSize : Nat.card B ≤ 4 := by change B.ncard ≤ 4; omega
  have stays := fixes_small_set localSize restr rt (⟨a,inside⟩ : B)
  exact (ha (congrArg Subtype.val stays)).elim

/-- The only transitive eight-sheet groups that can obstruct a dyadic lift
contain the full alternating group. -/
theorem alternating_le_of_no_return (H : Subgroup (Perm (Fin 8))) [IsPretransitive H (Fin 8)]
    (f : Perm (Fin 8)) (hf : f ∈ H) (absent : ∀ x, (f^8) x ≠ x) :
    alternatingGroup (Fin 8) ≤ H := by
  have ty := cycleType_of_no_eighth_return f absent
  obtain ⟨c,t,eqf,hd,hc,sc⟩ := mem_cycleType_iff.mp (show 3 ∈ f.cycleType by simp [ty])
  have c3 : orderOf c = 3 := hc.orderOf.trans sc
  have ct : t.cycleType = {5} := by
    rw [eqf, hd.cycleType_mul, hc.cycleType, sc] at ty
    exact add_left_cancel (show {3} + t.cycleType = {3} + {5} from ty)
  have t5 : orderOf t = 5 := by rw [← lcm_cycleType, ct]; simp
  have cp : f ^ 10 = c := by
    rw [eqf, hd.commute.mul_pow, ← pow_mod_orderOf c 10, ← pow_mod_orderOf t 10, c3, t5]
    norm_num
  have tp : f ^ 6 = t := by
    rw [eqf, hd.commute.mul_pow, ← pow_mod_orderOf c 6, ← pow_mod_orderOf t 6, c3, t5]
    norm_num
  have ht : t ∈ H := tp ▸ H.pow_mem hf 6
  have hprim := primitive_of_order_five H ⟨t, ht⟩ (by simpa using t5)
  exact alternatingGroup_le_of_isPreprimitive_of_isThreeCycle_mem hprim
    (show IsThreeCycle c by rw [IsThreeCycle,hc.cycleType,sc]) (cp ▸ H.pow_mem hf 10)


end Erdos64Scout.EightMonodromy

namespace OMA.R_Erdos64_erdos_64_R1_H1_R1_H1_R1_H1_R1_H1_R1

open SimpleGraph Function Equiv MulAction
open Erdos64Scout.CoverCycles Erdos64Scout.EightMonodromy

/-- A transitive solvable normal subgroup provides a transitive solvable
subgroup containing each prescribed element, even if the whole group is
nonsolvable. Take the preimage of the cyclic subgroup of the quotient. -/
theorem local_solvable_of_transitive_normal {T X : Type*} [Group T] [MulAction T X]
    (N : Subgroup T) [N.Normal] [Group.IsSolvable N] [IsPretransitive N X] (g : T) :
    ∃ K : Subgroup T, g ∈ K ∧ Group.IsSolvable K ∧ IsPretransitive K X := by
  let π := QuotientGroup.mk' N
  let A := Subgroup.zpowers (π g)
  let K := A.comap π
  have nk : N ≤ K := by
    intro n hn
    change π n ∈ A
    rw [show π n = 1 from (QuotientGroup.eq_one_iff n).mpr hn]
    exact A.one_mem
  let embed := Subgroup.inclusion nk
  let proj : K →* A := (π.comp K.subtype).codRestrict A (fun k => k.property)
  have kernel : proj.ker ≤ embed.range := by
    intro x hx
    have eq : π x.val = 1 := congrArg Subtype.val (show proj x = 1 from hx)
    exact ⟨⟨x.val,(QuotientGroup.eq_one_iff x.val).mp eq⟩,Subtype.ext rfl⟩
  have abelian : IsMulCommutative A := inferInstanceAs (IsMulCommutative (Subgroup.zpowers (π g)))
  have : Group.IsSolvable A := Group.isSolvable_of_comm fun x y => mul_comm' x y
  have sol : Group.IsSolvable K := Group.isSolvable_of_ker_le_range embed proj kernel
  refine ⟨K,Subgroup.mem_zpowers (π g),sol,?_⟩
  constructor
  intro a b
  obtain ⟨t,ht⟩ := exists_smul_eq N a b
  exact ⟨⟨t.val,nk t.property⟩,ht⟩

/-- Counterexamples of minimal order that have no smaller base in this branch
with a transitive solvable subgroup for each return in two-power degree,
arbitrary four-sheet wiring, or arbitrary eight-sheet wiring. -/
def H1 : Prop :=
  let C {U : Type} (J : SimpleGraph U) [Fintype U] [DecidableRel J.Adj] :=
    J.Connected ∧ (∀ u, J.degree u = 3) ∧ (∀ ⦃u v⦄, J.Adj u v → ¬J.IsBridge s(u,v)) ∧
    ¬J.IsBipartite ∧ ¬∃ c : U → Fin 4, (∀ ⦃u v⦄, J.Adj u v → c u ≠ c v) ∧
      ∀ u i, i ≠ c u → ∃! v, J.Adj u v ∧ c v = i
  ∀ (V : Type) (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj], C G →
    (¬∃ (W : Type) (B : SimpleGraph W) (_ : Fintype W) (_ : DecidableRel B.Adj),
      C B ∧ Fintype.card W < Fintype.card V ∧
      ∃ (d : ℕ) (M : Subgroup (Perm (Fin d))) (l : (W × Fin d) ↪ V),
        2 ≤ d ∧ IsPretransitive M (Fin d) ∧
        (d=4 ∨ d=8 ∨ ∃ r : ℕ, d=2^r ∧ ∀ g : M,
          ∃ K : Subgroup M, g ∈ K ∧ Group.IsSolvable K ∧ IsPretransitive K (Fin d)) ∧
        ∀ u v, B.Adj u v → ∃ p : M, ∀ s, G.Adj (l (u,s)) (l (v,p • s))) →
    ∃ k : ℕ, 2 ≤ k ∧ cycleGraph (2^k) ⊑ G

/-- The remaining eight-sheet case requires full alternating monodromy in
every transitive realization and a split of type 3+5 above every dyadic base cycle. -/
def H2 : Prop :=
  let C {U : Type} (J : SimpleGraph U) [Fintype U] [DecidableRel J.Adj] :=
    J.Connected ∧ (∀ u, J.degree u = 3) ∧ (∀ ⦃u v⦄, J.Adj u v → ¬J.IsBridge s(u,v)) ∧
    ¬J.IsBipartite ∧ ¬∃ c : U → Fin 4, (∀ ⦃u v⦄, J.Adj u v → c u ≠ c v) ∧
      ∀ u i, i ≠ c u → ∃! v, J.Adj u v ∧ c v = i
  ∀ (V W : Type) (G : SimpleGraph V) (B : SimpleGraph W) [Fintype V] [DecidableRel G.Adj]
    [Fintype W] [DecidableRel B.Adj] (l : (W × Fin 8) ↪ V),
    let wires (M : Subgroup (Perm (Fin 8))) := ∀ u v, B.Adj u v →
      ∃ p : M, ∀ s, G.Adj (l (u,s)) (l (v,p • s))
    C G → C B → Fintype.card W < Fintype.card V → (∃ k : ℕ, 2 ≤ k ∧ cycleGraph (2^k) ⊑ B) →
    (∃ M : Subgroup (Perm (Fin 8)), IsPretransitive M (Fin 8) ∧ wires M) →
    (∀ M : Subgroup (Perm (Fin 8)), IsPretransitive M (Fin 8) → wires M → alternatingGroup (Fin 8) ≤ M) →
    (∀ (k : ℕ) (_ : 2 ≤ k) (c : (cycleGraph (2^k)).Copy B) (p : Fin (2^k) → Perm (Fin 8)),
      (∀ i s, G.Adj (l (c i,s)) (l (c (i+1),p i s))) →
      ∀ g : Perm (Fin 8), (∀ s, ((fun z : Fin (2^k) × Fin 8 => (z.1+1,p z.1 z.2))^[2^k])
        (0,s) = (0,g s)) → g.cycleType = {3,5}) →
    ∃ k : ℕ, 2 ≤ k ∧ cycleGraph (2^k) ⊑ G

theorem main : H1 → H2 → OMA.R_Erdos64_erdos_64_R1_H1_R1_H1_R1_H1_R1.H1 := by
  classical
  intro primitive exceptional
  let C {U : Type} (J : SimpleGraph U) [Fintype U] [DecidableRel J.Adj] :=
    J.Connected ∧ (∀ u, J.degree u = 3) ∧ (∀ ⦃u v⦄, J.Adj u v → ¬J.IsBridge s(u,v)) ∧
    ¬J.IsBipartite ∧ ¬∃ c : U → Fin 4, (∀ ⦃u v⦄, J.Adj u v → c u ≠ c v) ∧
      ∀ u i, i ≠ c u → ∃! v, J.Adj u v ∧ c v = i
  have descent (N : ℕ) : ∀ (V : Type) (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj],
      Fintype.card V = N → C G → ∃ k : ℕ, 2 ≤ k ∧ cycleGraph (2^k) ⊑ G := by
    induction N using Nat.strong_induction_on with
    | h N ih =>
      intro V G _ _ size hg
      by_contra noCycle
      have reducible := mt (primitive V G hg) noCycle
      obtain ⟨W,B,fw,db,hb,smaller,d,M,l,hd,trans,shape,wires⟩ := Classical.not_not.mp reducible
      let _ : Fintype W := fw
      let _ : DecidableRel B.Adj := db
      obtain ⟨k,hk,copy⟩ := ih (Fintype.card W) (smaller.trans_eq size) W B rfl hb
      have large : 3 ≤ 2^k := by
        have := Nat.pow_le_pow_right (by decide : 0 < 2) hk
        omega
      obtain ⟨c⟩ := copy
      choose p hp using fun i : Fin (2^k) =>
        wires (c i) (c (i+1)) (c.toHom.map_adj (forward_edge _ (by omega) i))
      obtain ⟨g,_,lift⟩ := onBaseCycle G (2^k) large c l p hp
      have forbidden (j : ℕ) (s : Fin d) (returns : g^(2^j) • s = s) : False := by
        obtain ⟨t,divides,cy⟩ := lift (2^j) (by positivity) s returns
        exact noCycle (dyadic_multiple G hk divides cy)
      rcases shape with four | eight | ⟨r,dr,localGroups⟩
      · subst d
        obtain ⟨s, hs⟩ := fourReturn g.val g.val.injective
        apply forbidden 2 s
        change ((g.val ^ 4 : Perm (Fin 4)) s) = s
        simpa only [Equiv.Perm.coe_pow] using hs
      · subst d
        apply noCycle
        apply exceptional V W G B l hg hb smaller ⟨k,hk,⟨c⟩⟩ ⟨M,trans,wires⟩
        · intro K transit routes
          let _ : IsPretransitive K (Fin 8) := transit
          choose a ha using fun i : Fin (2^k) =>
            routes (c i) (c (i+1)) (c.toHom.map_adj (forward_edge _ (by omega) i))
          obtain ⟨h,_,hl⟩ := onBaseCycle G (2^k) large c l a ha
          apply alternating_le_of_no_return K h.val h.property
          intro x hx
          obtain ⟨t,ht,cy⟩ := hl 8 (by decide) x hx
          exact noCycle (dyadic_multiple G (j := 3) hk ht cy)
        · intro r hr base a ha h oneLap
          have bound := Nat.pow_le_pow_right (by decide : 0 < 2) hr
          obtain ⟨h',actual,hl⟩ := onBaseCycle G (2^r) (by omega) base l a ha
          have same : h = h' := Equiv.ext fun x =>
            congrArg Prod.snd ((oneLap x).symm.trans (actual x))
          subst h'
          apply cycleType_of_no_eighth_return
          intro x hx
          obtain ⟨t,ht,cy⟩ := hl 8 (by decide) x hx
          exact noCycle (dyadic_multiple G (j := 3) hr ht cy)
      · obtain ⟨K,mem,solvable,transitive⟩ := localGroups g
        let _ : Group.IsSolvable K := solvable
        let _ : IsPretransitive K (Fin d) := transitive
        have : Nonempty (Fin d) := ⟨⟨0,by omega⟩⟩
        obtain ⟨s,j,hs⟩ := TetrahedralPrimeReduction.solvable_dyadic_period r
          (by simpa using dr : Nat.card (Fin d) = 2^r) (⟨g,mem⟩ : K)
        apply forbidden j s
        change (((MulAction.toPermHom K (Fin d)) ((⟨g,mem⟩ : K)^(2^j))) : Perm (Fin d)) s = s
        rw [map_pow, Equiv.Perm.coe_pow]
        exact hs
  intro V G _ _ connected cubic bridges bipartite colouring
  obtain ⟨k,hk,copy⟩ := descent _ V G rfl ⟨connected,cubic,bridges,bipartite,colouring⟩
  have bound := Nat.pow_le_pow_right (by decide : 0 < 2) hk
  obtain ⟨v,c,cycle,len⟩ := (cycleGraph_isContained_iff (by omega : 2 < 2^k)).mp copy
  exact ⟨k,v,c,hk,cycle,len⟩

end OMA.R_Erdos64_erdos_64_R1_H1_R1_H1_R1_H1_R1_H1_R1
