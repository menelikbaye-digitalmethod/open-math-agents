import OMAStatements.S_mo_486965

/-!
Proof for mo-486965. The group is the integers. Fix a sequence c on the integers with values in
{star, 0, 1} (here `none`, `some false`, `some true`) in which every finite pattern occurs: for
every finite set D of offsets and every assignment a on D there is n with c(n + i) = a(i) for all
i in D. The basic open sets are U(D, p) = {n : c(n + i) = p(i) for all i in D}, for finite D and
p with values in {0, 1}.

Translations permute the basic sets, so they are continuous. Two different points are separated
by reading one offset where c takes the values 0 and 1 at them. For connectedness: given two basic
sets, a point t where c is star on both sets of offsets lies in the closure of both, because a
basic neighbourhood of t cannot read those offsets. So a clopen set and its complement cannot both
be nonempty.

The sequence c: for m >= 0 with k = sqrt(m) (integer part) and j = m - k^2, c(m) is read from bits
2j and 2j + 1 of k. A pattern of length L is written into the bits of a number K >= 2^(2L) and is
then found at the positions K^2, ..., K^2 + L - 1.
-/

open Multiplicative

/-- The pattern sequence on the natural numbers. -/
def OMA.mo486965_cN (m : ℕ) : Option Bool :=
  if (Nat.sqrt m).testBit (2 * (m - Nat.sqrt m * Nat.sqrt m)) then
    some ((Nat.sqrt m).testBit (2 * (m - Nat.sqrt m * Nat.sqrt m) + 1))
  else none

/-- The pattern sequence on the integers. -/
def OMA.mo486965_c (z : ℤ) : Option Bool :=
  if z < 0 then none else OMA.mo486965_cN z.toNat

/-- Every finite pattern occurs in the sequence. -/
theorem OMA.mo486965_universal (D : Finset ℤ) (a : ℤ → Option Bool) :
    ∃ n : ℤ, ∀ i ∈ D, OMA.mo486965_c (n + i) = a i := by
  obtain ⟨B, hB⟩ : ∃ B : ℕ, ∀ i ∈ D, -(B : ℤ) ≤ i ∧ i < B := by
    refine ⟨D.sup Int.natAbs + 1, fun i hi => ?_⟩
    have h1 : i.natAbs ≤ D.sup Int.natAbs := Finset.le_sup (f := Int.natAbs) hi
    have h3 : |i| ≤ ((D.sup Int.natAbs : ℕ) : ℤ) := by
      rw [← Int.natCast_natAbs]
      exact_mod_cast h1
    obtain ⟨h4, h5⟩ := abs_le.mp h3
    push_cast
    constructor <;> linarith
  obtain ⟨f, hf⟩ : ∃ f : Fin (2 * (2 * B) + 1) → Bool, ∀ t : Fin (2 * (2 * B) + 1), f t =
      if t.1 = 2 * (2 * B) then true
      else if t.1 % 2 = 0 then (a (-(B : ℤ) + ((t.1 / 2 : ℕ) : ℤ))).isSome
      else (a (-(B : ℤ) + ((t.1 / 2 : ℕ) : ℤ))).getD false := ⟨_, fun _ => rfl⟩
  have hK : 2 ^ (2 * (2 * B)) ≤ Nat.ofBits f := by
    refine Nat.ge_two_pow_of_testBit ?_
    rw [Nat.testBit_ofBits_lt f _ (by omega), hf, if_pos rfl]
  have hKL : 2 * B < Nat.ofBits f :=
    lt_of_lt_of_le (Nat.lt_two_pow_self.trans_le (Nat.pow_le_pow_right two_pos (by omega))) hK
  refine ⟨((Nat.ofBits f * Nat.ofBits f : ℕ) : ℤ) + B, fun i hi => ?_⟩
  obtain ⟨h1, h2⟩ := hB i hi
  obtain ⟨j, hj⟩ : ∃ j : ℕ, i = -(B : ℤ) + j := ⟨(i + B).toNat, by omega⟩
  have hjL : j < 2 * B := by omega
  have hpos : ((Nat.ofBits f * Nat.ofBits f : ℕ) : ℤ) + B + i =
      ((Nat.ofBits f * Nat.ofBits f + j : ℕ) : ℤ) := by
    push_cast
    omega
  unfold OMA.mo486965_c
  rw [hpos, if_neg (by omega), Int.toNat_natCast]
  unfold OMA.mo486965_cN
  have e1 : (2 * j) / 2 = j := by omega
  have e2 : (2 * j + 1) / 2 = j := by omega
  have b1 : ∀ h : 2 * j < 2 * (2 * B) + 1, f ⟨2 * j, h⟩ = (a i).isSome := by
    intro h
    rw [hf]
    show (if 2 * j = 2 * (2 * B) then true
      else if 2 * j % 2 = 0 then (a (-(B : ℤ) + ((2 * j / 2 : ℕ) : ℤ))).isSome
      else (a (-(B : ℤ) + ((2 * j / 2 : ℕ) : ℤ))).getD false) = (a i).isSome
    rw [if_neg (show ¬ 2 * j = 2 * (2 * B) by omega), if_pos (show 2 * j % 2 = 0 by omega), e1,
      ← hj]
  have b2 : ∀ h : 2 * j + 1 < 2 * (2 * B) + 1, f ⟨2 * j + 1, h⟩ = (a i).getD false := by
    intro h
    rw [hf]
    show (if 2 * j + 1 = 2 * (2 * B) then true
      else if (2 * j + 1) % 2 = 0 then (a (-(B : ℤ) + (((2 * j + 1) / 2 : ℕ) : ℤ))).isSome
      else (a (-(B : ℤ) + (((2 * j + 1) / 2 : ℕ) : ℤ))).getD false) = (a i).getD false
    rw [if_neg (show ¬ 2 * j + 1 = 2 * (2 * B) by omega),
      if_neg (show ¬ (2 * j + 1) % 2 = 0 by omega), e2, ← hj]
  rw [Nat.sqrt_add_eq (Nat.ofBits f) (by omega), Nat.add_sub_cancel_left,
    Nat.testBit_ofBits_lt f _ (by omega : 2 * j < 2 * (2 * B) + 1),
    Nat.testBit_ofBits_lt f _ (by omega : 2 * j + 1 < 2 * (2 * B) + 1), b1, b2]
  cases a i <;> simp

/-- The basic open sets. -/
def OMA.mo486965_U (D : Finset ℤ) (p : ℤ → Bool) : Set (Multiplicative ℤ) :=
  {x | ∀ i ∈ D, OMA.mo486965_c (toAdd x + i) = some (p i)}

def OMA.mo486965_B : Set (Set (Multiplicative ℤ)) :=
  {s | ∃ D p, s = OMA.mo486965_U D p}

def OMA.mo486965_top : TopologicalSpace (Multiplicative ℤ) :=
  TopologicalSpace.generateFrom OMA.mo486965_B

theorem OMA.mo486965_basis :
    @TopologicalSpace.IsTopologicalBasis _ OMA.mo486965_top OMA.mo486965_B := by
  let _ := OMA.mo486965_top
  classical
  refine ⟨?_, ?_, rfl⟩
  · rintro _ ⟨D1, p1, rfl⟩ _ ⟨D2, p2, rfl⟩ x ⟨hx1, hx2⟩
    refine ⟨OMA.mo486965_U (D1 ∪ D2) (fun i => if i ∈ D1 then p1 i else p2 i), ⟨_, _, rfl⟩,
      ?_, ?_⟩
    · intro i hi
      by_cases h : i ∈ D1
      · simp only [if_pos h]
        exact hx1 i h
      · simp only [if_neg h]
        exact hx2 i ((Finset.mem_union.mp hi).resolve_left h)
    · intro n hn
      refine ⟨fun i hi => ?_, fun i hi => ?_⟩
      · have h := hn i (Finset.mem_union_left _ hi)
        simpa only [if_pos hi] using h
      · have h := hn i (Finset.mem_union_right _ hi)
        by_cases h' : i ∈ D1
        · simp only [if_pos h'] at h
          have e : p1 i = p2 i := Option.some.inj ((hx1 i h').symm.trans (hx2 i hi))
          rw [h, e]
        · simpa only [if_neg h'] using h
  · exact Set.eq_univ_of_forall fun x => Set.mem_sUnion.mpr
      ⟨OMA.mo486965_U ∅ (fun _ => false), ⟨_, _, rfl⟩, fun i hi => absurd hi (Finset.notMem_empty i)⟩

theorem OMA.mo486965_t2 : @T2Space (Multiplicative ℤ) OMA.mo486965_top := by
  let _ := OMA.mo486965_top
  classical
  refine ⟨fun x y hxy => ?_⟩
  obtain ⟨k, hk⟩ := OMA.mo486965_universal {toAdd x, toAdd y}
    (fun i => if i = toAdd x then some false else some true)
  have hx := hk (toAdd x) (by simp)
  have hy := hk (toAdd y) (by simp)
  have hne : toAdd y ≠ toAdd x := fun h => hxy (toAdd.injective h).symm
  simp only [if_true] at hx
  simp only [if_neg hne] at hy
  refine ⟨OMA.mo486965_U {k} (fun _ => false), OMA.mo486965_U {k} (fun _ => true),
    OMA.mo486965_basis.isOpen ⟨_, _, rfl⟩, OMA.mo486965_basis.isOpen ⟨_, _, rfl⟩, ?_, ?_, ?_⟩
  · intro i hi
    rw [Finset.mem_singleton.mp hi, add_comm]
    exact hx
  · intro i hi
    rw [Finset.mem_singleton.mp hi, add_comm]
    exact hy
  · rw [Set.disjoint_left]
    intro n h1 h2
    have a1 := h1 k (Finset.mem_singleton_self k)
    have a2 := h2 k (Finset.mem_singleton_self k)
    rw [a1] at a2
    simp at a2

theorem OMA.mo486965_cont (a : Multiplicative ℤ) :
    @Continuous _ _ OMA.mo486965_top OMA.mo486965_top (fun x : Multiplicative ℤ => a * x) := by
  let _ := OMA.mo486965_top
  classical
  rw [OMA.mo486965_basis.continuous_iff]
  rintro _ ⟨D, p, rfl⟩
  have hpre : (fun x : Multiplicative ℤ => a * x) ⁻¹' OMA.mo486965_U D p =
      OMA.mo486965_U (D.image fun i => toAdd a + i) (fun i => p (i - toAdd a)) := by
    ext x
    constructor
    · intro h i hi
      obtain ⟨i0, hi0, rfl⟩ := Finset.mem_image.mp hi
      have h' : OMA.mo486965_c (toAdd (a * x) + i0) = some (p i0) := h i0 hi0
      rw [toAdd_mul] at h'
      show OMA.mo486965_c (toAdd x + (toAdd a + i0)) = some (p (toAdd a + i0 - toAdd a))
      rw [add_sub_cancel_left, ← h']
      congr 1
      ring
    · intro h i hi
      have h' : OMA.mo486965_c (toAdd x + (toAdd a + i)) =
          some (p (toAdd a + i - toAdd a)) := h (toAdd a + i) (Finset.mem_image.mpr ⟨i, hi, rfl⟩)
      rw [add_sub_cancel_left] at h'
      show OMA.mo486965_c (toAdd (a * x) + i) = some (p i)
      rw [toAdd_mul, ← h']
      congr 1
      ring
  rw [hpre]
  exact OMA.mo486965_basis.isOpen ⟨_, _, rfl⟩

theorem OMA.mo486965_conn : @ConnectedSpace (Multiplicative ℤ) OMA.mo486965_top := by
  let _ := OMA.mo486965_top
  classical
  have hpre : PreconnectedSpace (Multiplicative ℤ) := by
    rw [preconnectedSpace_iff_clopen]
    intro s hs
    by_contra hcon
    rw [not_or] at hcon
    obtain ⟨x, hx⟩ := Set.nonempty_iff_ne_empty.mpr hcon.1
    obtain ⟨y, hy⟩ := (Set.ne_univ_iff_exists_notMem s).mp hcon.2
    obtain ⟨_, ⟨D1, p1, rfl⟩, -, h1⟩ :=
      OMA.mo486965_basis.exists_subset_of_mem_open hx hs.isOpen
    obtain ⟨_, ⟨D2, p2, rfl⟩, -, h2⟩ :=
      OMA.mo486965_basis.exists_subset_of_mem_open (show y ∈ sᶜ from hy) hs.compl.isOpen
    obtain ⟨t, ht⟩ := OMA.mo486965_universal (D1 ∪ D2) (fun _ => none)
    have key : ∀ (D' : Finset ℤ) (p' : ℤ → Bool), D' ⊆ D1 ∪ D2 →
        ofAdd t ∈ closure (OMA.mo486965_U D' p') := by
      intro D' p' hD'
      rw [OMA.mo486965_basis.mem_closure_iff]
      rintro _ ⟨D, p, rfl⟩ htU
      have hdisj : ∀ i ∈ D, i ∉ D' := by
        intro i hi hi'
        have a1 : OMA.mo486965_c (t + i) = some (p i) := htU i hi
        have a2 := ht i (hD' hi')
        rw [a2] at a1
        simp at a1
      obtain ⟨n, hn⟩ := OMA.mo486965_universal (D ∪ D')
        (fun i => if i ∈ D then some (p i) else some (p' i))
      refine ⟨ofAdd n, fun i hi => ?_, fun i hi => ?_⟩
      · have h := hn i (Finset.mem_union_left _ hi)
        simp only [if_pos hi] at h
        exact h
      · have h := hn i (Finset.mem_union_right _ hi)
        simp only [if_neg (fun h => hdisj i h hi)] at h
        exact h
    have c1 : ofAdd t ∈ s :=
      (hs.isClosed.closure_subset_iff.mpr h1) (key D1 p1 Finset.subset_union_left)
    have c2 : ofAdd t ∈ sᶜ :=
      (hs.compl.isClosed.closure_subset_iff.mpr h2) (key D2 p2 Finset.subset_union_right)
    exact c2 c1
  exact ConnectedSpace.mk ⟨1⟩

theorem OMA.solution : type_of% @OMA.S_mo_486965.main := by
  refine ⟨Multiplicative ℤ, inferInstance, OMA.mo486965_top, inferInstance, inferInstance,
    OMA.mo486965_conn, OMA.mo486965_t2, OMA.mo486965_cont, fun a => ?_⟩
  have h : (fun x : Multiplicative ℤ => x * a) = fun x => a * x := funext fun x => mul_comm x a
  rw [h]
  exact OMA.mo486965_cont a
