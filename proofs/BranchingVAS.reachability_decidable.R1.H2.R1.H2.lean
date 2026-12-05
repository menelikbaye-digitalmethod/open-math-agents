import OMAReductions.R_BranchingVAS_reachability_decidable_R1_H2_R1
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.Algebra.Group.Submonoid.Finsupp
import Mathlib.Tactic

namespace LinSetCompl

open scoped BigOperators

variable {d : ℕ}

/-- Integer linear form. -/
def dotv (a v : Fin d → ℤ) : ℤ := ∑ i, a i * v i

abbrev Ineq (d : ℕ) := (Fin d → ℤ) × ℤ
abbrev Cong (d : ℕ) := (Fin d → ℤ) × ℤ × ℕ
abbrev Cell (d : ℕ) := List (Ineq d) × List (Cong d)

def IneqSat (ic : Ineq d) (v : Fin d → ℤ) : Prop := dotv ic.1 v ≤ ic.2

def CongSat (cc : Cong d) (v : Fin d → ℤ) : Prop :=
  0 < cc.2.2 ∧ (cc.2.2 : ℤ) ∣ dotv cc.1 v - cc.2.1

def CellSat (c : Cell d) (v : Fin d → ℤ) : Prop :=
  (∀ ic ∈ c.1, IneqSat ic v) ∧ ∀ cc ∈ c.2, CongSat cc v

def DnfSat (D : List (Cell d)) (v : Fin d → ℤ) : Prop := ∃ c ∈ D, CellSat c v

theorem dotv_neg (a v : Fin d → ℤ) : dotv (-a) v = -dotv a v := by
  simp [dotv, Finset.sum_neg_distrib]

theorem dotv_sub_right (a v w : Fin d → ℤ) : dotv a (v - w) = dotv a v - dotv a w := by
  simp only [dotv, Pi.sub_apply, mul_sub, Finset.sum_sub_distrib]

theorem dnfSat_append (D₁ D₂ : List (Cell d)) (v : Fin d → ℤ) :
    DnfSat (D₁ ++ D₂) v ↔ DnfSat D₁ v ∨ DnfSat D₂ v := by
  unfold DnfSat
  constructor
  · rintro ⟨c, hc, hs⟩
    rcases List.mem_append.mp hc with h | h
    · exact Or.inl ⟨c, h, hs⟩
    · exact Or.inr ⟨c, h, hs⟩
  · rintro (⟨c, hc, hs⟩ | ⟨c, hc, hs⟩)
    · exact ⟨c, List.mem_append_left _ hc, hs⟩
    · exact ⟨c, List.mem_append_right _ hc, hs⟩

theorem cellSat_append (c₁ c₂ : Cell d) (v : Fin d → ℤ) :
    CellSat (c₁.1 ++ c₂.1, c₁.2 ++ c₂.2) v ↔ CellSat c₁ v ∧ CellSat c₂ v := by
  unfold CellSat
  simp only [List.mem_append]
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨⟨fun ic h => h1 ic (Or.inl h), fun cc h => h2 cc (Or.inl h)⟩,
      ⟨fun ic h => h1 ic (Or.inr h), fun cc h => h2 cc (Or.inr h)⟩⟩
  · rintro ⟨⟨a1, a2⟩, ⟨b1, b2⟩⟩
    exact ⟨fun ic h => h.elim (a1 ic) (b1 ic), fun cc h => h.elim (a2 cc) (b2 cc)⟩

/-- Conjunction of two DNFs. -/
def dnfAnd (D₁ D₂ : List (Cell d)) : List (Cell d) :=
  D₁.flatMap fun c₁ => D₂.map fun c₂ => (c₁.1 ++ c₂.1, c₁.2 ++ c₂.2)

theorem dnfSat_and (D₁ D₂ : List (Cell d)) (v : Fin d → ℤ) :
    DnfSat (dnfAnd D₁ D₂) v ↔ DnfSat D₁ v ∧ DnfSat D₂ v := by
  unfold DnfSat dnfAnd
  constructor
  · rintro ⟨c, hc, hs⟩
    obtain ⟨c₁, hc₁, hm⟩ := List.mem_flatMap.mp hc
    obtain ⟨c₂, hc₂, rfl⟩ := List.mem_map.mp hm
    obtain ⟨h1, h2⟩ := (cellSat_append c₁ c₂ v).mp hs
    exact ⟨⟨c₁, hc₁, h1⟩, ⟨c₂, hc₂, h2⟩⟩
  · rintro ⟨⟨c₁, hc₁, h1⟩, ⟨c₂, hc₂, h2⟩⟩
    exact ⟨_, List.mem_flatMap.mpr ⟨c₁, hc₁, List.mem_map.mpr ⟨c₂, hc₂, rfl⟩⟩,
      (cellSat_append c₁ c₂ v).mpr ⟨h1, h2⟩⟩

def negIneq (ic : Ineq d) : List (Cell d) := [([(-ic.1, -ic.2 - 1)], [])]

theorem dnfSat_negIneq (ic : Ineq d) (v : Fin d → ℤ) :
    DnfSat (negIneq ic) v ↔ ¬ IneqSat ic v := by
  simp only [DnfSat, negIneq, CellSat, IneqSat, List.mem_singleton, forall_eq,
    List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true, exists_eq_left, dotv_neg]
  omega

def negCong (cc : Cong d) : List (Cell d) :=
  if cc.2.2 = 0 then [([], [])]
  else (List.range (cc.2.2 - 1)).map fun r => ([], [(cc.1, cc.2.1 + (r + 1 : ℕ), cc.2.2)])

theorem dnfSat_negCong (cc : Cong d) (v : Fin d → ℤ) :
    DnfSat (negCong cc) v ↔ ¬ CongSat cc v := by
  obtain ⟨a, c, m⟩ := cc
  unfold negCong
  by_cases hm : m = 0
  · subst hm
    simp [DnfSat, CellSat, CongSat]
  · simp only [hm, if_false, DnfSat, CongSat, List.mem_map, List.mem_range]
    have hmpos : 0 < m := Nat.pos_of_ne_zero hm
    have hmz : (0 : ℤ) < m := by exact_mod_cast hmpos
    constructor
    · rintro ⟨_, ⟨r, hr, rfl⟩, hs⟩
      have h := (hs.2 (a, c + (r + 1 : ℕ), m) (List.mem_singleton_self _)).2
      rintro ⟨_, hd⟩
      have hdiv : (m : ℤ) ∣ ((r + 1 : ℕ) : ℤ) := by
        have := dvd_sub hd h
        simpa using this
      have hle := Int.le_of_dvd (by positivity) hdiv
      push_cast at hle
      omega
    · intro hn
      have hn' : ¬ (m : ℤ) ∣ dotv a v - c := fun h => hn ⟨hmpos, h⟩
      set x := dotv a v - c with hx
      have hr0 : x % m ≠ 0 := fun h => hn' (Int.dvd_of_emod_eq_zero h)
      have hrpos : 0 ≤ x % m := Int.emod_nonneg x hmz.ne'
      have hrlt : x % m < m := Int.emod_lt_of_pos x hmz
      refine ⟨_, ⟨(x % m).toNat - 1, by omega, rfl⟩, ?_⟩
      refine ⟨fun ic h => by simp at h, fun cc h => ?_⟩
      rw [List.mem_singleton] at h
      subst h
      refine ⟨hmpos, ?_⟩
      have hcast : (((x % m).toNat - 1 + 1 : ℕ) : ℤ) = x % m := by omega
      rw [hcast]
      refine ⟨x / m, ?_⟩
      have := Int.emod_def x (m : ℤ)
      linarith

/-- Negation of one cell. -/
def negCell (c : Cell d) : List (Cell d) :=
  c.1.flatMap negIneq ++ c.2.flatMap negCong

theorem dnfSat_flatMap {α : Type*} (l : List α) (f : α → List (Cell d)) (v : Fin d → ℤ) :
    DnfSat (l.flatMap f) v ↔ ∃ x ∈ l, DnfSat (f x) v := by
  unfold DnfSat
  constructor
  · rintro ⟨c, hc, hs⟩
    obtain ⟨x, hx, hcx⟩ := List.mem_flatMap.mp hc
    exact ⟨x, hx, c, hcx, hs⟩
  · rintro ⟨x, hx, c, hcx, hs⟩
    exact ⟨c, List.mem_flatMap.mpr ⟨x, hx, hcx⟩, hs⟩

theorem dnfSat_negCell (c : Cell d) (v : Fin d → ℤ) :
    DnfSat (negCell c) v ↔ ¬ CellSat c v := by
  unfold negCell CellSat
  rw [dnfSat_append, dnfSat_flatMap, dnfSat_flatMap]
  simp only [dnfSat_negIneq, dnfSat_negCong]
  constructor
  · rintro (⟨x, hx, hn⟩ | ⟨x, hx, hn⟩) ⟨h1, h2⟩
    · exact hn (h1 x hx)
    · exact hn (h2 x hx)
  · intro h
    by_contra hc
    push Not at hc
    exact h ⟨hc.1, hc.2⟩

/-- Complement of a DNF. -/
def complD : List (Cell d) → List (Cell d)
  | [] => [([], [])]
  | c :: D => dnfAnd (negCell c) (complD D)

theorem dnfSat_complD (D : List (Cell d)) (v : Fin d → ℤ) :
    DnfSat (complD D) v ↔ ¬ DnfSat D v := by
  induction D with
  | nil => simp [complD, DnfSat, CellSat]
  | cons c D ih =>
    rw [complD, dnfSat_and, dnfSat_negCell, ih]
    simp only [DnfSat, List.mem_cons]
    constructor
    · rintro ⟨h1, h2⟩ ⟨c', hc', hs⟩
      rcases hc' with rfl | hc'
      · exact h1 hs
      · exact h2 ⟨c', hc', hs⟩
    · intro h
      exact ⟨fun hs => h ⟨c, Or.inl rfl, hs⟩, fun ⟨c', hc', hs⟩ => h ⟨c', Or.inr hc', hs⟩⟩

end LinSetCompl

namespace LinSetCompl

open scoped BigOperators

variable {d : ℕ}

def castv (x : Fin d → ℤ) : Fin d → ℚ := fun i => (x i : ℚ)

theorem clear_denoms {ι : Type*} [Fintype ι] (g : ι → ℚ) :
    ∃ D : ℕ, 0 < D ∧ ∃ α : ι → ℤ, ∀ i, (α i : ℚ) = D * g i := by
  classical
  refine ⟨∏ i, (g i).den, Finset.prod_pos fun i _ => (g i).den_pos,
    fun i => (g i).num * (((∏ j, (g j).den) / (g i).den : ℕ) : ℤ), fun i => ?_⟩
  have hdvd : (g i).den ∣ ∏ j, (g j).den := Finset.dvd_prod_of_mem _ (Finset.mem_univ i)
  rw [Int.cast_mul, Int.cast_natCast, Nat.cast_div hdvd (by exact_mod_cast (g i).den_nz)]
  have h := Rat.num_div_den (g i)
  conv_rhs => rw [← h]
  ring

theorem int_relation {s : Finset (Fin d → ℤ)}
    (h : ¬ LinearIndependent ℚ (fun q : s => castv q.1)) :
    ∃ β : s → ℤ, ∑ q, β q • q.1 = 0 ∧ ∃ q, 0 < β q := by
  obtain ⟨g, hg, i, hi⟩ := Fintype.not_linearIndependent_iff.mp h
  obtain ⟨D, hD, α, hα⟩ := clear_denoms g
  have hrel : ∑ q, α q • q.1 = 0 := by
    funext l
    have hl := congrFun hg l
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, castv, Pi.zero_apply] at hl ⊢
    have h2 : ((∑ q, α q * q.1 l : ℤ) : ℚ) = D * ∑ q, g q * (q.1 l : ℚ) := by
      push_cast
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun q _ => ?_
      rw [hα]
      ring
    rw [hl, mul_zero] at h2
    exact_mod_cast h2
  have hαi : α i ≠ 0 := by
    intro h0
    have : (D : ℚ) * g i = 0 := by rw [← hα, h0]; simp
    rcases mul_eq_zero.mp this with h | h
    · exact (Nat.cast_ne_zero.mpr hD.ne') h
    · exact hi h
  by_cases hpos : 0 < α i
  · exact ⟨α, hrel, i, hpos⟩
  · refine ⟨-α, ?_, i, ?_⟩
    · simp only [Pi.neg_apply, neg_smul, Finset.sum_neg_distrib, hrel, neg_zero]
    · simp only [Pi.neg_apply]; omega

theorem caratheodory (n : ℕ) : ∀ s : Finset (Fin d → ℤ), s.card = n →
    ∃ S : List ((Fin d → ℤ) × Finset (Fin d → ℤ)),
      (∀ x ∈ S, LinearIndependent ℚ (fun q : x.2 => castv q.1)) ∧
      ∀ v, v ∈ AddSubmonoid.closure (s : Set (Fin d → ℤ)) ↔
        ∃ x ∈ S, ∃ w ∈ AddSubmonoid.closure (x.2 : Set (Fin d → ℤ)), v = x.1 + w := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro s hs
  classical
  by_cases hli : LinearIndependent ℚ (fun q : s => castv q.1)
  · refine ⟨[(0, s)], ?_, ?_⟩
    · intro x hx
      rw [List.mem_singleton] at hx
      subst hx
      exact hli
    · intro v
      constructor
      · intro hv
        exact ⟨(0, s), List.mem_singleton_self _, v, hv, (zero_add v).symm⟩
      · rintro ⟨x, hx, w, hw, rfl⟩
        rw [List.mem_singleton] at hx
        subst hx
        simpa using hw
  · obtain ⟨β, hβ, q₀, hq₀⟩ := int_relation hli
    have hsub : ∀ x : s, ∃ S : List ((Fin d → ℤ) × Finset (Fin d → ℤ)),
        (∀ y ∈ S, LinearIndependent ℚ (fun q : y.2 => castv q.1)) ∧
        ∀ v, v ∈ AddSubmonoid.closure ((s.erase x.1 : Finset _) : Set (Fin d → ℤ)) ↔
          ∃ y ∈ S, ∃ w ∈ AddSubmonoid.closure (y.2 : Set (Fin d → ℤ)), v = y.1 + w := by
      intro x
      exact ih _ (by rw [← hs]; exact Finset.card_erase_lt_of_mem x.2) _ rfl
    choose Sx hSxli hSx using hsub
    let S : List ((Fin d → ℤ) × Finset (Fin d → ℤ)) :=
      (Finset.univ : Finset s).toList.flatMap fun x =>
        (List.range (β x).toNat).flatMap fun r => (Sx x).map fun y => (r • x.1 + y.1, y.2)
    refine ⟨S, ?_, ?_⟩
    · intro y hy
      obtain ⟨x, _, hx⟩ := List.mem_flatMap.mp hy
      obtain ⟨r, _, hr⟩ := List.mem_flatMap.mp hx
      obtain ⟨y', hy', rfl⟩ := List.mem_map.mp hr
      exact hSxli x y' hy'
    · intro v
      constructor
      · intro hv
        obtain ⟨a, rfl⟩ := AddSubmonoid.mem_closure_finset'.mp hv
        let T := (Finset.univ : Finset s).filter fun q => 0 < β q
        have hT : T.Nonempty := ⟨q₀, by simp [T, hq₀]⟩
        obtain ⟨x₀, hx₀T, hmin⟩ := T.exists_min_image (fun q => (a q : ℤ) / β q) hT
        have hx₀ : 0 < β x₀ := (Finset.mem_filter.mp hx₀T).2
        obtain ⟨t, ht⟩ : ∃ t : ℤ, t = (a x₀ : ℤ) / β x₀ := ⟨_, rfl⟩
        have ht0 : 0 ≤ t := ht ▸ Int.ediv_nonneg (by positivity) hx₀.le
        let c : s → ℤ := fun q => (a q : ℤ) - t * β q
        have hc0 : ∀ q, 0 ≤ c q := by
          intro q
          have ha0 : (0 : ℤ) ≤ a q := Int.natCast_nonneg _
          by_cases hq : 0 < β q
          · have h1 : t ≤ (a q : ℤ) / β q := ht ▸ hmin q (by simp [T, hq])
            have h2 : (a q : ℤ) / β q * β q ≤ a q := Int.ediv_mul_le _ hq.ne'
            have h3 : t * β q ≤ (a q : ℤ) / β q * β q := mul_le_mul_of_nonneg_right h1 hq.le
            simp only [c]
            linarith
          · push_neg at hq
            have : t * β q ≤ 0 := mul_nonpos_of_nonneg_of_nonpos ht0 hq
            simp only [c]
            linarith
        have hcx₀ : c x₀ < β x₀ := by
          have h1 := Int.emod_lt_of_pos (a x₀ : ℤ) hx₀
          have h2 := Int.emod_def (a x₀ : ℤ) (β x₀)
          rw [← ht] at h2
          simp only [c]
          linarith
        have hsum : (∑ q : s, a q • q.1) = ∑ q : s, c q • q.1 := by
          have h1 : ∑ q : s, c q • q.1 = ∑ q : s, (a q : ℤ) • q.1 - t • ∑ q : s, β q • q.1 := by
            rw [Finset.smul_sum, ← Finset.sum_sub_distrib]
            refine Finset.sum_congr rfl fun q _ => ?_
            simp only [c, sub_smul, mul_smul]
          rw [h1, hβ, smul_zero, sub_zero]
          refine Finset.sum_congr rfl fun q _ => ?_
          exact (natCast_zsmul _ _).symm
        have hsplit := Finset.add_sum_erase (Finset.univ : Finset s) (fun q => c q • q.1)
          (Finset.mem_univ x₀)
        obtain ⟨w', hw'⟩ : ∃ w', w' = ∑ q ∈ (Finset.univ : Finset s).erase x₀, (c q).toNat • q.1 :=
          ⟨_, rfl⟩
        have hw'eq : ∑ q ∈ (Finset.univ : Finset s).erase x₀, c q • q.1 = w' := by
          rw [hw']
          refine Finset.sum_congr rfl fun q _ => ?_
          rw [← natCast_zsmul, Int.toNat_of_nonneg (hc0 q)]
        have hw'mem : w' ∈ AddSubmonoid.closure ((s.erase x₀.1 : Finset _) : Set (Fin d → ℤ)) := by
          rw [hw']
          refine AddSubmonoid.sum_mem _ fun q hq =>
            AddSubmonoid.nsmul_mem _ (AddSubmonoid.subset_closure ?_) _
          have hne : q ≠ x₀ := Finset.ne_of_mem_erase hq
          simp only [Finset.coe_erase, Set.mem_diff, Finset.mem_coe, Set.mem_singleton_iff]
          exact ⟨q.2, fun h => hne (Subtype.ext h)⟩
        obtain ⟨y, hy, w, hw, hyw⟩ := (hSx x₀ w').mp hw'mem
        refine ⟨((c x₀).toNat • x₀.1 + y.1, y.2), ?_, w, hw, ?_⟩
        · refine List.mem_flatMap.mpr ⟨x₀, Finset.mem_toList.mpr (Finset.mem_univ _), ?_⟩
          refine List.mem_flatMap.mpr ⟨(c x₀).toNat, List.mem_range.mpr ?_, ?_⟩
          · have := hc0 x₀
            omega
          · exact List.mem_map.mpr ⟨y, hy, rfl⟩
        · have hn : ((c x₀).toNat • x₀.1 : Fin d → ℤ) = c x₀ • x₀.1 := by
            rw [← natCast_zsmul, Int.toNat_of_nonneg (hc0 x₀)]
          rw [hsum, ← hsplit, hw'eq, hyw, hn, add_assoc]
      · rintro ⟨y, hy, w, hw, rfl⟩
        obtain ⟨x, _, hx⟩ := List.mem_flatMap.mp hy
        obtain ⟨r, _, hr⟩ := List.mem_flatMap.mp hx
        obtain ⟨y', hy', rfl⟩ := List.mem_map.mp hr
        have h1 : y'.1 + w ∈ AddSubmonoid.closure ((s.erase x.1 : Finset _) : Set (Fin d → ℤ)) :=
          (hSx x _).mpr ⟨y', hy', w, hw, rfl⟩
        have h2 := AddSubmonoid.closure_mono
          (Finset.coe_subset.mpr (Finset.erase_subset x.1 s)) h1
        have h3 : r • x.1 ∈ AddSubmonoid.closure (s : Set (Fin d → ℤ)) :=
          AddSubmonoid.nsmul_mem _ (AddSubmonoid.subset_closure x.2) _
        rw [add_assoc]
        exact AddSubmonoid.add_mem _ h3 h2

end LinSetCompl

namespace LinSetCompl

open scoped BigOperators

variable {d : ℕ}

theorem simplicial_cell (a : Fin d → ℤ) (Q : Finset (Fin d → ℤ))
    (hli : LinearIndependent ℚ (fun q : Q => castv q.1)) :
    ∃ c : Cell d, ∀ v, CellSat c v ↔
      ∃ w ∈ AddSubmonoid.closure (Q : Set (Fin d → ℤ)), v = a + w := by
  classical
  let f : (Q → ℚ) →ₗ[ℚ] (Fin d → ℚ) := Fintype.linearCombination ℚ (fun q : Q => castv q.1)
  have hfapp : ∀ x, f x = ∑ q, x q • castv q.1 := fun x => Fintype.linearCombination_apply _ _ x
  have hker : LinearMap.ker f = ⊥ := by
    rw [LinearMap.ker_eq_bot']
    intro x hx
    funext q
    exact Fintype.linearIndependent_iff.mp hli x (by rw [← hfapp]; exact hx) q
  obtain ⟨g, hg⟩ := f.exists_leftInverse_of_injective hker
  let B : Q → Fin d → ℚ := fun q i => g (fun j => if i = j then 1 else 0) q
  have hgB : ∀ x : Fin d → ℚ, ∀ q, g x q = ∑ i, x i * B q i := by
    intro x q
    rw [LinearMap.pi_apply_eq_sum_univ g x, Finset.sum_apply]
    rfl
  obtain ⟨D, hD, β, hβ⟩ := clear_denoms (fun p : Q × Fin d => B p.1 p.2)
  let μ : Q → Fin d → ℤ := fun q i => β (q, i)
  have key : ∀ (lam : Q → ℕ) (u : Fin d → ℤ), u = ∑ q, lam q • q.1 →
      ∀ q, dotv (μ q) u = D * lam q := by
    intro lam u hu q
    have h1 : castv u = f (fun q => (lam q : ℚ)) := by
      rw [hfapp]
      funext l
      simp [castv, hu, Finset.sum_apply]
    have h2 : g (castv u) q = lam q := by
      rw [h1]
      exact congrFun (LinearMap.congr_fun hg _) q
    rw [hgB] at h2
    have h3 : ((dotv (μ q) u : ℤ) : ℚ) = D * ∑ i, castv u i * B q i := by
      simp only [dotv, μ, castv]
      push_cast
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [hβ (q, i)]
      ring
    rw [h2] at h3
    exact_mod_cast h3
  let e : Fin d → Fin d → ℤ := fun l i =>
    (D : ℤ) * (if l = i then 1 else 0) - ∑ q, q.1 l * μ q i
  have he : ∀ l u, dotv (e l) u = D * u l - ∑ q, q.1 l * dotv (μ q) u := by
    intro l u
    have h1 : ∑ i, (D : ℤ) * (if l = i then 1 else 0) * u i = D * u l := by
      simp [Finset.sum_ite_eq]
    have h2 : ∑ i, (∑ q, q.1 l * μ q i) * u i = ∑ q, q.1 l * ∑ i, μ q i * u i := by
      simp only [Finset.sum_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      simp only [mul_assoc]
    simp only [dotv, e, sub_mul, Finset.sum_sub_distrib, h1, h2]
  let Ql : List Q := (Finset.univ : Finset Q).toList
  let Ll : List (Fin d) := List.finRange d
  let cell : Cell d :=
    (Ql.map (fun q => (-(μ q), -dotv (μ q) a)) ++ Ll.map (fun l => (e l, dotv (e l) a)) ++
      Ll.map (fun l => (-(e l), -dotv (e l) a)),
     Ql.map (fun q => (μ q, dotv (μ q) a, D)))
  have hQl : ∀ q, q ∈ Ql := fun q => Finset.mem_toList.mpr (Finset.mem_univ q)
  have hLl : ∀ l, l ∈ Ll := fun l => List.mem_finRange l
  have hsat : ∀ v, CellSat cell v ↔ (∀ q, dotv (μ q) a ≤ dotv (μ q) v) ∧
      (∀ l, dotv (e l) v = dotv (e l) a) ∧ ∀ q, (D : ℤ) ∣ dotv (μ q) v - dotv (μ q) a := by
    intro v
    constructor
    · rintro ⟨h1, h2⟩
      refine ⟨fun q => ?_, fun l => ?_, fun q => ?_⟩
      · have := h1 _ (List.mem_append_left _ (List.mem_append_left _
          (List.mem_map.mpr ⟨q, hQl q, rfl⟩)))
        simp only [IneqSat, dotv_neg] at this
        linarith
      · have a1 := h1 _ (List.mem_append_left _ (List.mem_append_right _
          (List.mem_map.mpr ⟨l, hLl l, rfl⟩)))
        have a2 := h1 _ (List.mem_append_right _ (List.mem_map.mpr ⟨l, hLl l, rfl⟩))
        simp only [IneqSat, dotv_neg] at a1 a2
        linarith
      · exact (h2 _ (List.mem_map.mpr ⟨q, hQl q, rfl⟩)).2
    · rintro ⟨h1, h2, h3⟩
      refine ⟨fun ic hic => ?_, fun cc hcc => ?_⟩
      · rcases List.mem_append.mp hic with hic | hic
        · rcases List.mem_append.mp hic with hic | hic
          · obtain ⟨q, _, rfl⟩ := List.mem_map.mp hic
            simp only [IneqSat, dotv_neg]
            linarith [h1 q]
          · obtain ⟨l, _, rfl⟩ := List.mem_map.mp hic
            simp only [IneqSat]
            linarith [h2 l]
        · obtain ⟨l, _, rfl⟩ := List.mem_map.mp hic
          simp only [IneqSat, dotv_neg]
          linarith [h2 l]
      · obtain ⟨q, _, rfl⟩ := List.mem_map.mp hcc
        exact ⟨hD, h3 q⟩
  refine ⟨cell, fun v => (hsat v).trans ?_⟩
  have hDz : (D : ℤ) ≠ 0 := by exact_mod_cast hD.ne'
  constructor
  · rintro ⟨h1, h2, h3⟩
    set u := v - a with hu
    have hm : ∀ q, dotv (μ q) u = dotv (μ q) v - dotv (μ q) a := fun q => dotv_sub_right _ _ _
    have hm0 : ∀ q, 0 ≤ dotv (μ q) u := fun q => by rw [hm]; linarith [h1 q]
    have hmd : ∀ q, (D : ℤ) ∣ dotv (μ q) u := fun q => by rw [hm]; exact h3 q
    let lam : Q → ℕ := fun q => (dotv (μ q) u / D).toNat
    have hlam : ∀ q, (D : ℤ) * lam q = dotv (μ q) u := by
      intro q
      have hnn : 0 ≤ dotv (μ q) u / D := Int.ediv_nonneg (hm0 q) (by positivity)
      simp only [lam, Int.toNat_of_nonneg hnn]
      exact Int.mul_ediv_cancel' (hmd q)
    have heu : ∀ l, dotv (e l) u = 0 := fun l => by
      rw [dotv_sub_right, h2 l, sub_self]
    refine ⟨∑ q, lam q • q.1, AddSubmonoid.sum_mem _ fun q _ =>
      AddSubmonoid.nsmul_mem _ (AddSubmonoid.subset_closure q.2) _, ?_⟩
    have hw : u = ∑ q, lam q • q.1 := by
      funext l
      have h := heu l
      rw [he] at h
      apply mul_left_cancel₀ hDz
      simp only [Finset.sum_apply, Pi.smul_apply]
      simp only [nsmul_eq_mul, Finset.mul_sum]
      rw [sub_eq_zero] at h
      rw [h]
      refine Finset.sum_congr rfl fun q _ => ?_
      rw [← hlam q]
      ring
    rw [← hw, hu]
    abel
  · rintro ⟨w, hw, rfl⟩
    obtain ⟨lam, rfl⟩ := AddSubmonoid.mem_closure_finset'.mp hw
    have hk := key lam _ rfl
    have hm : ∀ q, dotv (μ q) (a + ∑ q, lam q • q.1) - dotv (μ q) a =
        dotv (μ q) (∑ q, lam q • q.1) := fun q => by
      rw [← dotv_sub_right]; congr 1; abel
    refine ⟨fun q => ?_, fun l => ?_, fun q => ?_⟩
    · have := hm q
      rw [hk q] at this
      have : (0 : ℤ) ≤ D * lam q := by positivity
      linarith
    · have hml : dotv (e l) (a + ∑ q, lam q • q.1) - dotv (e l) a =
          dotv (e l) (∑ q, lam q • q.1) := by
        rw [← dotv_sub_right]; congr 1; abel
      have hz : dotv (e l) (∑ q, lam q • q.1) = 0 := by
        rw [he]
        simp only [hk]
        simp only [Finset.sum_apply, Pi.smul_apply]
        simp only [nsmul_eq_mul, Finset.mul_sum]
        rw [sub_eq_zero]
        refine Finset.sum_congr rfl fun q _ => ?_
        ring
      linarith
    · rw [hm q, hk q]
      exact dvd_mul_right _ _

end LinSetCompl

namespace LinSetCompl

open scoped BigOperators

variable {d : ℕ}

theorem union_dnf (b : Fin d → ℤ) : ∀ S : List ((Fin d → ℤ) × Finset (Fin d → ℤ)),
    (∀ x ∈ S, LinearIndependent ℚ (fun q : x.2 => castv q.1)) →
    ∃ D : List (Cell d), ∀ v, DnfSat D v ↔
      ∃ x ∈ S, ∃ w ∈ AddSubmonoid.closure (x.2 : Set (Fin d → ℤ)), v = b + x.1 + w
  | [], _ => ⟨[], fun v => by simp [DnfSat]⟩
  | x :: S, h => by
    obtain ⟨c, hc⟩ := simplicial_cell (b + x.1) x.2 (h x (List.mem_cons_self ..))
    obtain ⟨D, hD⟩ := union_dnf b S (fun y hy => h y (List.mem_cons_of_mem _ hy))
    refine ⟨c :: D, fun v => ?_⟩
    have hcons : DnfSat (c :: D) v ↔ CellSat c v ∨ DnfSat D v := by
      simp only [DnfSat, List.mem_cons]
      constructor
      · rintro ⟨c', h | h, hs⟩
        · subst h; exact Or.inl hs
        · exact Or.inr ⟨c', h, hs⟩
      · rintro (hs | ⟨c', h, hs⟩)
        · exact ⟨c, Or.inl rfl, hs⟩
        · exact ⟨c', Or.inr h, hs⟩
    rw [hcons, hc, hD]
    simp only [List.mem_cons]
    constructor
    · rintro (⟨w, hw, hv⟩ | ⟨y, hy, w, hw, hv⟩)
      · exact ⟨x, Or.inl rfl, w, hw, hv⟩
      · exact ⟨y, Or.inr hy, w, hw, hv⟩
    · rintro ⟨y, hy | hy, w, hw, hv⟩
      · subst hy; exact Or.inl ⟨w, hw, hv⟩
      · exact Or.inr ⟨y, hy, w, hw, hv⟩

theorem linear_set_dnf (b : Fin d → ℤ) (s : Finset (Fin d → ℤ)) :
    ∃ D : List (Cell d), ∀ v, DnfSat D v ↔
      ∃ w ∈ AddSubmonoid.closure (s : Set (Fin d → ℤ)), v = b + w := by
  obtain ⟨S, hli, hS⟩ := caratheodory s.card s rfl
  obtain ⟨D, hD⟩ := union_dnf b S hli
  refine ⟨D, fun v => (hD v).trans ?_⟩
  constructor
  · rintro ⟨x, hx, w, hw, rfl⟩
    exact ⟨x.1 + w, (hS _).mpr ⟨x, hx, w, hw, rfl⟩, add_assoc _ _ _⟩
  · rintro ⟨w, hw, rfl⟩
    obtain ⟨x, hx, w', hw', rfl⟩ := (hS w).mp hw
    exact ⟨x, hx, w', hw', (add_assoc _ _ _).symm⟩

theorem gen_closure_iff {m : ℕ} (b : Fin d → ℤ) (p : Fin m → Fin d → ℤ) (v : Fin d → ℤ) :
    (∃ c : Fin m → ℕ, ∀ i, v i = b i + ∑ j, (c j : ℤ) * p j i) ↔
      ∃ w ∈ AddSubmonoid.closure ((Finset.univ.image p : Finset _) : Set (Fin d → ℤ)),
        v = b + w := by
  classical
  constructor
  · rintro ⟨c, hc⟩
    refine ⟨∑ j, c j • p j, AddSubmonoid.sum_mem _ fun j _ => AddSubmonoid.nsmul_mem _
      (AddSubmonoid.subset_closure (by simp)) _, ?_⟩
    funext i
    rw [hc i]
    simp [Finset.sum_apply, nsmul_eq_mul]
  · rintro ⟨w, hw, rfl⟩
    let M : AddSubmonoid (Fin d → ℤ) :=
      { carrier := {w | ∃ c : Fin m → ℕ, w = ∑ j, c j • p j}
        add_mem' := by
          rintro _ _ ⟨c₁, rfl⟩ ⟨c₂, rfl⟩
          exact ⟨c₁ + c₂, by simp [add_smul, Finset.sum_add_distrib]⟩
        zero_mem' := ⟨0, by simp⟩ }
    have hle : AddSubmonoid.closure ((Finset.univ.image p : Finset _) : Set (Fin d → ℤ)) ≤ M := by
      rw [AddSubmonoid.closure_le]
      intro x hx
      obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hx
      refine ⟨fun k => if k = j then 1 else 0, ?_⟩
      simp [ite_smul, Finset.sum_ite_eq']
    obtain ⟨c, rfl⟩ := hle hw
    refine ⟨c, fun i => ?_⟩
    simp [Finset.sum_apply, nsmul_eq_mul]

def toListCell (c : Cell d) : List (List ℤ × ℤ) × List (List ℤ × ℤ × ℕ) :=
  (c.1.map fun ic => (List.ofFn ic.1, ic.2), c.2.map fun cc => (List.ofFn cc.1, cc.2.1, cc.2.2))

theorem sum_ofFn_getD (a v : Fin d → ℤ) :
    (∑ i : Fin d, (List.ofFn a).getD i.1 0 * v i) = dotv a v := by
  refine Finset.sum_congr rfl fun i _ => ?_
  simp [List.getD_eq_getElem?_getD, i.2]

theorem toList_sat (D : List (Cell d)) (v : Fin d → ℤ) :
    (∃ cell ∈ D.map toListCell,
      (∀ ic ∈ cell.1, (∑ i : Fin d, ic.1.getD i.1 0 * v i) ≤ ic.2) ∧
      (∀ cc ∈ cell.2, 0 < cc.2.2 ∧
        (cc.2.2 : ℤ) ∣ (∑ i : Fin d, cc.1.getD i.1 0 * v i) - cc.2.1)) ↔ DnfSat D v := by
  constructor
  · rintro ⟨_, hcell, h1, h2⟩
    obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hcell
    refine ⟨c, hc, fun ic hic => ?_, fun cc hcc => ?_⟩
    · have := h1 _ (List.mem_map.mpr ⟨ic, hic, rfl⟩)
      dsimp only at this
      rw [sum_ofFn_getD] at this
      exact this
    · have := h2 _ (List.mem_map.mpr ⟨cc, hcc, rfl⟩)
      dsimp only at this
      rw [sum_ofFn_getD] at this
      exact this
  · rintro ⟨c, hc, h1, h2⟩
    refine ⟨toListCell c, List.mem_map.mpr ⟨c, hc, rfl⟩, fun ic hic => ?_, fun cc hcc => ?_⟩
    · obtain ⟨ic', hic', rfl⟩ := List.mem_map.mp hic
      dsimp only
      rw [sum_ofFn_getD]
      exact h1 ic' hic'
    · obtain ⟨cc', hcc', rfl⟩ := List.mem_map.mp hcc
      dsimp only
      rw [sum_ofFn_getD]
      exact h2 cc' hcc'

end LinSetCompl

theorem OMA.solution : OMA.R_BranchingVAS_reachability_decidable_R1_H2_R1.H2 := by
  intro d b₀ P
  classical
  let bv : Fin d → ℤ := fun i => (b₀.getD i.1 0 : ℤ)
  let pv : Fin P.length → Fin d → ℤ := fun j i => (((P[j]).getD i.1 0 : ℕ) : ℤ)
  obtain ⟨D, hD⟩ := LinSetCompl.linear_set_dnf bv (Finset.univ.image pv)
  refine ⟨(LinSetCompl.complD D).map LinSetCompl.toListCell, fun v => ?_⟩
  rw [LinSetCompl.toList_sat, LinSetCompl.dnfSat_complD, hD,
    ← LinSetCompl.gen_closure_iff bv pv v]
