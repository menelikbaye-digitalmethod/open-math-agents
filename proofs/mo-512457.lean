import OMAStatements.S_mo_512457

open Set Filter TopologicalSpace
open OMA.S_mo_512457
open scoped Topology

namespace OMA.X_mo_512457

/- The neighbourhood construction follows Dutka and Ivanov, Topologizable
structures and Zariski topology, Lemma 3.1 and Theorem 3.2. At each stage we
choose the new parameter from the prescribed set, using Zariski closure. -/

variable {S : Type} [Semigroup S]

theorem isOpen_inequation (a b : UnaryTerm S) :
    IsOpen[zariski S] {x | a.eval x ≠ b.eval x} :=
  isOpen_generateFrom_of_mem ⟨a, b, rfl⟩

theorem choose_specialization (A : Set S) (p : S) (hp : p ∈ @closure S (zariski S) A)
    (T : Set (UnaryTerm S)) (hT : T.Finite) :
    ∃ z ∈ A, ∀ a ∈ T, ∀ b ∈ T, a.eval z = b.eval z → a.eval p = b.eval p := by
  letI : TopologicalSpace S := zariski S
  let P := {q : UnaryTerm S × UnaryTerm S | q ∈ T ×ˢ T ∧ q.1.eval p ≠ q.2.eval p}
  have hP : P.Finite := (hT.prod hT).subset fun _ h => h.1
  let V := ⋂ q ∈ P, {x : S | q.1.eval x ≠ q.2.eval x}
  have hV : IsOpen V := hP.isOpen_biInter fun q _ => isOpen_inequation q.1 q.2
  have hpV : p ∈ V := by
    simp only [V, mem_iInter, mem_ofPred_eq]
    exact fun q hq => hq.2
  obtain ⟨z, hzV, hzA⟩ := mem_closure_iff.mp hp V hV hpV
  refine ⟨z, hzA, fun a ha b hb hab => ?_⟩
  by_contra hn
  have hpair : (a, b) ∈ P := ⟨⟨ha, hb⟩, hn⟩
  exact (mem_iInter.mp (mem_iInter.mp hzV (a, b)) hpair) hab

/-- Finite neighbourhoods for the first n pairs of centres. Later pairs still have
singleton sets. A pair tests joint continuity and supplies disjoint neighbourhoods. -/
structure Stage (c : ℕ → Bool → S) (n : ℕ) where
  V : ℕ → Bool → Set S
  finite (k : ℕ) (i : Bool) : (V k i).Finite
  center_mem (k : ℕ) (i : Bool) : c k i ∈ V k i
  future (k : ℕ) (i : Bool) : n ≤ k → V k i = {c k i}
  nest {k j : ℕ} {i b : Bool} :
    k < j → j < n → c j b ∈ V k i → V j b ⊆ V k i
  mul_mem {k j : ℕ} {i : Bool} :
    k < j → j < n → c j false * c j true ∈ V k i →
      ∀ x ∈ V j false, ∀ y ∈ V j true, x * y ∈ V k i
  disj {k : ℕ} : k < n → c k false ≠ c k true → Disjoint (V k false) (V k true)

def initial (c : ℕ → Bool → S) : Stage c 0 where
  V k i := {c k i}
  finite _ _ := finite_singleton _
  center_mem _ _ := mem_singleton _
  future _ _ _ := rfl
  nest _ h := (Nat.not_lt_zero _ h).elim
  mul_mem _ h := (Nat.not_lt_zero _ h).elim
  disj h := (Nat.not_lt_zero _ h).elim

/-- Generate proposed enlargements using one new variable at the input pair for
this stage. All further construction steps go towards earlier pairs. -/
inductive Expansion {c : ℕ → Bool → S} {n : ℕ} (U : Stage c n) (p : S) :
    ℕ → Bool → UnaryTerm S → Prop
  | previous {k i x} (h : x ∈ U.V k i) : Expansion U p k i (.value x)
  | parameter {i} (h : c n i = p) : Expansion U p n i .input
  | inherit {k j i b t} (hkj : k < j) (hjn : j ≤ n) (hc : c j b ∈ U.V k i)
      (ht : Expansion U p j b t) : Expansion U p k i t
  | multiply {k j i t u} (hkj : k < j) (hjn : j ≤ n)
      (hc : c j false * c j true ∈ U.V k i)
      (ht : Expansion U p j false t) (hu : Expansion U p j true u) :
      Expansion U p k i (.product t u)

theorem expansion_at_center {c : ℕ → Bool → S} {n : ℕ} (U : Stage c n) (p : S)
    {k : ℕ} {i : Bool} {t : UnaryTerm S} (ht : Expansion U p k i t) :
    t.eval p ∈ U.V k i := by
  induction ht with
  | previous hx => exact hx
  | parameter h => exact h ▸ U.center_mem _ _
  | @inherit k j i b t hkj hjn hc ht ih =>
    rcases hjn.eq_or_lt with h | h
    · rw [U.future j b h.ge, mem_singleton_iff] at ih
      simpa only [ih] using hc
    · exact U.nest hkj h hc ih
  | @multiply k j i t u hkj hjn hc ht hu ih ih' =>
    rcases hjn.eq_or_lt with h | h
    · rw [U.future j false h.ge, mem_singleton_iff] at ih
      rw [U.future j true h.ge, mem_singleton_iff] at ih'
      simpa only [UnaryTerm.eval, ih, ih'] using hc
    · exact U.mul_mem hkj h hc _ ih _ ih'

def constants {c : ℕ → Bool → S} {n : ℕ} (U : Stage c n) : Set S :=
  (⋃ k ∈ Iic n, ⋃ i : Bool, U.V k i) ∪ (fun k => c k false * c k true) '' Iic n

theorem constants_finite {c : ℕ → Bool → S} {n : ℕ} (U : Stage c n) : (constants U).Finite := by
  exact ((finite_Iic n).biUnion fun k _ => finite_iUnion fun i => U.finite k i).union
    ((finite_Iic n).image _)

theorem mem_constants {c : ℕ → Bool → S} {n k : ℕ} (U : Stage c n) (hk : k ≤ n)
    (i : Bool) {x : S} (hx : x ∈ U.V k i) : x ∈ constants U :=
  Or.inl (mem_iUnion₂.mpr ⟨k, hk, mem_iUnion.mpr ⟨i, hx⟩⟩)

theorem mul_mem_constants {c : ℕ → Bool → S} {n j : ℕ} (U : Stage c n) (hj : j ≤ n) :
    c j false * c j true ∈ constants U :=
  Or.inr ⟨j, hj, rfl⟩

/-- All terms of bounded depth over a finite set of constants form a finite set. -/
def termsThrough (F : Set S) : ℕ → Set (UnaryTerm S)
  | 0 => insert .input (.value '' F)
  | d + 1 => termsThrough F d ∪ Set.image2 UnaryTerm.product
      (termsThrough F d) (termsThrough F d)

theorem finite_termsThrough {F : Set S} (hF : F.Finite) (d : ℕ) : (termsThrough F d).Finite := by
  induction d with
  | zero => exact (hF.image _).insert _
  | succ d ih => exact ih.union (ih.image2 _ ih)

theorem monotone_termsThrough (F : Set S) : Monotone (termsThrough F) :=
  monotone_nat_of_le_succ fun _ => subset_union_left

theorem expansion_bounded {c : ℕ → Bool → S} {n : ℕ} (U : Stage c n) (p : S)
    {k : ℕ} {i : Bool} {t : UnaryTerm S} (ht : Expansion U p k i t) (hk : k ≤ n) :
    t ∈ termsThrough (constants U) (n - k) := by
  induction ht with
  | @previous k i x h =>
    apply monotone_termsThrough _ (Nat.zero_le _)
    exact Or.inr ⟨x, mem_constants U hk i h, rfl⟩
  | parameter h =>
    apply monotone_termsThrough _ (Nat.zero_le _)
    exact Or.inl rfl
  | @inherit k j i b t hkj hjn hc ht ih =>
    exact monotone_termsThrough _ (by omega : n - j ≤ n - k) (ih hjn)
  | @multiply k j i t u hkj hjn hc ht hu ih ih' =>
    apply monotone_termsThrough _ (by omega : n - j + 1 ≤ n - k)
    exact Or.inr ⟨t, ih hjn, u, ih' hjn, rfl⟩

theorem future_expansion {c : ℕ → Bool → S} {n k : ℕ} (U : Stage c n) (p z : S)
    (hk : n < k) (i : Bool) :
    (UnaryTerm.eval z) '' {t | Expansion U p k i t} = {c k i} := by
  ext x
  constructor
  · rintro ⟨t, ht, rfl⟩
    cases ht with
    | previous h => simpa only [UnaryTerm.eval, U.future k i hk.le] using h
    | parameter h => omega
    | inherit h₁ h₂ => omega
    | multiply h₁ h₂ => omega
  · intro hx
    rw [mem_singleton_iff] at hx
    subst x
    exact ⟨.value _, .previous (U.center_mem k i), rfl⟩

/-- Specializing all the proposed terms at one point preserves the old
incidences and separations, while giving a new point in the requested set. -/
noncomputable def extendStage {p : S} {A : Set S} (hp : p ∈ @closure S (zariski S) A)
    {c : ℕ → Bool → S} {n : ℕ} (U : Stage c n) :
    {W : Stage c (n + 1) // (∀ k i, U.V k i ⊆ W.V k i) ∧
      ∀ i, c n i = p → (W.V n i ∩ A).Nonempty} := by
  let T := termsThrough (constants U) n
  have hT : T.Finite := finite_termsThrough (constants_finite U) n
  have hz₀ := choose_specialization A p hp T hT
  let z := Classical.choose hz₀
  have hz := Classical.choose_spec hz₀
  let V (k : ℕ) (i : Bool) : Set S :=
    (UnaryTerm.eval z) '' {t | Expansion U p k i t}
  have hbound {k i t} (ht : Expansion U p k i t) (hk : k ≤ n) : t ∈ T :=
    monotone_termsThrough _ (Nat.sub_le _ _) (expansion_bounded U p ht hk)
  have hconst {x} (hx : x ∈ constants U) : UnaryTerm.value x ∈ T :=
    monotone_termsThrough _ (Nat.zero_le _) (Or.inr ⟨x, hx, rfl⟩)
  have hstay (k : ℕ) (i : Bool) : U.V k i ⊆ V k i :=
    fun x hx => ⟨.value x, .previous hx, rfl⟩
  have hreflect {k i x} (hk : k ≤ n) (hK : x ∈ constants U) (hx : x ∈ V k i) :
      x ∈ U.V k i := by
    obtain ⟨t, ht, he⟩ := hx
    have he' := hz.2 t (hbound ht hk) (.value x) (hconst hK) he
    change t.eval p = x at he'
    exact he' ▸ expansion_at_center U p ht
  have hfinite (k : ℕ) (i : Bool) : (V k i).Finite := by
    by_cases hk : k ≤ n
    · exact (hT.subset (fun _ ht => hbound ht hk)).image _
    · rw [show V k i = {c k i} from future_expansion U p z (lt_of_not_ge hk) i]
      exact finite_singleton _
  have hsep {k} (hk : k ≤ n) (hne : c k false ≠ c k true) :
      Disjoint (V k false) (V k true) := by
    apply Set.disjoint_left.mpr
    intro x hx hy
    obtain ⟨t, ht, rfl⟩ := hx
    obtain ⟨u, hu, he⟩ := hy
    have he' := hz.2 u (hbound hu hk) t (hbound ht hk) he
    have hx := expansion_at_center U p ht
    have hy := expansion_at_center U p hu
    rw [he'] at hy
    rcases hk.eq_or_lt with h | h
    · rw [U.future k false h.ge, mem_singleton_iff] at hx
      rw [U.future k true h.ge, mem_singleton_iff] at hy
      exact hne (hx.symm.trans hy)
    · exact Set.disjoint_left.mp (U.disj h hne) hx hy
  refine ⟨{ V := V
            finite := hfinite
            center_mem := fun k i => hstay k i (U.center_mem k i)
            future := fun k i hk => future_expansion U p z hk i
            nest := ?_
            mul_mem := ?_
            disj := fun hk hne => hsep (Nat.le_of_lt_succ hk) hne },
    hstay, ?_⟩
  · intro k j i b hkj hjn hc x hx
    have hj : j ≤ n := Nat.le_of_lt_succ hjn
    have h0 := hreflect (hkj.le.trans hj) (mem_constants U hj b (U.center_mem j b)) hc
    obtain ⟨t, ht, rfl⟩ := hx
    exact ⟨t, .inherit hkj hj h0 ht, rfl⟩
  · intro k j i hkj hjn hc x hx y hy
    have hj : j ≤ n := Nat.le_of_lt_succ hjn
    have h0 := hreflect (hkj.le.trans hj) (mul_mem_constants U hj) hc
    obtain ⟨t, ht, rfl⟩ := hx
    obtain ⟨u, hu, rfl⟩ := hy
    exact ⟨.product t u, .multiply hkj hj h0 ht hu, rfl⟩
  · intro i hi
    exact ⟨z, ⟨.input, .parameter hi, rfl⟩, hz.1⟩

noncomputable def stages {p : S} {A : Set S} (hp : p ∈ @closure S (zariski S) A)
    (c : ℕ → Bool → S) : (n : ℕ) → Stage c n
  | 0 => initial c
  | n + 1 => (extendStage hp (stages hp c n)).val

theorem monotone_stages {p : S} {A : Set S} (hp : p ∈ @closure S (zariski S) A)
    (c : ℕ → Bool → S) (k : ℕ) (i : Bool) :
    Monotone (fun n => (stages hp c n).V k i) :=
  monotone_nat_of_le_succ fun n => (extendStage hp (stages hp c n)).property.1 k i

theorem topology_witness [Countable S] {p : S} {A : Set S}
    (hp : p ∈ @closure S (zariski S) A) :
    ∃ τ : TopologicalSpace S, @T2Space S τ ∧ @ContinuousMul S τ inferInstance ∧
      p ∈ @closure S τ A := by
  letI : Nonempty S := ⟨p⟩
  obtain ⟨e, he⟩ := exists_surjective_nat (S × S)
  let c (n : ℕ) (i : Bool) : S :=
    if i then (e n.unpair.1).2 else (e n.unpair.1).1
  have hcofinal (k : ℕ) (x y : S) : ∃ j, k ≤ j ∧ c j false = x ∧ c j true = y := by
    obtain ⟨l, hl⟩ := he (x, y)
    exact ⟨l.pair k, Nat.right_le_pair _ _, by simp [c, Nat.unpair_pair, hl],
      by simp [c, Nat.unpair_pair, hl]⟩
  let U (k : ℕ) (i : Bool) : Set S := ⋃ n, (stages hp c n).V k i
  have hcenter (k : ℕ) (i : Bool) : c k i ∈ U k i :=
    mem_iUnion.mpr ⟨0, (initial c).center_mem k i⟩
  have hnest {k j : ℕ} {i b : Bool} (hkj : k < j) (hc : c j b ∈ U k i) :
      U j b ⊆ U k i := by
    intro z hz
    obtain ⟨r, hr⟩ := mem_iUnion.mp hc
    obtain ⟨s, hs⟩ := mem_iUnion.mp hz
    let n := r + s + j + 1
    have hr' := monotone_stages hp c k i (show r ≤ n by dsimp [n]; omega) hr
    have hs' := monotone_stages hp c j b (show s ≤ n by dsimp [n]; omega) hs
    exact mem_iUnion.mpr ⟨n, (stages hp c n).nest hkj
      (by dsimp [n]; omega) hr' hs'⟩
  have hmul {k j : ℕ} {i : Bool} (hkj : k < j) (hc : c j false * c j true ∈ U k i)
      {x y : S} (hx : x ∈ U j false) (hy : y ∈ U j true) : x * y ∈ U k i := by
    obtain ⟨r, hr⟩ := mem_iUnion.mp hc
    obtain ⟨s, hs⟩ := mem_iUnion.mp hx
    obtain ⟨t, ht⟩ := mem_iUnion.mp hy
    let n := r + s + t + j + 1
    have hr' := monotone_stages hp c k i (show r ≤ n by dsimp [n]; omega) hr
    have hs' := monotone_stages hp c j false (show s ≤ n by dsimp [n]; omega) hs
    have ht' := monotone_stages hp c j true (show t ≤ n by dsimp [n]; omega) ht
    exact mem_iUnion.mpr ⟨n, (stages hp c n).mul_mem hkj
      (by dsimp [n]; omega) hr' x hs' y ht'⟩
  have hsep (k : ℕ) (hne : c k false ≠ c k true) : Disjoint (U k false) (U k true) := by
    apply Set.disjoint_left.mpr
    intro z hx hy
    obtain ⟨r, hr⟩ := mem_iUnion.mp hx
    obtain ⟨s, hs⟩ := mem_iUnion.mp hy
    let n := r + s + k + 1
    have hr' := monotone_stages hp c k false (show r ≤ n by dsimp [n]; omega) hr
    have hs' := monotone_stages hp c k true (show s ≤ n by dsimp [n]; omega) hs
    exact Set.disjoint_left.mp ((stages hp c n).disj (by dsimp [n]; omega) hne) hr' hs'
  have hintersects (k : ℕ) (i : Bool) (hc : c k i = p) : (U k i ∩ A).Nonempty := by
    obtain ⟨z, hz, hzA⟩ := (extendStage hp (stages hp c k)).property.2 i hc
    exact ⟨z, mem_iUnion.mpr ⟨k + 1, hz⟩, hzA⟩
  let B := Set.range (fun b : ℕ × Bool => U b.1 b.2)
  let τ := generateFrom B
  letI : TopologicalSpace S := τ
  have hb (k : ℕ) (i : Bool) : U k i ∈ B := ⟨(k, i), rfl⟩
  have basis : IsTopologicalBasis B := by
    refine ⟨?_, ?_, rfl⟩
    · rintro O₁ ⟨⟨k, i⟩, rfl⟩ O₂ ⟨⟨l, b⟩, rfl⟩ x hx
      obtain ⟨j, hj, hcx, -⟩ := hcofinal (max k l + 1) x x
      have hk : k < j := lt_of_le_of_lt (le_max_left _ _) (lt_of_lt_of_le (Nat.lt_succ_self _) hj)
      have hl : l < j := lt_of_le_of_lt (le_max_right _ _) (lt_of_lt_of_le (Nat.lt_succ_self _) hj)
      exact ⟨U j false, hb j false, hcx ▸ hcenter j false,
        subset_inter (hnest hk (hcx.symm ▸ hx.1)) (hnest hl (hcx.symm ▸ hx.2))⟩
    · apply Set.eq_univ_iff_forall.mpr
      intro x
      obtain ⟨j, -, hcx, -⟩ := hcofinal 0 x x
      exact mem_sUnion.mpr ⟨U j false, hb j false, hcx ▸ hcenter j false⟩
  refine ⟨τ, ?_, ?_, ?_⟩
  · apply t2Space_iff_nhds.mpr
    intro x y hxy
    obtain ⟨j, -, hx, hy⟩ := hcofinal 0 x y
    refine ⟨U j false, basis.mem_nhds (hb j false) (hx ▸ hcenter j false),
      U j true, basis.mem_nhds (hb j true) (hy ▸ hcenter j true), ?_⟩
    apply hsep j
    simpa only [hx, hy] using hxy
  · constructor
    rw [continuous_def]
    intro O hO
    apply isOpen_iff_mem_nhds.mpr
    intro xy hxy
    obtain ⟨V, ⟨⟨k, i⟩, rfl⟩, hV, hVO⟩ := basis.exists_subset_of_mem_open hxy hO
    obtain ⟨j, hj, h₁, h₂⟩ := hcofinal (k + 1) xy.1 xy.2
    have hN₁ := basis.mem_nhds (hb j false) (h₁ ▸ hcenter j false)
    have hN₂ := basis.mem_nhds (hb j true) (h₂ ▸ hcenter j true)
    apply Filter.mem_of_superset (prod_mem_nhds hN₁ hN₂)
    intro z hz
    apply hVO
    apply hmul (lt_of_lt_of_le (Nat.lt_succ_self k) hj) _ hz.1 hz.2
    simpa only [h₁, h₂] using hV
  · apply mem_closure_iff.mpr
    intro O hO hpO
    obtain ⟨V, ⟨⟨k, i⟩, rfl⟩, hpV, hVO⟩ := basis.exists_subset_of_mem_open hpO hO
    obtain ⟨j, hj, hcp, -⟩ := hcofinal (k + 1) p p
    obtain ⟨z, hzV, hzA⟩ := hintersects j false hcp
    exact ⟨z, hVO (hnest (lt_of_lt_of_le (Nat.lt_succ_self k) hj)
      (hcp.symm ▸ hpV) hzV), hzA⟩

theorem continuous_evaluation [TopologicalSpace S] [ContinuousMul S] (t : UnaryTerm S) :
    Continuous (fun x : S => t.eval x) := by
  induction t with
  | input => exact continuous_id
  | value s => exact continuous_const
  | product t u ht hu => exact ht.mul hu

theorem zariski_eq_markov (S : Type) [Semigroup S] [Countable S] :
    zariski S = markov S := by
  apply le_antisymm
  · intro O hO
    letI : TopologicalSpace S := zariski S
    by_contra hn
    have hC : ¬ IsClosed (Oᶜ) := fun h => hn (isClosed_compl_iff.mp h)
    obtain ⟨p, hp, hpC⟩ := Set.not_subset.mp (fun h => hC (closure_subset_iff_isClosed.mp h))
    obtain ⟨τ, ht, hm, hp'⟩ := topology_witness hp
    have hO' : IsOpen[τ] O := isOpen_sSup_iff.mp hO τ ⟨ht, hm⟩
    have hC' : IsClosed[τ] (Oᶜ) := (@isClosed_compl_iff S τ O).mpr hO'
    rw [hC'.closure_eq] at hp'
    exact hpC hp'
  · apply sSup_le
    intro τ hτ
    letI : TopologicalSpace S := τ
    letI : T2Space S := hτ.1
    letI : ContinuousMul S := hτ.2
    apply le_generateFrom
    rintro O ⟨a, b, rfl⟩
    change IsOpen {x | a.eval x = b.eval x}ᶜ
    exact (isClosed_eq (continuous_evaluation a) (continuous_evaluation b)).isOpen_compl

end OMA.X_mo_512457

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_512457.main) := by
  rintro ⟨S, m, h⟩
  letI : Semigroup S := m
  letI : Countable S := h.1
  exact h.2 (OMA.X_mo_512457.zariski_eq_markov S)
