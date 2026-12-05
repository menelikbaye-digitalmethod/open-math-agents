import OMAStatements.S_mo_431630

namespace OMA.MO431630Aux

abbrev K : Type := {y : ℕ → ℕ // ∀ n, ∃ m, n ≤ m ∧ y m ≠ 0}

def Bdd (A : Set K) : Prop := ∃ g : ℕ → ℕ, ∀ k ∈ A, ∀ j, k.1 j ≤ g j

def T : TopologicalSpace (Set K) where
  IsOpen U := ∀ s ∈ U, ∃ A : Set K, Bdd A ∧ A ⊆ s ∧ ∀ s' : Set K, A ⊆ s' → s' ∈ U
  isOpen_univ := fun s _ => ⟨∅, ⟨fun _ => 0, fun k hk => by simp at hk⟩, Set.empty_subset _,
    fun _ _ => Set.mem_univ _⟩
  isOpen_inter := by
    intro U V hU hV s hs
    obtain ⟨A, ⟨g, hg⟩, hAs, hA⟩ := hU s hs.1
    obtain ⟨B, ⟨h, hh⟩, hBs, hB⟩ := hV s hs.2
    refine ⟨A ∪ B, ⟨fun j => g j + h j, ?_⟩, Set.union_subset hAs hBs,
      fun s' hs' => ⟨hA s' (fun x hx => hs' (Or.inl hx)), hB s' (fun x hx => hs' (Or.inr hx))⟩⟩
    rintro k (hk | hk) j
    · exact le_trans (hg k hk j) (Nat.le_add_right _ _)
    · exact le_trans (hh k hk j) (Nat.le_add_left _ _)
  isOpen_sUnion := by
    intro W h s hs
    obtain ⟨U, hU, hsU⟩ := hs
    obtain ⟨A, hA, hAs, hA'⟩ := h U hU s hsU
    exact ⟨A, hA, hAs, fun s' hs' => ⟨U, hU, hA' s' hs'⟩⟩

theorem isOpen_up (A : Set K) (hA : Bdd A) : @IsOpen (Set K) T {s : Set K | A ⊆ s} := by
  intro s hs
  exact ⟨A, hA, hs, fun _ h => h⟩

def cc : ℕ × K ≃ K where
  toFun p := ⟨fun j => if j = 0 then p.1 else p.2.1 (j - 1), fun n => by
    obtain ⟨m, hm, hm'⟩ := p.2.2 n
    refine ⟨m + 1, by omega, ?_⟩
    show (if m + 1 = 0 then p.1 else p.2.1 (m + 1 - 1)) ≠ 0
    rw [if_neg (by omega), Nat.add_sub_cancel]
    exact hm'⟩
  invFun y := (y.1 0, ⟨fun j => y.1 (j + 1), fun n => by
    obtain ⟨m, hm, hm'⟩ := y.2 (n + 1)
    refine ⟨m - 1, by omega, ?_⟩
    show y.1 (m - 1 + 1) ≠ 0
    rwa [show m - 1 + 1 = m by omega]⟩)
  left_inv p := by
    rcases p with ⟨n, x⟩
    refine Prod.ext ?_ ?_
    · simp
    · apply Subtype.ext
      funext j
      simp
  right_inv y := by
    apply Subtype.ext
    funext j
    rcases j with _ | j <;> simp

def tF (p : ℕ × K) : ℕ → ℕ := fun j =>
  if j < p.1 then 0 else if j = p.1 then p.2.1 0 + 1 else p.2.1 (j - p.1)

theorem tF_mem (p : ℕ × K) : ∀ n, ∃ m, n ≤ m ∧ tF p m ≠ 0 := by
  intro n
  obtain ⟨m, hm, hm'⟩ := p.2.2 n
  refine ⟨m + p.1, by omega, ?_⟩
  unfold tF
  rcases Nat.eq_zero_or_pos m with h | h
  · subst h
    simp
  · have h1 : ¬ (m + p.1 < p.1) := by omega
    have h2 : ¬ (m + p.1 = p.1) := by omega
    rw [if_neg h1, if_neg h2, Nat.add_sub_cancel]
    exact hm'

theorem ex_nz (y : K) : ∃ m, y.1 m ≠ 0 := by
  obtain ⟨m, -, h⟩ := y.2 0
  exact ⟨m, h⟩

def fz (y : K) : ℕ := Nat.find (ex_nz y)

def tInvF (y : K) : ℕ × K :=
  (fz y, ⟨fun j => if j = 0 then y.1 (fz y) - 1 else y.1 (fz y + j), fun n => by
    obtain ⟨m, hm, hm'⟩ := y.2 (fz y + n + 1)
    refine ⟨m - fz y, by omega, ?_⟩
    have h1 : m - fz y ≠ 0 := by omega
    show (if m - fz y = 0 then y.1 (fz y) - 1 else y.1 (fz y + (m - fz y))) ≠ 0
    rw [if_neg h1, show fz y + (m - fz y) = m by omega]
    exact hm'⟩)

theorem fz_tF (p : ℕ × K) : fz ⟨tF p, tF_mem p⟩ = p.1 := by
  unfold fz
  rw [Nat.find_eq_iff]
  constructor
  · simp [tF]
  · intro n hn
    simp [tF, hn]

def tau : ℕ × K ≃ K where
  toFun p := ⟨tF p, tF_mem p⟩
  invFun := tInvF
  left_inv p := by
    rcases p with ⟨i, x⟩
    have h := fz_tF (i, x)
    show tInvF ⟨tF (i, x), tF_mem (i, x)⟩ = (i, x)
    refine Prod.ext h (Subtype.ext (funext fun j => ?_))
    show (if j = 0 then tF (i, x) (fz ⟨tF (i, x), tF_mem (i, x)⟩) - 1
      else tF (i, x) (fz ⟨tF (i, x), tF_mem (i, x)⟩ + j)) = x.1 j
    rw [h]
    rcases j with _ | j
    · simp [tF]
    · simp only [tF]
      rw [if_neg (by omega), if_neg (by omega), if_neg (by omega),
        show i + (j + 1) - i = j + 1 by omega]
  right_inv y := by
    apply Subtype.ext
    funext j
    have hi : y.1 (fz y) ≠ 0 := Nat.find_spec (ex_nz y)
    have hmin : ∀ n < fz y, y.1 n = 0 := fun n hn => by
      have := Nat.find_min (ex_nz y) hn
      simpa using this
    show tF (tInvF y) j = y.1 j
    show (if j < fz y then 0 else if j = fz y then
      (if (0:ℕ) = 0 then y.1 (fz y) - 1 else y.1 (fz y + 0)) + 1
      else (if j - fz y = 0 then y.1 (fz y) - 1 else y.1 (fz y + (j - fz y)))) = y.1 j
    by_cases h1 : j < fz y
    · rw [if_pos h1, hmin j h1]
    · rw [if_neg h1]
      by_cases h2 : j = fz y
      · rw [if_pos h2, if_pos rfl, h2]
        omega
      · rw [if_neg h2, if_neg (by omega), show fz y + (j - fz y) = j by omega]

def e : ℕ × K ≃ ℕ × K := tau.trans cc.symm

theorem tF_le (i : ℕ) (x : K) (m : ℕ) (g : ℕ → ℕ) (hg : ∀ j, x.1 j ≤ g j) (him : i ≤ m) :
    tF (i, x) m ≤ g (m - i) + 1 := by
  unfold tF
  dsimp only
  by_cases h1 : m < i
  · omega
  · rw [if_neg h1]
    by_cases h2 : m = i
    · rw [if_pos h2]
      subst h2
      rw [Nat.sub_self]
      have := hg 0
      omega
    · rw [if_neg h2]
      have := hg (m - i)
      omega

theorem tF_le_G (g : ℕ → ℕ → ℕ) (i : ℕ) (x : K) (hx : ∀ j, x.1 j ≤ g i j) (m : ℕ) :
    tF (i, x) m ≤ (Finset.range (m + 1)).sum (fun l => g l (m - l) + 1) := by
  by_cases him : i ≤ m
  · refine le_trans (tF_le i x m (g i) hx him) ?_
    exact Finset.single_le_sum (f := fun l => g l (m - l) + 1) (fun _ _ => Nat.zero_le _)
      (Finset.mem_range.2 (by omega))
  · have : tF (i, x) m = 0 := by
      unfold tF
      dsimp only
      rw [if_pos (by omega)]
    rw [this]
    exact Nat.zero_le _

theorem P1 (A : ℕ → Set K) (hA : ∀ i, Bdd (A i)) : ∃ N : ℕ, ∃ g : ℕ → ℕ,
    ∀ i, ∀ k ∈ A i, (e (i, k)).1 < N ∧ ∀ j, (e (i, k)).2.1 j ≤ g j := by
  choose g hg using hA
  refine ⟨(Finset.range (0 + 1)).sum (fun l => g l (0 - l) + 1) + 1,
    fun j => (Finset.range (j + 1 + 1)).sum (fun l => g l (j + 1 - l) + 1),
    fun i k hk => ⟨?_, fun j => ?_⟩⟩
  · have := tF_le_G g i k (hg i k hk) 0
    show tF (i, k) 0 < _
    omega
  · exact tF_le_G g i k (hg i k hk) (j + 1)

theorem P2 (j : ℕ) (A : Set K) (hA : Bdd A) (i : ℕ) :
    Bdd {k | ∃ a ∈ A, e.symm (j, a) = (i, k)} := by
  obtain ⟨g, hg⟩ := hA
  refine ⟨fun l => j + g (i + l - 1), ?_⟩
  rintro k ⟨a, ha, hea⟩ l
  change tInvF (cc (j, a)) = (i, k) at hea
  have h1 : fz (cc (j, a)) = i := congrArg Prod.fst hea
  have h2 : k.1 l = (tInvF (cc (j, a))).2.1 l := by rw [hea]
  have hz : ∀ m, (cc (j, a)).1 m ≤ j + g (m - 1) := by
    intro m
    show (if m = 0 then j else a.1 (m - 1)) ≤ _
    by_cases hm : m = 0
    · rw [if_pos hm]
      omega
    · rw [if_neg hm]
      have := hg a ha (m - 1)
      omega
  rw [h2]
  show (if l = 0 then (cc (j, a)).1 (fz (cc (j, a))) - 1 else (cc (j, a)).1 (fz (cc (j, a)) + l)) ≤ _
  rw [h1]
  by_cases hl : l = 0
  · rw [if_pos hl]
    subst hl
    have := hz i
    show (cc (j, a)).1 i - 1 ≤ j + g (i + 0 - 1)
    rw [Nat.add_zero]
    omega
  · rw [if_neg hl]
    exact hz (i + l)

def Phi : (ℕ → Set K) ≃ (ℕ → Set K) where
  toFun f i := {k | (e (i, k)).2 ∈ f (e (i, k)).1}
  invFun g j := {k | (e.symm (j, k)).2 ∈ g (e.symm (j, k)).1}
  left_inv f := by
    funext j
    ext k
    simp
  right_inv g := by
    funext i
    ext k
    simp

theorem cont1 : @Continuous (ℕ → Set K) (ℕ → Set K)
    (@Pi.topologicalSpace ℕ (fun _ => Set K) (fun _ => T))
    (TopologicalSpace.generateFrom {s : Set (ℕ → Set K) | ∃ U : ℕ → Set (Set K),
      (∀ i, @IsOpen (Set K) T (U i)) ∧ s = Set.pi Set.univ U}) Phi := by
  letI : TopologicalSpace (Set K) := T
  apply continuous_generateFrom_iff.2
  rintro s ⟨U, hU, rfl⟩
  rw [isOpen_iff_forall_mem_open]
  intro f hf
  have hf' : ∀ i, Phi f i ∈ U i := fun i => hf i (Set.mem_univ i)
  have hU' : ∀ i, ∀ s ∈ U i, ∃ A : Set K, Bdd A ∧ A ⊆ s ∧ ∀ s' : Set K, A ⊆ s' → s' ∈ U i := hU
  choose A hAb hAs hAU using fun i => hU' i (Phi f i) (hf' i)
  obtain ⟨N, g, hNg⟩ := P1 A hAb
  let B : ℕ → Set K := fun j => {k | ∃ i, ∃ a ∈ A i, e (i, a) = (j, k)}
  have hB : ∀ j, Bdd (B j) := by
    intro j
    refine ⟨g, ?_⟩
    rintro k ⟨i, a, ha, hea⟩ l
    have := (hNg i a ha).2 l
    rw [hea] at this
    exact this
  refine ⟨⋂ j ∈ Finset.range N, (fun h : ℕ → Set K => h j) ⁻¹' {s | B j ⊆ s}, ?_, ?_, ?_⟩
  · intro f' hf' i _
    apply hAU i
    intro a ha
    show (e (i, a)).2 ∈ f' (e (i, a)).1
    have hlt := (hNg i a ha).1
    have hmem := Set.mem_iInter₂.1 hf' (e (i, a)).1 (Finset.mem_range.2 hlt)
    exact hmem ⟨i, a, ha, rfl⟩
  · apply isOpen_biInter_finset
    intro j _
    exact (continuous_apply j).isOpen_preimage _ (isOpen_up (B j) (hB j))
  · apply Set.mem_iInter₂.2
    intro j _
    rintro k ⟨i, a, ha, hea⟩
    have := hAs i ha
    show k ∈ f j
    have h' : (e (i, a)).2 ∈ f (e (i, a)).1 := this
    rw [hea] at h'
    exact h'

theorem cont2 : @Continuous (ℕ → Set K) (ℕ → Set K)
    (TopologicalSpace.generateFrom {s : Set (ℕ → Set K) | ∃ U : ℕ → Set (Set K),
      (∀ i, @IsOpen (Set K) T (U i)) ∧ s = Set.pi Set.univ U})
    (@Pi.topologicalSpace ℕ (fun _ => Set K) (fun _ => T)) Phi.symm := by
  letI : TopologicalSpace (Set K) := T
  letI tb : TopologicalSpace (ℕ → Set K) := TopologicalSpace.generateFrom
    {s : Set (ℕ → Set K) | ∃ U : ℕ → Set (Set K), (∀ i, IsOpen (U i)) ∧ s = Set.pi Set.univ U}
  apply continuous_pi
  intro j
  rw [continuous_def]
  intro U hU
  have hU' : ∀ s ∈ U, ∃ A : Set K, Bdd A ∧ A ⊆ s ∧ ∀ s' : Set K, A ⊆ s' → s' ∈ U := hU
  rw [isOpen_iff_forall_mem_open]
  intro g hg
  obtain ⟨A, hAb, hAs, hAU⟩ := hU' _ hg
  let C : ℕ → Set K := fun i => {k | ∃ a ∈ A, e.symm (j, a) = (i, k)}
  refine ⟨Set.pi Set.univ (fun i => {s | C i ⊆ s}), ?_, ?_, ?_⟩
  · intro g' hg'
    apply hAU
    intro a ha
    show (e.symm (j, a)).2 ∈ g' (e.symm (j, a)).1
    exact hg' (e.symm (j, a)).1 (Set.mem_univ _) ⟨a, ha, rfl⟩
  · apply TopologicalSpace.isOpen_generateFrom_of_mem
    exact ⟨fun i => {s | C i ⊆ s}, fun i => isOpen_up _ (P2 j A hAb i), rfl⟩
  · intro i _
    rintro k ⟨a, ha, hea⟩
    have h' : (e.symm (j, a)).2 ∈ g (e.symm (j, a)).1 := hAs ha
    rw [hea] at h'
    exact h'

end OMA.MO431630Aux

open OMA.MO431630Aux in
theorem OMA.solution : type_of% @OMA.S_mo_431630.main := by
  refine ⟨Set K, ℕ, T, ?_⟩
  refine ⟨inferInstance, ?_, ?_⟩
  swap
  · exact ⟨@Homeomorph.mk (ℕ → Set K) (ℕ → Set K)
      (@Pi.topologicalSpace ℕ (fun _ => Set K) (fun _ => T))
      (TopologicalSpace.generateFrom {s : Set (ℕ → Set K) | ∃ U : ℕ → Set (Set K),
        (∀ i, @IsOpen (Set K) T (U i)) ∧ s = Set.pi Set.univ U}) Phi cont1 cont2⟩
  intro h
  let k0 : K := ⟨fun _ => 1, fun n => ⟨n, le_refl n, one_ne_zero⟩⟩
  have hop : @IsOpen (Set K) T {s : Set K | {k0} ⊆ s} := isOpen_up _ ⟨fun _ => 1, by
    intro k hk j
    rw [Set.mem_singleton_iff.1 hk]⟩
  rw [h, TopologicalSpace.isOpen_top_iff] at hop
  rcases hop with h0 | h0
  · have : (Set.univ : Set K) ∈ {s : Set K | {k0} ⊆ s} := Set.subset_univ _
    rw [h0] at this
    exact this
  · have : (∅ : Set K) ∈ {s : Set K | {k0} ⊆ s} := by rw [h0]; exact Set.mem_univ _
    exact this rfl
