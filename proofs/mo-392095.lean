import OMAStatements.S_mo_392095

open Filter Set Topology
open scoped BigOperators

namespace OMA.HereditaryArray

open OMA.S_mo_392095

variable {X V : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup V] [NormedSpace ℝ V]

private abbrev Rows := {r : ℕ → ℕ // StrictMono r}

private lemma closed_rows : IsClosed {r : ℕ → ℕ | StrictMono r} := by
  have heq : {r : ℕ → ℕ | StrictMono r} = ⋂ k : ℕ, {r | r k + 1 ≤ r (k + 1)} := by
    ext r
    simp only [mem_ofPred_eq, mem_iInter]
    exact ⟨fun h k => h (Nat.lt_succ_self k),
      fun h => strictMono_nat_of_lt_succ (fun k => h k)⟩
  rw [heq]
  exact isClosed_iInter (fun k => isClosed_le
    ((continuous_of_discreteTopology : Continuous (fun j : ℕ => j+1)).comp
      (continuous_apply (A := fun _ => ℕ) k))
    (continuous_apply (A := fun _ => ℕ) (k + 1)))

private def Good (x : ℕ → ℕ → X) (v : ℕ → V) (δ : ℝ) (n : ℕ) (r : ℕ → ℕ) : Prop :=
  ∀ (i : Fin (n + 1) → ℕ) (a : Fin (n + 1) → ℝ), StrictMono i →
    n ≤ i 0 → (∀ k, a k ∈ Icc (-1) 1) →
    |‖∑ k, a k • x (r k.val) (i k)‖ - ‖∑ k, a k • v (r k.val)‖| ≤ δ

private lemma good_closed (x : ℕ → ℕ → X) (v : ℕ → V) (δ : ℝ) (n : ℕ) :
    IsClosed {r : Rows | Good x v δ n r.val} := by
  rw [← isOpen_compl_iff]
  apply isOpen_iff_mem_nhds.2
  intro r hr
  refine Filter.mem_of_superset
    ((PiNat.isOpen_cylinder (fun _ => ℕ) r.val (n + 1)).preimage continuous_subtype_val |>.mem_nhds
      (PiNat.self_mem_cylinder r.val (n + 1))) ?_
  intro s hs hg
  apply hr
  simp only [mem_preimage, PiNat.mem_cylinder_iff] at hs
  intro i a hi hi₀ ha
  simpa only [hs _ (Fin.isLt _)] using hg i a hi hi₀ ha

/-- Eventual estimates on every increasing sequence of rows give uniform
estimates on all increasing extensions of some finite prefix. -/
private lemma uniform_prefix (x : ℕ → ℕ → X) (v : ℕ → V)
    (h : ∀ r : ℕ → ℕ, StrictMono r → ∃ ε, Generates (fun k => x (r k)) (fun k => v (r k)) ε)
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ (r : Rows) (p N : ℕ), ∀ s : Rows, (∀ k < p, s.val k = r.val k) →
      ∀ n ≥ N, Good x v δ n s.val := by
  have : Nonempty Rows := ⟨⟨id, strictMono_id⟩⟩
  have : TopologicalSpace.IsCompletelyPseudoMetrizableSpace Rows :=
    closed_rows.isCompletelyPseudoMetrizableSpace
  let A (N : ℕ) : Set Rows := ⋂ n, ⋂ (_ : N ≤ n), {r | Good x v δ n r.val}
  have hc (N : ℕ) : IsClosed (A N) :=
    isClosed_iInter fun _ => isClosed_iInter fun _ => good_closed _ _ _ _
  have hcover : ⋃ N, A N = univ := by
    apply eq_univ_of_forall
    intro r
    obtain ⟨ε, hε⟩ := h r.val r.property
    obtain ⟨N, hN⟩ := eventually_atTop.1 (hε.2.2.1.eventually_lt_const hδ)
    refine mem_iUnion.2 ⟨N, mem_iInter.2 fun n => mem_iInter.2 fun hn => ?_⟩
    intro i a hi hi₀ ha
    exact ((hε.2.2.2 n i a hi hi₀ ha).trans (hN n hn)).le
  obtain ⟨N, r, hr⟩ := nonempty_interior_of_iUnion_of_closed hc hcover
  have hnh : A N ∈ 𝓝 r := mem_interior_iff_mem_nhds.1 hr
  rw [nhds_subtype_eq_comap] at hnh
  obtain ⟨U, hU, hsub⟩ := Filter.mem_comap.1 hnh
  obtain ⟨B, hB, hrB, hBU⟩ := (PiNat.isTopologicalBasis_cylinders (fun _ => ℕ)).mem_nhds_iff.1 hU
  obtain ⟨f, p, rfl⟩ := hB
  refine ⟨r, p, N, fun s hs n hn => ?_⟩
  have hsf : s.val ∈ PiNat.cylinder f p := PiNat.mem_cylinder_iff.2
    (fun k hk => (hs k hk).trans (PiNat.mem_cylinder_iff.1 hrB k hk))
  exact (mem_iInter.1 (mem_iInter.1 (hsub (hBU hsf)) n)) hn

private def splice {n : ℕ} (r : ℕ → ℕ) (p : ℕ) (i : Fin (n + 1) → ℕ) (k : ℕ) : ℕ :=
  if k < p then r k
  else if hk : k < p + (n + 1) then i ⟨k - p, by omega⟩
  else i (Fin.last n) + (k - (p + n))

private lemma splice_prefix {n : ℕ} (r : ℕ → ℕ) (p : ℕ) (i : Fin (n + 1) → ℕ)
    {k : ℕ} (hk : k < p) : splice r p i k = r k := by simp [splice, hk]

private lemma splice_middle {n : ℕ} (r : ℕ → ℕ) (p : ℕ) (i : Fin (n + 1) → ℕ)
    (k : Fin (n + 1)) : splice r p i (p + k.val) = i k := by
  have hk := k.isLt
  have hlt : p + k.val < p + (n+1) := by omega
  rw [splice, if_neg (by omega), dif_pos hlt]
  exact congrArg i (Fin.ext (by simp))

private lemma splice_mono {n : ℕ} (r : ℕ → ℕ) (p : ℕ) (i : Fin (n + 1) → ℕ)
    (hr : StrictMono r) (hi : StrictMono i) (hb : ∀ k < p, r k < i 0) :
    StrictMono (splice r p i) := by
  apply strictMono_nat_of_lt_succ
  intro k
  by_cases hks : k+1 < p
  · rw [splice_prefix r p i (by omega), splice_prefix r p i hks]
    exact hr (Nat.lt_succ_self _)
  by_cases hk : k < p
  · have hs : k + 1 = p + (0 : Fin (n + 1)).val := by simp; omega
    rw [splice_prefix r p i hk, hs, splice_middle]
    exact hb k hk
  by_cases hms : k+1 < p+n+1
  · let f₀ : Fin (n + 1) := ⟨k - p, by omega⟩
    let f₁ : Fin (n + 1) := ⟨k + 1 - p, by omega⟩
    have e₀ : k = p + f₀.val := by dsimp [f₀]; omega
    have e₁ : k+1 = p + f₁.val := by dsimp [f₁]; omega
    conv_lhs => rw [e₀, splice_middle]
    conv_rhs => rw [e₁, splice_middle]
    exact hi (by change f₀.val < f₁.val; dsimp [f₀, f₁]; omega)
  by_cases hm : k < p+n+1
  · have e : k = p + (Fin.last n).val := by simp; omega
    conv_lhs => rw [e, splice_middle]
    simp only [splice, if_neg hks, dif_neg (by omega : ¬ k+1 < p+(n+1))]
    omega
  · simp only [splice, if_neg hk, if_neg hks, dif_neg (by omega : ¬ k < p+(n+1)),
      dif_neg (by omega : ¬ k+1 < p+(n+1))]
    omega

private def blockEmbedding (p n m : ℕ) (h : p + n ≤ m) : Fin (n + 1) ↪ Fin (m + 1) :=
  ⟨fun k => ⟨p + k.val, by have := k.isLt; omega⟩,
    fun i j e => Fin.ext (by have he := congrArg Fin.val e; dsimp at he; omega)⟩

private def pad {n m : ℕ} (p : ℕ) (a : Fin (n+1) → ℝ) (k : Fin (m+1)) : ℝ :=
  if h : p ≤ k.val ∧ k.val < p + n + 1 then a ⟨k.val - p, by omega⟩ else 0

private lemma pad_embed {n m : ℕ} (p : ℕ) (h : p+n ≤ m) (a : Fin (n+1) → ℝ)
    (k : Fin (n+1)) : pad (m := m) p a (blockEmbedding p n m h k) = a k := by
  have hk := k.isLt
  have he : (blockEmbedding p n m h k).val = p+k.val := rfl
  unfold pad
  rw [dif_pos (by rw [he]; omega)]
  exact congrArg a (Fin.ext (by simp [he]))

private lemma sum_pad {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W]
    {n m p : ℕ} (h : p+n ≤ m) (a : Fin (n+1) → ℝ) (f : Fin (m+1) → W) :
    (∑ k, pad p a k • f k) = ∑ k, a k • f (blockEmbedding p n m h k) := by
  classical
  let e := blockEmbedding p n m h
  have he : (∑ k ∈ Finset.univ.map e, pad p a k • f k) = ∑ k, a k • f (e k) := by
    rw [Finset.sum_map]
    exact Finset.sum_congr rfl (fun k _ => by rw [pad_embed p h])
  rw [← he]
  symm
  apply Finset.sum_subset (Finset.subset_univ _)
  intro k _ hnot
  have hk : ¬(p ≤ k.val ∧ k.val < p + n+1) := by
    intro hk
    apply hnot
    refine Finset.mem_map.2 ⟨⟨k.val-p, by omega⟩, Finset.mem_univ _, ?_⟩
    apply Fin.ext
    change p + (k.val - p) = k.val
    omega
  rw [pad, dif_neg hk, zero_smul]

private lemma diagonal_estimate (x : ℕ → ℕ → X) (v : ℕ → V)
    (hv : IsOneSpreading v)
    (h : ∀ r : ℕ → ℕ, StrictMono r → ∃ ε, Generates (fun k => x (r k)) (fun k => v (r k)) ε)
    {δ : ℝ} (hδ : 0 < δ) (n : ℕ) :
    ∃ B : ℕ, ∀ (i : Fin (n + 1) → ℕ) (a : Fin (n + 1) → ℝ),
      StrictMono i → B ≤ i 0 → (∀ k, a k ∈ Icc (-1) 1) →
      |‖∑ k, a k • x (i k) (i k)‖ - ‖∑ k, a k • v k.val‖| ≤ δ := by
  obtain ⟨r, p, N, hr⟩ := uniform_prefix x v h hδ
  let m := max N (p+n)
  have hm : p+n ≤ m := le_max_right _ _
  refine ⟨max (r.val p) (m+p), ?_⟩
  intro i a hi hB ha
  have hrow : ∀ k < p, r.val k < i 0 :=
    fun k hk => (r.property hk).trans_le ((le_max_left _ _).trans hB)
  have hcol : ∀ k < p, m + k < i 0 := by
    intro k hk
    have := (le_max_right (r.val p) (m+p)).trans hB
    omega
  let s : Rows := ⟨splice r.val p i, splice_mono r.val p i r.property hi hrow⟩
  let I (k : Fin (m+1)) : ℕ := splice (fun k => m+k) p i k.val
  have hs : ∀ k < p, s.val k = r.val k := fun _ hk => splice_prefix r.val p i hk
  have hI : StrictMono I :=
    (splice_mono (fun k => m+k) p i (fun _ _ hlt => Nat.add_lt_add_left hlt _) hi hcol).comp
      (fun _ _ hlt => hlt)
  have hI0 : m ≤ I 0 := by
    change m ≤ splice (fun k => m+k) p i 0
    by_cases hp : 0 < p
    · rw [splice_prefix _ _ _ hp]
      omega
    · have e : p = 0 := by omega
      subst p
      simpa [splice, Nat.zero_lt_succ] using (le_max_right (r.val 0) (m+0)).trans hB
  have ha' (k : Fin (m+1)) : pad p a k ∈ Icc (-1) 1 := by
    unfold pad
    split
    · exact ha _
    · norm_num
  have he := hr s hs m (le_max_left _ _) I (pad p a) hI hI0 ha'
  rw [sum_pad hm a (fun k => x (s.val k.val) (I k)),
    sum_pad hm a (fun k => v (s.val k.val))] at he
  have hx (k : Fin (n+1)) :
      x (s.val (blockEmbedding p n m hm k).val) (I (blockEmbedding p n m hm k)) =
        x (i k) (i k) := by
    change x (splice r.val p i (p+k.val)) (splice (fun k => m+k) p i (p+k.val)) =
      x (i k) (i k)
    rw [splice_middle, splice_middle]
  have hv' (k : Fin (n+1)) : v (s.val (blockEmbedding p n m hm k).val) = v (i k) := by
    change v (splice r.val p i (p+k.val)) = v (i k)
    rw [splice_middle]
  simpa only [hx, hv', hv (n+1) i a hi] using he

private def stretch (B : ℕ → ℕ) : ℕ → ℕ
  | 0 => B 0
  | n+1 => max (B (n+1)) (stretch B n + 1)

private lemma stretch_mono (B : ℕ → ℕ) : StrictMono (stretch B) :=
  strictMono_nat_of_lt_succ fun _ => (Nat.lt_succ_self _).trans_le (le_max_right _ _)

private lemma le_stretch (B : ℕ → ℕ) (n : ℕ) : B n ≤ stretch B n := by
  cases n with
  | zero => exact le_rfl
  | succ n => exact le_max_left _ _

private lemma spreading_of_rows (M : ℝ) (x : ℕ → ℕ → X) (v : ℕ → V) (ε : ℕ → ℝ)
    (hε : Generates x v ε) (hv : IsOneSpreading v)
    (h : ∀ r : ℕ → ℕ, StrictMono r → IsBasicArray M (fun k => x (r k)) ∧
      ∃ η, Generates (fun k => x (r k)) (fun k => v (r k)) η) :
    IsSpreadingModel X v := by
  have hgen (r : ℕ → ℕ) (hr : StrictMono r) : ∃ η,
      Generates (fun k => x (r k)) (fun k => v (r k)) η := (h r hr).2
  have he (n : ℕ) : 0 < ε n := hε.2.1 n
  choose B hB using fun n => diagonal_estimate x v hv hgen (half_pos (he n)) n
  let j := stretch B
  have hj : StrictMono j := stretch_mono B
  let u (k : ℕ) := x (j k) (j k)
  have hu : IsNormalizedBasic M u := (h j hj).1.2 j hj
  refine ⟨M, u, ε, hu, hε.1, he, hε.2.2.1, ?_⟩
  intro n i a hi hi0 ha
  have hcol : B n ≤ j (i 0) := (le_stretch B n).trans (hj.monotone hi0)
  exact lt_of_le_of_lt (hB n (j ∘ i) a (hj.comp hi) hcol ha) (half_lt_self (he n))

end OMA.HereditaryArray

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_392095.main) := by
  rintro ⟨X, V, gX, gV, sX, sV, _, _, M, C, x, v, ε, _, _, _, hε, hv, hrows, hn⟩
  let _ := gX
  let _ := gV
  let _ := sX
  let _ := sV
  apply hn (OMA.HereditaryArray.spreading_of_rows M x v ε hε hv ?_)
  intro r hr
  obtain ⟨hb, η, _, hg⟩ := hrows r hr
  exact ⟨hb, η, hg⟩
