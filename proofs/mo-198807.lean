import OMAStatements.S_mo_198807
import Mathlib

namespace ZetaAux

open PiNat

/-- Every open set around `w` contains a cylinder around `w`. -/
lemma exists_cyl {V : Set (ℕ → Bool)} (hV : IsOpen V) {w : ℕ → Bool} (hw : w ∈ V) :
    ∃ m, cylinder w m ⊆ V := by
  obtain ⟨v, ⟨z, n, rfl⟩, hwv, hvV⟩ :=
    (isTopologicalBasis_cylinders (fun _ : ℕ => Bool)).exists_subset_of_mem_open hw hV
  refine ⟨n, ?_⟩
  rw [mem_cylinder_iff_eq] at hwv
  rw [hwv]; exact hvV

lemma key_list {V : Set (ℕ → Bool)} (hVo : IsOpen V) (hVd : Dense V) (N : ℕ) :
    ∀ L : List (ℕ → Bool), ∃ (M : ℕ) (t : ℕ → Bool), ∀ p ∈ L, ∀ y : ℕ → Bool,
      (∀ i < N, y i = p i) → (∀ i, N ≤ i → i < M → y i = t i) → y ∈ V := by
  intro L
  induction L with
  | nil => exact ⟨0, fun _ => false, by simp⟩
  | cons p L ih =>
    obtain ⟨M, t, ht⟩ := ih
    set z : ℕ → Bool := fun i => if i < N then p i else t i with hz
    obtain ⟨w, hwC, hwV⟩ := hVd.inter_open_nonempty (cylinder z (max M N))
      (isOpen_cylinder _ _ _) ⟨z, self_mem_cylinder _ _⟩
    obtain ⟨m, hm⟩ := exists_cyl hVo hwV
    rw [mem_cylinder_iff] at hwC
    refine ⟨max m (max M N), w, ?_⟩
    intro p' hp' y h1 h2
    rcases List.mem_cons.1 hp' with rfl | hp'
    · apply hm
      rw [mem_cylinder_iff]
      intro i hi
      by_cases hiN : i < N
      · rw [h1 i hiN, hwC i (lt_of_lt_of_le hiN (le_max_right _ _))]
        simp [hz, hiN]
      · exact h2 i (not_lt.1 hiN) (lt_of_lt_of_le hi (le_max_left _ _))
    · apply ht p' hp' y h1
      intro i hNi hiM
      rw [h2 i hNi (lt_of_lt_of_le hiM (le_trans (le_max_left _ _) (le_max_right _ _))),
        hwC i (lt_of_lt_of_le hiM (le_max_left _ _))]
      simp [hz, not_lt.2 hNi]

lemma key {V : Set (ℕ → Bool)} (hVo : IsOpen V) (hVd : Dense V) (N : ℕ) :
    ∃ (M : ℕ) (t : ℕ → Bool), N < M ∧
      ∀ y : ℕ → Bool, (∀ i, N ≤ i → i < M → y i = t i) → y ∈ V := by
  let ext : (Fin N → Bool) → (ℕ → Bool) := fun s i => if h : i < N then s ⟨i, h⟩ else false
  obtain ⟨M, t, ht⟩ := key_list hVo hVd N ((Finset.univ : Finset (Fin N → Bool)).toList.map ext)
  refine ⟨max M (N + 1), t, by omega, ?_⟩
  intro y hy
  apply ht (ext fun j => y j)
  · simp
  · intro i hi
    simp [ext, hi]
  · intro i h1 h2
    exact hy i h1 (lt_of_lt_of_le h2 (le_max_left _ _))

end ZetaAux

theorem OMA.solution : type_of% @OMA.S_mo_198807.main := by
  intro G hG
  unfold IsMeagre at hG
  rw [compl_compl, mem_residual_iff] at hG
  obtain ⟨S, hSo, hSd, hSc, hSG⟩ := hG
  obtain ⟨U, hU⟩ := (hSc.insert Set.univ).exists_eq_range (Set.insert_nonempty _ _)
  have hUmem : ∀ k, U k = Set.univ ∨ U k ∈ S := by
    intro k
    have : U k ∈ insert Set.univ S := by rw [hU]; exact ⟨k, rfl⟩
    exact this
  have hUo : ∀ k, IsOpen (U k) := fun k => by
    rcases hUmem k with h | h
    · rw [h]; exact isOpen_univ
    · exact hSo _ h
  have hUd : ∀ k, Dense (U k) := fun k => by
    rcases hUmem k with h | h
    · rw [h]; exact dense_univ
    · exact hSd _ h
  have hUG : ∀ y, (∀ k, y ∈ U k) → y ∈ G := by
    intro y hy
    apply hSG
    intro s hs
    have : s ∈ insert Set.univ S := Set.mem_insert_of_mem _ hs
    rw [hU] at this
    obtain ⟨k, rfl⟩ := this
    exact hy k
  choose Mf tf hMf using fun (k N : ℕ) => ZetaAux.key (hUo (k / 2)) (hUd (k / 2)) N
  let n : ℕ → ℕ := fun k => Nat.rec 0 (fun k nk => Mf k nk) k
  have hn0 : n 0 = 0 := rfl
  have hnS : ∀ k, n (k + 1) = Mf k (n k) := fun k => rfl
  have hmono : StrictMono n := strictMono_nat_of_lt_succ fun k => by
    rw [hnS]; exact (hMf k (n k)).1
  have hex : ∀ i, ∃ k, i < n (k + 1) := fun i => ⟨i, by
    have : i + 1 ≤ n (i + 1) := hmono.id_le (i + 1); omega⟩
  let kof : ℕ → ℕ := fun i => Nat.find (hex i)
  have hkof : ∀ i k, n k ≤ i → i < n (k + 1) → kof i = k := by
    intro i k h1 h2
    rw [Nat.find_eq_iff]
    refine ⟨h2, fun k' hk' h3 => ?_⟩
    have := hmono.monotone (show k' + 1 ≤ k by omega)
    omega
  let x : ℕ → Bool := fun i => tf (kof i) (n (kof i)) i
  have hx : ∀ i k, n k ≤ i → i < n (k + 1) → x i = tf k (n k) i := by
    intro i k h1 h2
    simp only [x, hkof i k h1 h2]
  let A₀ : Set ℕ := {i | ∃ k, n (2 * k) ≤ i ∧ i < n (2 * k + 1)}
  refine ⟨A₀, A₀ᶜ, {i | i ∈ A₀ ∧ x i = true}, {i | i ∈ A₀ᶜ ∧ x i = true},
    Set.union_compl_self _, Set.inter_compl_self _, fun i h => h.1, fun i h => h.1, ?_⟩
  intro A hA
  apply hUG
  intro j
  rcases hA with hA | hA
  · have := (hMf (2 * j) (n (2 * j))).2 A (fun i h1 h2 => by
      have hiA : i ∈ A₀ := ⟨j, h1, by rw [hnS]; exact h2⟩
      rw [← hx i (2 * j) h1 h2]
      have := Set.ext_iff.1 hA i
      simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, hiA, and_true, true_and] at this
      exact Bool.eq_iff_iff.2 this)
    simpa using this
  · have := (hMf (2 * j + 1) (n (2 * j + 1))).2 A (fun i h1 h2 => by
      have hiA : i ∈ A₀ᶜ := by
        rintro ⟨m, hm1, hm2⟩
        rw [← hnS] at h2
        rcases le_or_gt (2 * m + 1) (2 * j + 1) with h | h
        · have := hmono.monotone h; omega
        · have := hmono.monotone (show 2 * j + 1 + 1 ≤ 2 * m by omega); omega
      rw [← hx i (2 * j + 1) h1 h2]
      have := Set.ext_iff.1 hA i
      simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, hiA, and_true, true_and] at this
      exact Bool.eq_iff_iff.2 this)
    have e : (2 * j + 1) / 2 = j := by omega
    rw [e] at this
    exact this
