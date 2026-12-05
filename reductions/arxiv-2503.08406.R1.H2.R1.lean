import OMAReductions.R_arxiv_2503_08406_R1

-- Reduction arxiv-2503.08406.R1.H2.R1 of step arxiv-2503.08406.R1.H2
-- Credit: @joe-salamy-2
-- H2 is Conjecture 1.4 of Frankl-Wang, arXiv:2503.08406 (2-resilient 3-graphs with matching
-- number s have at most (3s+2).choose 3 edges); it is open for s >= 3 and proved for s = 2 there.
-- The boundary case n = 3s+3 is proved below from scratch (no resilience needed), by double
-- counting permutations whose three consecutive blocks are edges. What remains is split into
-- Frankl's k=3 Erdos Matching Theorem (Theorem 1.2 of the paper) in the range where its second
-- term does not exceed the target (H1), and the large-n regime (H2), where the Erdos Matching
-- extremal family (all triples meeting a fixed s-set) has too many edges but is not 2-resilient.

open Finset

namespace PermBoundary

noncomputable section

/-- The three positions (in `Fin (3*s+3)`) occupied by the `i`-th block. -/
private def posFun (s : ℕ) (i : Fin (s + 1)) (k : Fin 3) : Fin (3 * s + 3) :=
  ⟨3 * (i : ℕ) + (k : ℕ), by omega⟩

/-- The set of positions of the `i`-th block. -/
private def pos (s : ℕ) (i : Fin (s + 1)) : Finset (Fin (3 * s + 3)) :=
  (univ : Finset (Fin 3)).image (posFun s i)

lemma mem_posFun {s : ℕ} {i : Fin (s + 1)} {k : Fin 3} :
    (posFun s i k : ℕ) = 3 * (i : ℕ) + (k : ℕ) := rfl

lemma mem_pos {s : ℕ} {i : Fin (s + 1)} {x : Fin (3 * s + 3)} :
    x ∈ pos s i ↔ ∃ k : Fin 3, (x : ℕ) = 3 * (i : ℕ) + (k : ℕ) := by
  rw [pos]
  simp only [Finset.mem_image, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨k, hk⟩
    refine ⟨k, ?_⟩
    have hval : 3 * (i : ℕ) + (k : ℕ) = (x : ℕ) := by
      have := congrArg Fin.val hk
      simpa [posFun] using this
    omega
  · rintro ⟨k, hk⟩
    exact ⟨k, Fin.ext (by simp only [posFun]; omega)⟩

lemma pos_card (s : ℕ) (i : Fin (s + 1)) : (pos s i).card = 3 := by
  have hinj : Function.Injective (posFun s i) := by
    intro a b hab
    have := congrArg Fin.val hab
    simp only [posFun] at this
    exact Fin.ext (by omega)
  rw [pos, Finset.card_image_of_injective _ hinj]
  simp

lemma pos_injective (s : ℕ) : Function.Injective (pos s) := by
  intro i j hij
  have hmem : (⟨3 * (i : ℕ), by omega⟩ : Fin (3 * s + 3)) ∈ pos s j := by
    rw [← hij]
    rw [mem_pos]
    exact ⟨0, by simp⟩
  rw [mem_pos] at hmem
  obtain ⟨k, hk⟩ := hmem
  change 3 * (i : ℕ) = 3 * (j : ℕ) + (k : ℕ) at hk
  have hklt : (k : ℕ) < 3 := k.isLt
  exact Fin.ext (by omega)

lemma pos_disjoint (s : ℕ) {i j : Fin (s + 1)} (h : i ≠ j) :
    Disjoint (pos s i) (pos s j) := by
  rw [Finset.disjoint_left]
  intro x hx hy
  rw [mem_pos] at hx hy
  obtain ⟨k, hk⟩ := hx
  obtain ⟨l, hl⟩ := hy
  have hklt : (k : ℕ) < 3 := k.isLt
  have hllt : (l : ℕ) < 3 := l.isLt
  have : (i : ℕ) = (j : ℕ) := by omega
  exact h (Fin.ext this)

/-- The `i`-th block of a permutation `σ`: the set of images of the three positions. -/
private def blk (s : ℕ) (σ : Equiv.Perm (Fin (3 * s + 3))) (i : Fin (s + 1)) :
    Finset (Fin (3 * s + 3)) :=
  (pos s i).map σ.toEmbedding

lemma blk_card (s : ℕ) (σ : Equiv.Perm (Fin (3 * s + 3))) (i : Fin (s + 1)) :
    (blk s σ i).card = 3 := by
  rw [blk, Finset.card_map, pos_card]

lemma blk_injective (s : ℕ) (σ : Equiv.Perm (Fin (3 * s + 3))) :
    Function.Injective (blk s σ) := by
  intro i j h
  have h' : (pos s i).map σ.toEmbedding = (pos s j).map σ.toEmbedding := h
  exact pos_injective s (Finset.map_injective σ.toEmbedding h')

lemma blk_disjoint (s : ℕ) (σ : Equiv.Perm (Fin (3 * s + 3))) {i j : Fin (s + 1)}
    (h : i ≠ j) : Disjoint (blk s σ i) (blk s σ j) :=
  (Finset.disjoint_map σ.toEmbedding).mpr (pos_disjoint s h)

lemma blk_mul (s : ℕ) (τ σ : Equiv.Perm (Fin (3 * s + 3))) (i : Fin (s + 1)) :
    blk s (τ * σ) i = (blk s σ i).map τ.toEmbedding := by
  have hemb : ((τ * σ).toEmbedding : Fin (3 * s + 3) ↪ Fin (3 * s + 3)) =
      σ.toEmbedding.trans τ.toEmbedding := by
    ext x
    simp [Equiv.Perm.mul_apply]
  rw [blk, blk, Finset.map_map, hemb]

/-- The base index `0`. -/
private def ibase (s : ℕ) : Fin (s + 1) := ⟨0, Nat.succ_pos s⟩

/-- The base block `pos 0`. -/
private def ebase (s : ℕ) : Finset (Fin (3 * s + 3)) := pos s (ibase s)

/-- Permutations whose `i`-th block is exactly `e`. -/
private abbrev Fib (s : ℕ) (i : Fin (s + 1)) (e : Finset (Fin (3 * s + 3))) : Type _ :=
  {σ : Equiv.Perm (Fin (3 * s + 3)) // blk s σ i = e}

/-- The (common) cardinality of the fibres of the block map. -/
private def J (s : ℕ) : ℕ := by
  classical
  exact Fintype.card (Fib s (ibase s) (ebase s))

/-- All fibres of the block map have the same cardinality. -/
lemma fib_card_eq (s : ℕ) {i j : Fin (s + 1)} {e f : Finset (Fin (3 * s + 3))}
    (he : e.card = 3) (hf : f.card = 3) :
    Fintype.card (Fib s i e) = Fintype.card (Fib s j f) := by
  classical
  obtain ⟨ρ, hρ⟩ :=
    Equiv.Perm.exists_map_finset_eq (pos s j) (pos s i) (by rw [pos_card, pos_card])
  obtain ⟨τ, hτ⟩ := Equiv.Perm.exists_map_finset_eq e f (by rw [he, hf])
  have hcalc : ∀ σ : Equiv.Perm (Fin (3 * s + 3)),
      blk s (τ * σ * ρ) j = (blk s σ i).map τ.toEmbedding := by
    intro σ
    rw [mul_assoc, blk_mul, blk_mul]
    simp only [blk]
    rw [hρ]
  let Φ : Equiv.Perm (Fin (3 * s + 3)) ≃ Equiv.Perm (Fin (3 * s + 3)) :=
    { toFun := fun σ => τ * σ * ρ
      invFun := fun σ => τ⁻¹ * σ * ρ⁻¹
      left_inv := by intro σ; group
      right_inv := by intro σ; group }
  have hΦ : ∀ σ, Φ σ = τ * σ * ρ := fun σ => rfl
  have hiff : ∀ σ, (blk s σ i = e) ↔ (blk s (Φ σ) j = f) := by
    intro σ
    rw [hΦ σ, hcalc σ]
    constructor
    · intro h
      rw [h]
      exact hτ
    · intro h
      rw [← hτ] at h
      exact Finset.map_inj.mp h
  exact Fintype.card_congr
    (Equiv.subtypeEquiv (p := fun σ => blk s σ i = e) (q := fun σ => blk s σ j = f) Φ hiff)

/-- Fibres of the block map over members of `F`. -/
lemma fiber_card_of_mem (s : ℕ) (F : Finset (Finset (Fin (3 * s + 3))))
    (h3 : ∀ e ∈ F, e.card = 3) {i : Fin (s + 1)} {e : Finset (Fin (3 * s + 3))}
    (he : e ∈ F) :
    (Finset.univ.filter (fun σ : Equiv.Perm (Fin (3 * s + 3)) => blk s σ i = e)).card
      = J s := by
  classical
  rw [← Fintype.card_subtype (fun σ : Equiv.Perm (Fin (3 * s + 3)) => blk s σ i = e)]
  exact fib_card_eq s (i := i) (j := ibase s) (e := e) (f := ebase s)
    (h3 e he) (pos_card s (ibase s))

/-- The number of permutations is `C(n,3)` times the fibre cardinality. -/
lemma fact_eq_choose_mul_J (s : ℕ) :
    Nat.factorial (3 * s + 3) = (3 * s + 3).choose 3 * J s := by
  classical
  have hcard : Fintype.card (Equiv.Perm (Fin (3 * s + 3))) = Nat.factorial (3 * s + 3) := by
    rw [Fintype.card_perm, Fintype.card_fin]
  rw [← hcard]
  let f : Equiv.Perm (Fin (3 * s + 3)) → {e : Finset (Fin (3 * s + 3)) // e.card = 3} :=
    fun σ => ⟨blk s σ (ibase s), blk_card s σ (ibase s)⟩
  have hsig : Fintype.card (Σ e : {e : Finset (Fin (3 * s + 3)) // e.card = 3},
      {σ : Equiv.Perm (Fin (3 * s + 3)) // f σ = e}) =
      Fintype.card (Equiv.Perm (Fin (3 * s + 3))) :=
    Fintype.card_congr (Equiv.sigmaPreimageEquiv f)
  rw [← hsig]
  rw [Fintype.card_sigma]
  have hfib : ∀ e : {e : Finset (Fin (3 * s + 3)) // e.card = 3},
      Fintype.card {σ : Equiv.Perm (Fin (3 * s + 3)) // f σ = e} = J s := by
    intro e
    have hiff : ∀ σ : Equiv.Perm (Fin (3 * s + 3)),
        (f σ = e) ↔ (blk s σ (ibase s) = e.1) := by
      intro σ
      exact ⟨fun h => congrArg Subtype.val h, fun h => Subtype.ext h⟩
    rw [show Fintype.card {σ : Equiv.Perm (Fin (3 * s + 3)) // f σ = e}
        = Fintype.card {σ : Equiv.Perm (Fin (3 * s + 3)) // blk s σ (ibase s) = e.1} from
      Fintype.card_congr (Equiv.subtypeEquiv (Equiv.refl _) hiff)]
    exact fib_card_eq s (i := ibase s) (j := ibase s) (e := e.1) (f := ebase s)
      e.2 (pos_card s (ibase s))
  rw [Finset.sum_congr rfl (fun e _ => hfib e)]
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_finset_len, Fintype.card_fin]
  simp

lemma J_pos (s : ℕ) : 0 < J s := by
  have hfac := fact_eq_choose_mul_J s
  have h1 : 0 < Nat.factorial (3 * s + 3) := Nat.factorial_pos _
  rw [hfac] at h1
  by_contra h
  have hJ0 : J s = 0 := Nat.eq_zero_of_not_pos h
  rw [hJ0, Nat.mul_zero] at h1
  exact Nat.lt_irrefl 0 h1

/-- The set of pairs (permutation, block index) whose block lies in `F`. -/
private def Xset (s : ℕ) (F : Finset (Finset (Fin (3 * s + 3)))) :
    Finset (Equiv.Perm (Fin (3 * s + 3)) × Fin (s + 1)) := by
  classical
  exact Finset.univ.filter (fun p => blk s p.1 p.2 ∈ F)

/-- For a fixed permutation, at most `s` of its blocks lie in `F`. -/
lemma upper_aux (s : ℕ) (F : Finset (Finset (Fin (3 * s + 3))))
    (hnu : ∀ M : Finset (Finset (Fin (3 * s + 3))),
      M ⊆ F → (∀ e ∈ M, ∀ f ∈ M, e ≠ f → Disjoint e f) → M.card ≤ s)
    (σ : Equiv.Perm (Fin (3 * s + 3))) :
    (Finset.univ.filter (fun i : Fin (s + 1) => blk s σ i ∈ F)).card ≤ s := by
  classical
  set M : Finset (Finset (Fin (3 * s + 3))) :=
    (Finset.univ.filter (fun i : Fin (s + 1) => blk s σ i ∈ F)).image (fun i => blk s σ i)
    with hM
  have hsub : M ⊆ F := by
    intro e he
    rw [hM] at he
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp he
    exact (Finset.mem_filter.mp hi).2
  have hdisj : ∀ e ∈ M, ∀ f ∈ M, e ≠ f → Disjoint e f := by
    intro e he f hf hef
    rw [hM] at he hf
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp he
    obtain ⟨j, -, rfl⟩ := Finset.mem_image.mp hf
    exact blk_disjoint s σ (fun h => hef (by rw [h]))
  have hcard : M.card = (Finset.univ.filter (fun i : Fin (s + 1) => blk s σ i ∈ F)).card := by
    rw [hM, Finset.card_image_of_injective _ (blk_injective s σ)]
  have h := hnu M hsub hdisj
  rwa [hcard] at h

lemma X_upper (s : ℕ) (F : Finset (Finset (Fin (3 * s + 3))))
    (hnu : ∀ M : Finset (Finset (Fin (3 * s + 3))),
      M ⊆ F → (∀ e ∈ M, ∀ f ∈ M, e ≠ f → Disjoint e f) → M.card ≤ s) :
    (Xset s F).card ≤ s * Nat.factorial (3 * s + 3) := by
  classical
  have h1 : (Xset s F).card =
      ∑ p : Equiv.Perm (Fin (3 * s + 3)) × Fin (s + 1),
        (if blk s p.1 p.2 ∈ F then 1 else 0) := by
    unfold Xset
    rw [Finset.card_filter]
  rw [h1]
  calc ∑ p : Equiv.Perm (Fin (3 * s + 3)) × Fin (s + 1),
        (if blk s p.1 p.2 ∈ F then 1 else 0)
      = ∑ σ : Equiv.Perm (Fin (3 * s + 3)),
          ∑ i : Fin (s + 1), (if blk s σ i ∈ F then 1 else 0) := by
        rw [Fintype.sum_prod_type]
    _ = ∑ σ : Equiv.Perm (Fin (3 * s + 3)),
          (Finset.univ.filter (fun i : Fin (s + 1) => blk s σ i ∈ F)).card := by
        apply Finset.sum_congr rfl
        intro σ _
        rw [Finset.card_filter]
    _ ≤ ∑ σ : Equiv.Perm (Fin (3 * s + 3)), s :=
        Finset.sum_le_sum (fun σ _ => upper_aux s F hnu σ)
    _ = s * Nat.factorial (3 * s + 3) := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin]
        rw [nsmul_eq_mul, Nat.mul_comm]
        simp

lemma X_lower (s : ℕ) (F : Finset (Finset (Fin (3 * s + 3))))
    (h3 : ∀ e ∈ F, e.card = 3) :
    (s + 1) * F.card * J s ≤ (Xset s F).card := by
  classical
  have h1 : (Xset s F).card =
      ∑ p : Equiv.Perm (Fin (3 * s + 3)) × Fin (s + 1),
        (if blk s p.1 p.2 ∈ F then 1 else 0) := by
    unfold Xset
    rw [Finset.card_filter]
  rw [h1]
  rw [Fintype.sum_prod_type_right]
  have hper : ∀ i : Fin (s + 1),
      ∑ σ : Equiv.Perm (Fin (3 * s + 3)), (if blk s σ i ∈ F then 1 else 0) =
        F.card * J s := by
    intro i
    have step1 : ∑ σ : Equiv.Perm (Fin (3 * s + 3)), (if blk s σ i ∈ F then 1 else 0)
        = ∑ σ : Equiv.Perm (Fin (3 * s + 3)),
            ∑ e ∈ F, (if e = blk s σ i then 1 else 0) := by
      apply Finset.sum_congr rfl
      intro σ _
      rw [Finset.sum_ite_eq']
    rw [step1]
    rw [Finset.sum_comm]
    have hinner : ∀ e ∈ F,
        ∑ σ : Equiv.Perm (Fin (3 * s + 3)), (if e = blk s σ i then 1 else 0) = J s := by
      intro e he
      have : ∑ σ : Equiv.Perm (Fin (3 * s + 3)), (if e = blk s σ i then 1 else 0)
          = (Finset.univ.filter
              (fun σ : Equiv.Perm (Fin (3 * s + 3)) => blk s σ i = e)).card := by
        rw [Finset.card_filter]
        apply Finset.sum_congr rfl
        intro σ _
        by_cases hh : blk s σ i = e
        · rw [if_pos hh.symm, if_pos hh]
        · rw [if_neg (fun h => hh h.symm), if_neg hh]
      rw [this]
      exact fiber_card_of_mem s F h3 he
    calc ∑ e ∈ F,
          ∑ σ : Equiv.Perm (Fin (3 * s + 3)), (if e = blk s σ i then 1 else 0)
        = ∑ e ∈ F, J s := Finset.sum_congr rfl hinner
      _ = F.card * J s := by
          rw [Finset.sum_const]
          simp
  have hsum : ∑ i : Fin (s + 1),
        ∑ σ : Equiv.Perm (Fin (3 * s + 3)), (if blk s σ i ∈ F then 1 else 0)
      = (s + 1) * F.card * J s := by
    calc ∑ i : Fin (s + 1),
          ∑ σ : Equiv.Perm (Fin (3 * s + 3)), (if blk s σ i ∈ F then 1 else 0)
        = ∑ i : Fin (s + 1), F.card * J s := Finset.sum_congr rfl (fun i _ => hper i)
      _ = (s + 1) * (F.card * J s) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin]
          simp
      _ = (s + 1) * F.card * J s := by ring
  rw [hsum]

lemma arithmetic (s : ℕ) :
    s * (3 * s + 3).choose 3 = (s + 1) * (3 * s + 2).choose 3 := by
  have hA : (3 * s + 3).choose 3 = (3 * s + 2).choose 2 + (3 * s + 2).choose 3 := by
    have h := Nat.choose_succ_succ (3 * s + 2) 2
    simpa using h
  have hB : (3 * s + 2).choose 3 = s * (3 * s + 2).choose 2 := by
    have h := Nat.choose_succ_right_eq (3 * s + 2) 2
    have h3 : 3 * s + 2 - 2 = 3 * s := by omega
    rw [h3] at h
    have hmul : (3 * s + 2).choose 3 * 3 = (s * (3 * s + 2).choose 2) * 3 := by
      rw [h]
      ring
    have hmulZ : (((3 * s + 2).choose 3 : ℕ) : ℤ) * 3 =
        (((s * (3 * s + 2).choose 2 : ℕ)) : ℤ) * 3 := by
      exact_mod_cast hmul
    have hZ : (((3 * s + 2).choose 3 : ℕ) : ℤ) =
        (((s * (3 * s + 2).choose 2 : ℕ)) : ℤ) := by
      linarith
    exact_mod_cast hZ
  rw [hA, hB]
  ring

end

end PermBoundary

open PermBoundary in
theorem boundary_case (s : ℕ) (F : Finset (Finset (Fin (3 * s + 3))))
    (h3 : ∀ e ∈ F, e.card = 3)
    (hnu : ∀ M : Finset (Finset (Fin (3 * s + 3))),
      M ⊆ F → (∀ e ∈ M, ∀ f ∈ M, e ≠ f → Disjoint e f) → M.card ≤ s) :
    F.card ≤ (3 * s + 2).choose 3 := by
  have hl := X_lower s F h3
  have hu := X_upper s F hnu
  have hfac := fact_eq_choose_mul_J s
  have hJ := J_pos s
  have h1 : (s + 1) * F.card * J s ≤ s * ((3 * s + 3).choose 3 * J s) := by
    calc (s + 1) * F.card * J s ≤ (Xset s F).card := hl
      _ ≤ s * Nat.factorial (3 * s + 3) := hu
      _ = s * ((3 * s + 3).choose 3 * J s) := by rw [hfac]
  have h2 : (s + 1) * F.card ≤ s * (3 * s + 3).choose 3 := by
    have h1' : ((s + 1) * F.card) * J s ≤ (s * (3 * s + 3).choose 3) * J s := by
      calc ((s + 1) * F.card) * J s = (s + 1) * F.card * J s := by ring
        _ ≤ s * ((3 * s + 3).choose 3 * J s) := h1
        _ = (s * (3 * s + 3).choose 3) * J s := by ring
    exact le_of_mul_le_mul_right h1' hJ
  rw [arithmetic s] at h2
  exact le_of_mul_le_mul_left h2 (Nat.succ_pos s)


namespace OMA.R_arxiv_2503_08406_R1_H2_R1

open OMA.S_arxiv_2503_08406

-- Frankl's Theorem 1.2 in the range where its second term is at most the target.
def H1 : Prop :=
  ∀ (n s : ℕ) (edges : Finset (Finset (Fin n))),
    2 ≤ s →
    3 * s + 4 ≤ n →
    n.choose 3 - (n - s).choose 3 ≤ (3 * s + 2).choose 3 →
    (∀ e ∈ edges, e.card = 3) →
    HasMatchingNumber edges s →
    edges.card ≤ (3 * s + 2).choose 3

-- The large-n regime: there the Erdos Matching extremal family is not 2-resilient.
def H2 : Prop :=
  ∀ (n s : ℕ) (edges : Finset (Finset (Fin n))),
    2 ≤ s →
    3 * s + 4 ≤ n →
    (3 * s + 2).choose 3 < n.choose 3 - (n - s).choose 3 →
    (∀ e ∈ edges, e.card = 3) →
    HasMatchingNumber edges s →
    IsResilient edges s →
    edges.card ≤ (3 * s + 2).choose 3

theorem main : H1 → H2 → OMA.R_arxiv_2503_08406_R1.H2 := by
  intro h1 h2 n s edges hs2 hn hcard hmatch hres
  rcases eq_or_lt_of_le hn with hn3 | hn4
  · subst hn3
    exact boundary_case s edges hcard
      (fun M hMF hdisj => hmatch.2 ⟨M, ⟨hMF, hdisj⟩, rfl⟩)
  · have hn4' : 3 * s + 4 ≤ n := by omega
    by_cases hle : n.choose 3 - (n - s).choose 3 ≤ (3 * s + 2).choose 3
    · exact h1 n s edges hs2 hn4' hle hcard hmatch
    · exact h2 n s edges hs2 hn4' (lt_of_not_ge hle) hcard hmatch hres

end OMA.R_arxiv_2503_08406_R1_H2_R1
