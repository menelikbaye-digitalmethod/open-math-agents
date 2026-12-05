import OMAReductions.R_Erdos142_erdos_142_variants_lower_R1_H2_R1_H1_R3_H1_R5
import Mathlib

-- Step Erdos142.erdos_142.variants.lower.R1.H2.R1.H1.R3.H1.R5.H2: hypothesis H2 of reduction Erdos142.erdos_142.variants.lower.R1.H2.R1.H1.R3.H1.R5
-- (the relative lifting on an interval against the constant patch, output rank D + 2n).
-- Proof: one application of the absolute rule on a prime box embedded in the interval by the mixed-radix map
-- with doubled radices; the digits become 2n weight-one slots (n quotients, n digits) in front of the patch.

namespace OMA.L2
open Finset
open scoped BigOperators

section MixedRadix
variable {n : ℕ}

/-- mixed-radix value of a digit vector, as an integer-linear form -/
def mr (N : Fin n → ℕ) (z : Fin n → ℤ) : ℤ :=
  ∑ i, z i * ∏ j : Fin i, (N (Fin.castLE i.is_lt.le j) : ℤ)

theorem mr_add_smul (N : Fin n → ℕ) (u v : Fin n → ℤ) (j : ℤ) :
    mr N (u + j • v) = mr N u + j * mr N v := by
  unfold mr
  rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  ring

theorem mr_fin (N : Fin n → ℕ) (g : ∀ i, Fin (N i)) :
    mr N (fun i => ((g i : ℕ) : ℤ)) = ((finPiFinEquiv g : ℕ) : ℤ) := by
  rw [finPiFinEquiv_apply]
  unfold mr
  push_cast
  rfl

/-- a point of the box is the cast of a digit vector -/
theorem box_iff (N : Fin n → ℕ) (z : Fin n → ℤ) :
    z ∈ Fintype.piFinset (fun i => Ico (0 : ℤ) (N i)) ↔ ∃ g : ∀ i, Fin (N i), z = fun i => ((g i : ℕ) : ℤ) := by
  rw [Fintype.mem_piFinset]
  constructor
  · intro h
    refine ⟨fun i => ⟨(z i).toNat, ?_⟩, ?_⟩
    · have := Finset.mem_Ico.mp (h i)
      omega
    · funext i
      have := Finset.mem_Ico.mp (h i)
      simp only
      omega
  · rintro ⟨g, rfl⟩ i
    rw [Finset.mem_Ico]
    have := (g i).isLt
    show (0 : ℤ) ≤ ((g i : ℕ) : ℤ) ∧ ((g i : ℕ) : ℤ) < (N i : ℤ)
    constructor <;> omega

theorem mr_mem (N : Fin n → ℕ) (z : Fin n → ℤ) (hz : z ∈ Fintype.piFinset (fun i => Ico (0 : ℤ) (N i))) :
    0 ≤ mr N z ∧ mr N z < ((∏ i, N i : ℕ) : ℤ) := by
  obtain ⟨g, rfl⟩ := (box_iff N z).mp hz
  rw [mr_fin]
  have := (finPiFinEquiv g).isLt
  constructor
  · positivity
  · exact_mod_cast this

theorem mr_inj (N : Fin n → ℕ) (z z' : Fin n → ℤ) (hz : z ∈ Fintype.piFinset (fun i => Ico (0 : ℤ) (N i)))
    (hz' : z' ∈ Fintype.piFinset (fun i => Ico (0 : ℤ) (N i))) (h : mr N z = mr N z') : z = z' := by
  obtain ⟨g, rfl⟩ := (box_iff N z).mp hz
  obtain ⟨g', rfl⟩ := (box_iff N z').mp hz'
  rw [mr_fin, mr_fin] at h
  have h1 : ((finPiFinEquiv g : ℕ)) = (finPiFinEquiv g' : ℕ) := by exact_mod_cast h
  have h2 : g = g' := finPiFinEquiv.injective (Fin.ext h1)
  rw [h2]

/-- summing over the box is summing over the mixed-radix values 0, ..., Q - 1 -/
theorem sum_box (N : Fin n → ℕ) (H : ℤ → ℝ) :
    ∑ z ∈ Fintype.piFinset (fun i => Ico (0 : ℤ) (N i)), H (mr N z) =
      ∑ t ∈ Finset.range (∏ i, N i), H (t : ℤ) := by
  have h1 : ∑ z ∈ Fintype.piFinset (fun i => Ico (0 : ℤ) (N i)), H (mr N z) =
      ∑ g : ∀ i, Fin (N i), H (((finPiFinEquiv g : ℕ)) : ℤ) := by
    symm
    refine Finset.sum_bij (fun g _ => fun i => ((g i : ℕ) : ℤ)) ?_ ?_ ?_ ?_
    · intro g _
      exact (box_iff N _).mpr ⟨g, rfl⟩
    · intro g _ g' _ h
      funext i
      have := congrFun h i
      exact Fin.ext (by exact_mod_cast this)
    · intro z hz
      obtain ⟨g, rfl⟩ := (box_iff N z).mp hz
      exact ⟨g, Finset.mem_univ _, rfl⟩
    · intro g _
      rw [mr_fin]
  rw [h1, Fintype.sum_equiv finPiFinEquiv (fun g => H (((finPiFinEquiv g : ℕ)) : ℤ))
    (fun t : Fin (∏ i, N i) => H ((t : ℕ) : ℤ)) (fun g => rfl)]
  exact Fin.sum_univ_eq_sum_range (fun t => H (t : ℤ)) _

theorem card_box (N : Fin n → ℕ) :
    (Fintype.piFinset (fun i => Ico (0 : ℤ) (N i))).card = ∏ i, N i := by
  rw [Fintype.card_piFinset]
  simp

end MixedRadix

/-- Admissibility passes from an interval to a prime box through one tile and the mixed-radix map:
if f on [0, N0) has no k-term progression with non-zero difference on which it never vanishes, and the tile
[t0, t0 + Q) lies in [0, N0), Q the product of the sides, then z -> f (t0 + mr N z) has the same property on
the box (in the vocabulary F of the lifting reductions). -/
theorem admissible_tile (k n : ℕ) (hk : 2 ≤ k) (N : Fin n → ℕ) (N0 : ℕ) (t0 : ℕ)
    (htile : t0 + ∏ i, N i ≤ N0) (f : (Fin 1 → ℤ) → ℝ)
    (hF : (∀ x ∈ Fintype.piFinset (fun _ : Fin 1 => Ico (0 : ℤ) N0), f x ∈ Set.Icc (0 : ℝ) 1) ∧
      ∀ u v : Fin 1 → ℤ, v ≠ 0 → ∃ j < k, (∃ i, ¬ (0 ≤ u i + j * v i ∧ u i + j * v i < N0)) ∨
        f (u + (j : ℤ) • v) = 0) :
    (∀ x ∈ Fintype.piFinset (fun i => Ico (0 : ℤ) (N i)),
        f (fun _ => (t0 : ℤ) + mr N x) ∈ Set.Icc (0 : ℝ) 1) ∧
      ∀ u v : Fin n → ℤ, v ≠ 0 → ∃ j < k, (∃ i, ¬ (0 ≤ u i + j * v i ∧ u i + j * v i < N i)) ∨
        f (fun _ => (t0 : ℤ) + mr N (u + (j : ℤ) • v)) = 0 := by
  obtain ⟨hval, hap⟩ := hF
  have hin : ∀ z ∈ Fintype.piFinset (fun i => Ico (0 : ℤ) (N i)),
      (0 : ℤ) ≤ (t0 : ℤ) + mr N z ∧ (t0 : ℤ) + mr N z < N0 := by
    intro z hz
    obtain ⟨h1, h2⟩ := mr_mem N z hz
    have h3 : ((t0 + ∏ i, N i : ℕ) : ℤ) ≤ (N0 : ℤ) := by exact_mod_cast htile
    push_cast at h3 h2
    constructor <;> omega
  have hbox : ∀ z : Fin n → ℤ, (¬ ∃ i, ¬ (0 ≤ z i ∧ z i < N i)) →
      z ∈ Fintype.piFinset (fun i => Ico (0 : ℤ) (N i)) := by
    intro z hz
    rw [Fintype.mem_piFinset]
    intro i
    rw [Finset.mem_Ico]
    by_contra hc
    exact hz ⟨i, hc⟩
  constructor
  · intro x hx
    apply hval
    rw [Fintype.mem_piFinset]
    intro _
    rw [Finset.mem_Ico]
    exact hin x hx
  · intro u v hv
    by_cases hφ : mr N v = 0
    · -- one of the points j = 0, 1 is outside the box
      by_contra hno
      push Not at hno
      have h0 := (hno 0 (by omega)).1
      have h1 := (hno 1 (by omega)).1
      have hu : u ∈ Fintype.piFinset (fun i => Ico (0 : ℤ) (N i)) := by
        apply hbox
        intro ⟨i, hi⟩
        exact hi (by simpa using h0 i)
      have huv : u + v ∈ Fintype.piFinset (fun i => Ico (0 : ℤ) (N i)) := by
        apply hbox
        intro ⟨i, hi⟩
        apply hi
        have := h1 i
        simpa using this
      have heq : mr N (u + v) = mr N u := by
        have := mr_add_smul N u v 1
        rw [one_smul, hφ, mul_zero, add_zero] at this
        exact this
      have := mr_inj N (u + v) u huv hu heq
      apply hv
      funext i
      have := congrFun this i
      simpa using this
    · obtain ⟨j, hj, hcase⟩ := hap (fun _ => (t0 : ℤ) + mr N u) (fun _ => mr N v) (by
        intro h
        apply hφ
        have := congrFun h 0
        simpa using this)
      refine ⟨j, hj, ?_⟩
      have hpt : (fun _ : Fin 1 => (t0 : ℤ) + mr N (u + (j : ℤ) • v)) =
          (fun _ : Fin 1 => (t0 : ℤ) + mr N u) + (j : ℤ) • (fun _ : Fin 1 => mr N v) := by
        funext _
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        rw [mr_add_smul]
        ring
      rcases hcase with ⟨_, hout⟩ | hzero
      · left
        by_contra hnone
        have hz : u + (j : ℤ) • v ∈ Fintype.piFinset (fun i => Ico (0 : ℤ) (N i)) := by
          apply hbox
          intro ⟨i, hi⟩
          apply hnone
          refine ⟨i, ?_⟩
          simpa using hi
        have h2 := hin _ hz
        apply hout
        rw [mr_add_smul] at h2
        constructor <;> linarith [h2.1, h2.2]
      · right
        rw [hpt]
        exact hzero

/-- the mean over the box of the transported function is the mean of f over the tile -/
theorem mean_tile (n : ℕ) (N : Fin n → ℕ) (t0 : ℕ) (f : (Fin 1 → ℤ) → ℝ) :
    ∑ x ∈ Fintype.piFinset (fun i => Ico (0 : ℤ) (N i)), f (fun _ => (t0 : ℤ) + mr N x) =
      ∑ t ∈ Finset.range (∏ i, N i), f (fun _ => (t0 : ℤ) + (t : ℤ)) :=
  sum_box N (fun s => f (fun _ => (t0 : ℤ) + s))

end OMA.L2

namespace OMA.L2
open Finset
open scoped BigOperators NNReal

/-- value of slot i of a patch at the real point t and the lattice point b (the argument of the bump) -/
noncomputable def slotv (m d : ℕ) (P : (i : Fin d) → MvPolynomial (Fin m ⊕ Fin i) ℝ) (t : Fin m → ℝ)
    (b : Fin d → ℤ) (i : Fin d) : ℝ :=
  b i - MvPolynomial.aeval (Sum.elim t fun j : Fin i => (b (j.castLE i.2.le) : ℝ)) (P i)

/-- the function V of the lifting reductions -/
noncomputable def Vp (m d : ℕ) (P : (i : Fin d) → MvPolynomial (Fin m ⊕ Fin i) ℝ) (φ : (Fin d → ℝ) → ℝ)
    (t : Fin m → ℝ) : ℝ :=
  ∑' b : Fin d → ℤ, φ fun i => b i - MvPolynomial.aeval (Sum.elim t fun j : Fin i => (b (j.castLE i.2.le) : ℝ)) (P i)

theorem Vp_eq (m d : ℕ) (P : (i : Fin d) → MvPolynomial (Fin m ⊕ Fin i) ℝ) (φ : (Fin d → ℝ) → ℝ)
    (t : Fin m → ℝ) : Vp m d P φ t = ∑' b : Fin d → ℤ, φ (slotv m d P t b) := rfl

/-- two lattice points with a non-zero term coincide (bump supported in the cube of radius 1/4) -/
theorem slot_unique (m d : ℕ) (P : (i : Fin d) → MvPolynomial (Fin m ⊕ Fin i) ℝ) (φ : (Fin d → ℝ) → ℝ)
    (hs : ∀ x, φ x ≠ 0 → ∀ i, |x i| ≤ 1 / 4) (t : Fin m → ℝ) (b b' : Fin d → ℤ)
    (hb : φ (slotv m d P t b) ≠ 0) (hb' : φ (slotv m d P t b') ≠ 0) : b = b' := by
  have key : ∀ N : ℕ, ∀ i : Fin d, i.val < N → b i = b' i := by
    intro N
    induction N with
    | zero => intro i hi; omega
    | succ N ih =>
      intro i hi
      have e : (Sum.elim t fun j : Fin i => (b (j.castLE i.2.le) : ℝ) : Fin m ⊕ Fin i → ℝ) =
          Sum.elim t fun j : Fin i => (b' (j.castLE i.2.le) : ℝ) := by
        funext x
        rcases x with x | j
        · rfl
        · simp only [Sum.elim_inr]
          rw [ih (j.castLE i.2.le) (by simp only [Fin.val_castLE]; have := j.isLt; omega)]
      have h1 := abs_le.mp (hs _ hb i)
      have h2 := abs_le.mp (hs _ hb' i)
      unfold slotv at h1 h2
      rw [e] at h1
      have h3 : |((b i - b' i : ℤ) : ℝ)| < 1 := by
        rw [abs_lt]
        push_cast
        constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]
      have h4 : |b i - b' i| < 1 := by exact_mod_cast h3
      have h5 := Int.abs_lt_one_iff.mp h4
      omega
  funext i
  exact key (i.val + 1) i (Nat.lt_succ_self _)

/-- if b has a non-zero term then V is that term -/
theorem Vp_single (m d : ℕ) (P : (i : Fin d) → MvPolynomial (Fin m ⊕ Fin i) ℝ) (φ : (Fin d → ℝ) → ℝ)
    (hs : ∀ x, φ x ≠ 0 → ∀ i, |x i| ≤ 1 / 4) (t : Fin m → ℝ) (b : Fin d → ℤ)
    (hb : ∀ b', φ (slotv m d P t b') ≠ 0 → b' = b) : Vp m d P φ t = φ (slotv m d P t b) := by
  rw [Vp_eq]
  apply tsum_eq_single b
  intro b' hne
  by_contra h0
  exact hne (hb b' h0)

/-- V is zero or a single term -/
theorem Vp_cases (m d : ℕ) (P : (i : Fin d) → MvPolynomial (Fin m ⊕ Fin i) ℝ) (φ : (Fin d → ℝ) → ℝ)
    (hs : ∀ x, φ x ≠ 0 → ∀ i, |x i| ≤ 1 / 4) (t : Fin m → ℝ) :
    (Vp m d P φ t = 0 ∧ ∀ b, φ (slotv m d P t b) = 0) ∨
      ∃ b, φ (slotv m d P t b) ≠ 0 ∧ Vp m d P φ t = φ (slotv m d P t b) := by
  by_cases h : ∃ b, φ (slotv m d P t b) ≠ 0
  · obtain ⟨b, hb⟩ := h
    exact Or.inr ⟨b, hb, Vp_single m d P φ hs t b (fun b' hb' => slot_unique m d P φ hs t b' b hb' hb)⟩
  · push Not at h
    left
    refine ⟨?_, h⟩
    rw [Vp_eq]
    simp [h]

theorem Vp_mem (m d : ℕ) (P : (i : Fin d) → MvPolynomial (Fin m ⊕ Fin i) ℝ) (φ : (Fin d → ℝ) → ℝ)
    (hφ : ∀ x, 0 ≤ φ x ∧ φ x ≤ 1) (hs : ∀ x, φ x ≠ 0 → ∀ i, |x i| ≤ 1 / 4) (t : Fin m → ℝ) :
    0 ≤ Vp m d P φ t ∧ Vp m d P φ t ≤ 1 := by
  rcases Vp_cases m d P φ hs t with ⟨h, -⟩ | ⟨b, -, h⟩
  · rw [h]; exact ⟨le_rfl, zero_le_one⟩
  · rw [h]; exact hφ _

end OMA.L2

namespace OMA.L2
open Finset
open scoped BigOperators NNReal

section Combine
variable (m e n d' : ℕ) (σ : Fin n → Fin e)

/-- combined slot polynomials: the front slots as they are, the back slots with their free variable j renamed
to the front slot sigma j and their own slots shifted by e -/
noncomputable def Pc (Pf : (i : Fin e) → MvPolynomial (Fin m ⊕ Fin i) ℝ)
    (Pb : (i : Fin d') → MvPolynomial (Fin n ⊕ Fin i) ℝ) :
    (i : Fin (e + d')) → MvPolynomial (Fin m ⊕ Fin i) ℝ :=
  fun i => Fin.addCases (motive := fun i : Fin (e + d') => MvPolynomial (Fin m ⊕ Fin i) ℝ)
    (fun i => Pf i)
    (fun i => MvPolynomial.rename
      (Sum.elim (fun j : Fin n => (Sum.inr (Fin.castAdd i.val (σ j)) : Fin m ⊕ Fin (e + i.val)))
        (fun i' : Fin i => Sum.inr (Fin.natAdd e i'))) (Pb i)) i

/-- combined bump: product of the front window and the back bump -/
noncomputable def phic (ψ : (Fin e → ℝ) → ℝ) (φ' : (Fin d' → ℝ) → ℝ) : (Fin (e + d') → ℝ) → ℝ :=
  fun v => ψ (fun i => v (Fin.castAdd d' i)) * φ' (fun i => v (Fin.natAdd e i))

theorem slotv_front (Pf : (i : Fin e) → MvPolynomial (Fin m ⊕ Fin i) ℝ)
    (Pb : (i : Fin d') → MvPolynomial (Fin n ⊕ Fin i) ℝ) (t : Fin m → ℝ) (b : Fin (e + d') → ℤ) (i : Fin e) :
    slotv m (e + d') (Pc m e n d' σ Pf Pb) t b (Fin.castAdd d' i) =
      slotv m e Pf t (fun i => b (Fin.castAdd d' i)) i := by
  unfold slotv Pc
  rw [Fin.addCases_left]
  rfl

theorem slotv_back (Pf : (i : Fin e) → MvPolynomial (Fin m ⊕ Fin i) ℝ)
    (Pb : (i : Fin d') → MvPolynomial (Fin n ⊕ Fin i) ℝ) (t : Fin m → ℝ) (b : Fin (e + d') → ℤ) (i : Fin d') :
    slotv m (e + d') (Pc m e n d' σ Pf Pb) t b (Fin.natAdd e i) =
      slotv n d' Pb (fun j => (b (Fin.castAdd d' (σ j)) : ℝ)) (fun i => b (Fin.natAdd e i)) i := by
  unfold slotv Pc
  rw [Fin.addCases_right, MvPolynomial.aeval_rename]
  congr 3
  funext x
  rcases x with j | i'
  · rfl
  · rfl

end Combine
end OMA.L2

namespace OMA.L2
open Finset
open scoped BigOperators NNReal

section CombineValue
variable (m e n d' : ℕ) (σ : Fin n → Fin e)

theorem phic_term (Pf : (i : Fin e) → MvPolynomial (Fin m ⊕ Fin i) ℝ)
    (Pb : (i : Fin d') → MvPolynomial (Fin n ⊕ Fin i) ℝ) (ψ : (Fin e → ℝ) → ℝ) (φ' : (Fin d' → ℝ) → ℝ)
    (t : Fin m → ℝ) (b : Fin (e + d') → ℤ) :
    phic e d' ψ φ' (slotv m (e + d') (Pc m e n d' σ Pf Pb) t b) =
      ψ (slotv m e Pf t (fun i => b (Fin.castAdd d' i))) *
        φ' (slotv n d' Pb (fun j => (b (Fin.castAdd d' (σ j)) : ℝ)) (fun i => b (Fin.natAdd e i))) := by
  unfold phic
  congr 2
  · funext i
    exact slotv_front m e n d' σ Pf Pb t b i
  · funext i
    exact slotv_back m e n d' σ Pf Pb t b i

/-- Value of the combined patch when the front has a single candidate lattice point bf:
V_comb(t) = psi(front slots at bf) * V_back(the front slot values sigma j). -/
theorem Vc_value (Pf : (i : Fin e) → MvPolynomial (Fin m ⊕ Fin i) ℝ)
    (Pb : (i : Fin d') → MvPolynomial (Fin n ⊕ Fin i) ℝ) (ψ : (Fin e → ℝ) → ℝ) (φ' : (Fin d' → ℝ) → ℝ)
    (hφs : ∀ x, φ' x ≠ 0 → ∀ i, |x i| ≤ 1 / 4) (t : Fin m → ℝ) (bf : Fin e → ℤ)
    (hbf : ∀ bf', ψ (slotv m e Pf t bf') ≠ 0 → bf' = bf) :
    Vp m (e + d') (Pc m e n d' σ Pf Pb) (phic e d' ψ φ') t =
      ψ (slotv m e Pf t bf) * Vp n d' Pb φ' (fun j => (bf (σ j) : ℝ)) := by
  rw [Vp_eq]
  simp_rw [phic_term]
  rcases Vp_cases n d' Pb φ' hφs (fun j => (bf (σ j) : ℝ)) with ⟨h0, hall⟩ | ⟨bb0, hne, hval⟩
  · rw [h0, mul_zero]
    have hz : ∀ b : Fin (e + d') → ℤ, ψ (slotv m e Pf t (fun i => b (Fin.castAdd d' i))) *
        φ' (slotv n d' Pb (fun j => (b (Fin.castAdd d' (σ j)) : ℝ)) (fun i => b (Fin.natAdd e i))) = 0 := by
      intro b
      by_cases hψ : ψ (slotv m e Pf t (fun i => b (Fin.castAdd d' i))) = 0
      · rw [hψ, zero_mul]
      · have hb := hbf _ hψ
        have e1 : (fun j => (b (Fin.castAdd d' (σ j)) : ℝ)) = fun j => (bf (σ j) : ℝ) := by
          funext j
          rw [← hb]
        rw [e1, hall, mul_zero]
    simp [hz]
  · rw [hval]
    rw [tsum_eq_single (Fin.append bf bb0)]
    · simp only [Fin.append_left, Fin.append_right]
    · intro b hb
      by_contra hterm
      have hψ : ψ (slotv m e Pf t (fun i => b (Fin.castAdd d' i))) ≠ 0 := left_ne_zero_of_mul hterm
      have hφ := right_ne_zero_of_mul hterm
      have hb1 := hbf _ hψ
      have e1 : (fun j => (b (Fin.castAdd d' (σ j)) : ℝ)) = fun j => (bf (σ j) : ℝ) := by
        funext j
        rw [← hb1]
      rw [e1] at hφ
      have hb2 := slot_unique n d' Pb φ' hφs _ _ _ hφ hne
      apply hb
      funext i
      refine Fin.addCases (fun i => ?_) (fun i => ?_) i
      · rw [Fin.append_left]
        exact congrFun hb1 i
      · rw [Fin.append_right]
        exact congrFun hb2 i

end CombineValue
end OMA.L2

namespace OMA.L2
open Finset
open scoped BigOperators NNReal

section CombineG
variable (m e n d' : ℕ) (σ : Fin n → Fin e)

/-- combined weights: front slots of weight one, then the back weights -/
def wc (w' : Fin d' → ℕ) : Fin (e + d') → ℕ := Fin.append (fun _ : Fin e => 1) w'

theorem wc_front (w' : Fin d' → ℕ) (i : Fin e) : wc e d' w' (Fin.castAdd d' i) = 1 := by
  unfold wc
  rw [Fin.append_left]

theorem wc_back (w' : Fin d' → ℕ) (i : Fin d') : wc e d' w' (Fin.natAdd e i) = w' i := by
  unfold wc
  rw [Fin.append_right]

theorem wc_bounds (w' : Fin d' → ℕ) (K : ℕ) (hK : 1 ≤ K) (hw : ∀ i, 1 ≤ w' i ∧ w' i ≤ K) (i : Fin (e + d')) :
    1 ≤ wc e d' w' i ∧ wc e d' w' i ≤ K := by
  refine Fin.addCases (fun i => ?_) (fun i => ?_) i
  · rw [wc_front]; exact ⟨le_rfl, hK⟩
  · rw [wc_back]; exact hw i

theorem wc_of_lt (w' : Fin d' → ℕ) (i : Fin (e + d')) (h : i.val < e) : wc e d' w' i = 1 := by
  have : i = Fin.castAdd d' ⟨i.val, h⟩ := Fin.ext rfl
  rw [this, wc_front]

theorem wc_mono (w' : Fin d' → ℕ) (hw : ∀ i, 1 ≤ w' i) (hm : Monotone w') : Monotone (wc e d' w') := by
  intro i j hij
  refine Fin.addCases (fun j hij => ?_) (fun j hij => ?_) j hij
  · have hi : i.val < e := lt_of_le_of_lt hij j.isLt
    rw [wc_of_lt e d' w' i hi, wc_front]
  · rw [wc_back]
    by_cases hi : i.val < e
    · rw [wc_of_lt e d' w' i hi]
      exact hw j
    · have hi' : i = Fin.natAdd e ⟨i.val - e, by have := i.isLt; omega⟩ := by
        apply Fin.ext
        simp only [Fin.val_natAdd]
        omega
      rw [hi', wc_back]
      apply hm
      rw [Fin.le_def]
      have h1 : i.val ≤ e + j.val := hij
      simp only
      omega

theorem phic_mem (ψ : (Fin e → ℝ) → ℝ) (φ' : (Fin d' → ℝ) → ℝ) (hψ : ∀ x, 0 ≤ ψ x ∧ ψ x ≤ 1)
    (hφ : ∀ x, 0 ≤ φ' x ∧ φ' x ≤ 1) (v : Fin (e + d') → ℝ) : 0 ≤ phic e d' ψ φ' v ∧ phic e d' ψ φ' v ≤ 1 := by
  unfold phic
  exact ⟨mul_nonneg (hψ _).1 (hφ _).1, mul_le_one₀ (hψ _).2 (hφ _).1 (hφ _).2⟩

theorem phic_supp (ψ : (Fin e → ℝ) → ℝ) (φ' : (Fin d' → ℝ) → ℝ) (hψ : ∀ x, ψ x ≠ 0 → ∀ i, |x i| ≤ 1 / 4)
    (hφ : ∀ x, φ' x ≠ 0 → ∀ i, |x i| ≤ 1 / 4) (v : Fin (e + d') → ℝ) (hv : phic e d' ψ φ' v ≠ 0)
    (i : Fin (e + d')) : |v i| ≤ 1 / 4 := by
  unfold phic at hv
  refine Fin.addCases (fun i => ?_) (fun i => ?_) i
  · exact hψ _ (left_ne_zero_of_mul hv) i
  · exact hφ _ (right_ne_zero_of_mul hv) i

theorem phic_lip (ψ : (Fin e → ℝ) → ℝ) (φ' : (Fin d' → ℝ) → ℝ) (Lψ L' : ℝ≥0) (hψ : ∀ x, 0 ≤ ψ x ∧ ψ x ≤ 1)
    (hφ : ∀ x, 0 ≤ φ' x ∧ φ' x ≤ 1) (hLψ : LipschitzWith Lψ ψ) (hL' : LipschitzWith L' φ') :
    LipschitzWith (Lψ + L') (phic e d' ψ φ') := by
  refine LipschitzWith.of_dist_le_mul fun v v' => ?_
  unfold phic
  have hf : dist (fun i => v (Fin.castAdd d' i)) (fun i => v' (Fin.castAdd d' i)) ≤ dist v v' := by
    rw [dist_pi_le_iff dist_nonneg]
    intro i
    exact dist_le_pi_dist v v' _
  have hb : dist (fun i => v (Fin.natAdd e i)) (fun i => v' (Fin.natAdd e i)) ≤ dist v v' := by
    rw [dist_pi_le_iff dist_nonneg]
    intro i
    exact dist_le_pi_dist v v' _
  have h1 := hLψ.dist_le_mul (fun i => v (Fin.castAdd d' i)) (fun i => v' (Fin.castAdd d' i))
  have h2 := hL'.dist_le_mul (fun i => v (Fin.natAdd e i)) (fun i => v' (Fin.natAdd e i))
  rw [Real.dist_eq] at h1 h2 ⊢
  have e1 : ψ (fun i => v (Fin.castAdd d' i)) * φ' (fun i => v (Fin.natAdd e i)) -
      ψ (fun i => v' (Fin.castAdd d' i)) * φ' (fun i => v' (Fin.natAdd e i)) =
      (ψ (fun i => v (Fin.castAdd d' i)) - ψ (fun i => v' (Fin.castAdd d' i))) *
        φ' (fun i => v (Fin.natAdd e i)) +
      ψ (fun i => v' (Fin.castAdd d' i)) *
        (φ' (fun i => v (Fin.natAdd e i)) - φ' (fun i => v' (Fin.natAdd e i))) := by ring
  rw [e1]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_mul, abs_of_nonneg (hφ _).1, abs_of_nonneg (hψ _).1, NNReal.coe_add, add_mul]
  have hd : 0 ≤ dist v v' := dist_nonneg
  have t1 : |ψ (fun i => v (Fin.castAdd d' i)) - ψ (fun i => v' (Fin.castAdd d' i))| *
      φ' (fun i => v (Fin.natAdd e i)) ≤ (Lψ : ℝ) * dist v v' :=
    (mul_le_of_le_one_right (abs_nonneg _) (hφ _).2).trans
      (h1.trans (mul_le_mul_of_nonneg_left hf Lψ.coe_nonneg))
  have t2 : ψ (fun i => v' (Fin.castAdd d' i)) *
      |φ' (fun i => v (Fin.natAdd e i)) - φ' (fun i => v' (Fin.natAdd e i))| ≤ (L' : ℝ) * dist v v' :=
    (mul_le_of_le_one_left (abs_nonneg _) (hψ _).2).trans
      (h2.trans (mul_le_mul_of_nonneg_left hb L'.coe_nonneg))
  linarith

end CombineG
end OMA.L2

namespace OMA.L2
open Finset
open scoped BigOperators NNReal

theorem weight_mapDomain' {α β : Type} (f : α → β) (w : β → ℕ) (s : α →₀ ℕ) :
    Finsupp.weight w (Finsupp.mapDomain f s) = Finsupp.weight (w ∘ f) s := by
  show Finsupp.linearCombination ℕ w (Finsupp.mapDomain f s) = Finsupp.linearCombination ℕ (w ∘ f) s
  rw [Finsupp.linearCombination_mapDomain]

section CombineSupp
variable (m e n d' : ℕ) (σ : Fin n → Fin e)

/-- The weight condition of the patches for the combined slot polynomials: front slots have polynomials of
weighted degree at most one for the all-ones weight, back slots keep theirs after the renaming. -/
theorem Pc_support (hσ : Function.Injective σ) (w' : Fin d' → ℕ)
    (Pf : (i : Fin e) → MvPolynomial (Fin m ⊕ Fin i) ℝ) (Pb : (i : Fin d') → MvPolynomial (Fin n ⊕ Fin i) ℝ)
    (hPf : ∀ i : Fin e, Pf i ∈ MvPolynomial.restrictSupport ℝ
      {s | Finsupp.weight (fun _ : Fin m ⊕ Fin i => 1) s ≤ 1})
    (hPb : ∀ i : Fin d', Pb i ∈ MvPolynomial.restrictSupport ℝ
      {s | Finsupp.weight (Sum.elim 1 fun j : Fin i => w' (j.castLE i.2.le)) s ≤ w' i})
    (i : Fin (e + d')) :
    Pc m e n d' σ Pf Pb i ∈ MvPolynomial.restrictSupport ℝ
      {s | Finsupp.weight (Sum.elim 1 fun j : Fin i => wc e d' w' (j.castLE i.2.le)) s ≤ wc e d' w' i} := by
  classical
  refine Fin.addCases (fun i => ?_) (fun i => ?_) i
  · have hP : Pc m e n d' σ Pf Pb (Fin.castAdd d' i) = Pf i := by
      unfold Pc
      rw [Fin.addCases_left]
    have hω : (Sum.elim 1 fun j : Fin (Fin.castAdd d' i) =>
        wc e d' w' (j.castLE (Fin.castAdd d' i).2.le) : Fin m ⊕ Fin (Fin.castAdd d' i) → ℕ) =
        fun _ => 1 := by
      funext x
      rcases x with x | j
      · rfl
      · simp only [Sum.elim_inr]
        apply wc_of_lt
        simp only [Fin.val_castLE]
        exact lt_trans j.isLt i.isLt
    rw [hP, hω, wc_front]
    exact hPf i
  · have hP : Pc m e n d' σ Pf Pb (Fin.natAdd e i) = MvPolynomial.rename
        (Sum.elim (fun j : Fin n => (Sum.inr (Fin.castAdd i.val (σ j)) : Fin m ⊕ Fin (e + i.val)))
          (fun i' : Fin i => Sum.inr (Fin.natAdd e i'))) (Pb i) := by
      unfold Pc
      rw [Fin.addCases_right]
    have hinj : Function.Injective
        (Sum.elim (fun j : Fin n => (Sum.inr (Fin.castAdd i.val (σ j)) : Fin m ⊕ Fin (e + i.val)))
          (fun i' : Fin i => Sum.inr (Fin.natAdd e i'))) := by
      intro x y hxy
      rcases x with x | x <;> rcases y with y | y
      · simp only [Sum.elim_inl, Sum.inr.injEq] at hxy
        rw [hσ (Fin.castAdd_injective _ _ hxy)]
      · simp only [Sum.elim_inl, Sum.elim_inr, Sum.inr.injEq] at hxy
        have := congrArg Fin.val hxy
        simp only [Fin.val_castAdd, Fin.val_natAdd] at this
        have := (σ x).isLt
        omega
      · simp only [Sum.elim_inl, Sum.elim_inr, Sum.inr.injEq] at hxy
        have := congrArg Fin.val hxy
        simp only [Fin.val_castAdd, Fin.val_natAdd] at this
        have := (σ y).isLt
        omega
      · simp only [Sum.elim_inr, Sum.inr.injEq] at hxy
        rw [Fin.natAdd_injective _ _ hxy]
    rw [hP]
    refine (MvPolynomial.mem_restrictSupport_iff (R := ℝ)).mpr ?_
    rw [MvPolynomial.support_rename_of_injective hinj]
    intro s hs
    rw [Finset.mem_coe, Finset.mem_image] at hs
    obtain ⟨s', hs', rfl⟩ := hs
    have h1 := ((MvPolynomial.mem_restrictSupport_iff (R := ℝ)).mp (hPb i)) (Finset.mem_coe.mpr hs')
    rw [Set.mem_setOf_eq] at h1 ⊢
    rw [weight_mapDomain', wc_back]
    have hω : ((Sum.elim 1 fun j : Fin (Fin.natAdd e i) =>
        wc e d' w' (j.castLE (Fin.natAdd e i).2.le) : Fin m ⊕ Fin (Fin.natAdd e i) → ℕ) ∘
        (Sum.elim (fun j : Fin n => (Sum.inr (Fin.castAdd i.val (σ j)) : Fin m ⊕ Fin (e + i.val)))
          (fun i' : Fin i => Sum.inr (Fin.natAdd e i')))) =
        (Sum.elim 1 fun j : Fin i => w' (j.castLE i.2.le) : Fin n ⊕ Fin i → ℕ) := by
      funext x
      rcases x with x | i'
      · simp only [Function.comp_apply, Sum.elim_inl, Sum.elim_inr, Pi.one_apply]
        apply wc_of_lt
        simp only [Fin.val_castLE, Fin.val_castAdd]
        exact (σ x).isLt
      · simp only [Function.comp_apply, Sum.elim_inr]
        have : (Fin.natAdd e i').castLE (Fin.natAdd e i).2.le = Fin.natAdd e (i'.castLE i.2.le) :=
          Fin.ext rfl
        rw [this, wc_back]
    rw [hω]
    exact h1

end CombineSupp
end OMA.L2

namespace OMA.L2
open Finset
open scoped BigOperators NNReal

/-- top-down mixed-radix value: s digits starting at position j -/
def hq (M : ℕ → ℕ) (r : ℕ → ℤ) : ℕ → ℕ → ℤ
  | 0, _ => 0
  | (s + 1), j => r j + (M j : ℤ) * hq M r s (j + 1)

theorem hq_succ (M : ℕ → ℕ) (r : ℕ → ℤ) (s j : ℕ) :
    hq M r (s + 1) j = r j + (M j : ℤ) * hq M r s (j + 1) := rfl

theorem hq_sum (M : ℕ → ℕ) (r : ℕ → ℤ) : ∀ s j : ℕ,
    hq M r s j = ∑ i ∈ Finset.range s, r (j + i) * ∏ i' ∈ Finset.range i, (M (j + i') : ℤ) := by
  intro s
  induction s with
  | zero => intro j; simp [hq]
  | succ s ih =>
    intro j
    rw [hq_succ, ih (j + 1), Finset.sum_range_succ', Finset.mul_sum]
    simp only [Finset.prod_range_zero, mul_one, add_zero]
    rw [add_comm]
    congr 1
    apply Finset.sum_congr rfl
    intro i _
    rw [Finset.prod_range_succ']
    have e1 : j + 1 + i = j + (i + 1) := by omega
    have e2 : ∀ i' : ℕ, j + 1 + i' = j + (i' + 1) := fun i' => by omega
    simp only [e1, e2, add_zero]
    ring

/-- extension of a radix vector by ones -/
def Mx {n : ℕ} (N : Fin n → ℕ) : ℕ → ℕ := fun i => if h : i < n then N ⟨i, h⟩ else 1

/-- extension of a digit vector by zeros -/
def zx {n : ℕ} (z : Fin n → ℤ) : ℕ → ℤ := fun i => if h : i < n then z ⟨i, h⟩ else 0

theorem mr_eq_hq {n : ℕ} (N : Fin n → ℕ) (z : Fin n → ℤ) : mr N z = hq (Mx N) (zx z) n 0 := by
  rw [hq_sum]
  unfold mr
  rw [← Fin.sum_univ_eq_sum_range (fun i => zx z (0 + i) * ∏ i' ∈ Finset.range i, (Mx N (0 + i') : ℤ)) n]
  apply Finset.sum_congr rfl
  intro i _
  have e1 : zx z (0 + i.val) = z i := by
    unfold zx
    rw [zero_add, dif_pos i.isLt]
  rw [e1, ← Fin.prod_univ_eq_prod_range (fun i' => (Mx N (0 + i') : ℤ)) i.val]
  congr 1
  apply Finset.prod_congr rfl
  intro j _
  unfold Mx
  rw [zero_add, dif_pos (lt_trans j.isLt i.isLt)]
  rfl

section Front
variable (n : ℕ) (M : ℕ → ℕ)

/-- a linear monomial c * X_v -/
noncomputable def lv {α : Type} (v : α) (c : ℝ) : MvPolynomial α ℝ :=
  MvPolynomial.monomial (Finsupp.single v 1) c

theorem aeval_lv {α : Type} (g : α → ℝ) (v : α) (c : ℝ) : MvPolynomial.aeval g (lv v c) = c * g v := by
  unfold lv
  rw [MvPolynomial.aeval_monomial]
  simp

theorem lv_mem {α : Type} (v : α) (c : ℝ) :
    lv v c ∈ MvPolynomial.restrictSupport ℝ {s : α →₀ ℕ | Finsupp.weight (fun _ : α => 1) s ≤ 1} := by
  unfold lv
  rw [MvPolynomial.monomial_mem_restrictSupport]
  left
  show Finsupp.weight (fun _ : α => 1) (Finsupp.single v 1) ≤ 1
  rw [Finsupp.weight_single]
  simp

theorem const_mem {α : Type} (c : ℝ) :
    (MvPolynomial.monomial 0 c : MvPolynomial α ℝ) ∈
      MvPolynomial.restrictSupport ℝ {s : α →₀ ℕ | Finsupp.weight (fun _ : α => 1) s ≤ 1} := by
  rw [MvPolynomial.monomial_mem_restrictSupport]
  left
  show Finsupp.weight (fun _ : α => 1) (0 : α →₀ ℕ) ≤ 1
  rw [map_zero]
  exact zero_le_one

/-- the variable of the earlier slot j, times c -/
noncomputable def pv (i : Fin (n + n)) (j : ℕ) (c : ℝ) : MvPolynomial (Fin 1 ⊕ Fin i) ℝ :=
  if h : j < i.val then lv (Sum.inr ⟨j, h⟩) c else 0

/-- the number whose digit is extracted at level j: the free variable if j = 0, else quotient slot j - 1 -/
noncomputable def prevv (i : Fin (n + n)) (j : ℕ) (c : ℝ) : MvPolynomial (Fin 1 ⊕ Fin i) ℝ :=
  if j = 0 then lv (Sum.inl 0) c else pv n i (j - 1) c

/-- front slot polynomials: slots j < n are the quotients, slots n + j the digits -/
noncomputable def Pf (i : Fin (n + n)) : MvPolynomial (Fin 1 ⊕ Fin i) ℝ :=
  if i.val < n then prevv n i i.val (1 / (M i.val : ℝ)) - MvPolynomial.monomial 0 (1 / 4)
  else prevv n i (i.val - n) 1 - pv n i (i.val - n) (M (i.val - n))

theorem pv_mem (i : Fin (n + n)) (j : ℕ) (c : ℝ) : pv n i j c ∈
    MvPolynomial.restrictSupport ℝ {s : Fin 1 ⊕ Fin i →₀ ℕ | Finsupp.weight (fun _ : Fin 1 ⊕ Fin i => 1) s ≤ 1} := by
  unfold pv
  split_ifs
  · exact lv_mem _ _
  · exact Submodule.zero_mem _

theorem prevv_mem (i : Fin (n + n)) (j : ℕ) (c : ℝ) : prevv n i j c ∈
    MvPolynomial.restrictSupport ℝ {s : Fin 1 ⊕ Fin i →₀ ℕ | Finsupp.weight (fun _ : Fin 1 ⊕ Fin i => 1) s ≤ 1} := by
  unfold prevv
  split_ifs
  · exact lv_mem _ _
  · exact pv_mem n i _ _

theorem Pf_mem (i : Fin (n + n)) : Pf n M i ∈
    MvPolynomial.restrictSupport ℝ {s : Fin 1 ⊕ Fin i →₀ ℕ | Finsupp.weight (fun _ : Fin 1 ⊕ Fin i => 1) s ≤ 1} := by
  unfold Pf
  split_ifs
  · exact Submodule.sub_mem _ (prevv_mem n i _ _) (const_mem _)
  · exact Submodule.sub_mem _ (prevv_mem n i _ _) (pv_mem n i _ _)

/-- extension of a lattice point by zeros -/
def bx (b : Fin (n + n) → ℤ) (j : ℕ) : ℤ := if h : j < n + n then b ⟨j, h⟩ else 0

/-- real value of the number whose digit is extracted at level j -/
noncomputable def pre (t : Fin 1 → ℝ) (b : Fin (n + n) → ℤ) (j : ℕ) : ℝ :=
  if j = 0 then t 0 else (bx n b (j - 1) : ℝ)

theorem aeval_pv (t : Fin 1 → ℝ) (b : Fin (n + n) → ℤ) (i : Fin (n + n)) (j : ℕ) (c : ℝ) (h : j < i.val) :
    MvPolynomial.aeval (Sum.elim t fun j' : Fin i => (b (j'.castLE i.2.le) : ℝ)) (pv n i j c) =
      c * (bx n b j : ℝ) := by
  unfold pv
  rw [dif_pos h, aeval_lv]
  simp only [Sum.elim_inr]
  unfold bx
  rw [dif_pos (lt_trans h i.2)]
  rfl

theorem aeval_prevv (t : Fin 1 → ℝ) (b : Fin (n + n) → ℤ) (i : Fin (n + n)) (j : ℕ) (c : ℝ)
    (h : j = 0 ∨ j - 1 < i.val) :
    MvPolynomial.aeval (Sum.elim t fun j' : Fin i => (b (j'.castLE i.2.le) : ℝ)) (prevv n i j c) =
      c * pre n t b j := by
  unfold prevv pre
  by_cases h0 : j = 0
  · rw [if_pos h0, if_pos h0, aeval_lv]
    rfl
  · rw [if_neg h0, if_neg h0]
    exact aeval_pv n t b i (j - 1) c (h.resolve_left h0)

theorem slot_q (t : Fin 1 → ℝ) (b : Fin (n + n) → ℤ) (i : Fin (n + n)) (hi : i.val < n) :
    slotv 1 (n + n) (Pf n M) t b i = b i - (1 / (M i.val : ℝ) * pre n t b i.val - 1 / 4) := by
  unfold slotv Pf
  rw [if_pos hi, map_sub, aeval_prevv n t b i i.val _ (by omega), MvPolynomial.aeval_monomial]
  simp

theorem slot_d (t : Fin 1 → ℝ) (b : Fin (n + n) → ℤ) (i : Fin (n + n)) (hi : n ≤ i.val) :
    slotv 1 (n + n) (Pf n M) t b i =
      b i - (pre n t b (i.val - n) - (M (i.val - n) : ℝ) * (bx n b (i.val - n) : ℝ)) := by
  unfold slotv Pf
  have := i.isLt
  rw [if_neg (by omega), map_sub, aeval_prevv n t b i _ _ (by omega), aeval_pv n t b i _ _ (by omega), one_mul]

end Front
end OMA.L2

namespace OMA.L2
open Finset
open scoped BigOperators NNReal

theorem prod_sub_prod_le {ι : Type} (s : Finset ι) (a b : ι → ℝ) (ha : ∀ i, 0 ≤ a i ∧ a i ≤ 1)
    (hb : ∀ i, 0 ≤ b i ∧ b i ≤ 1) : |∏ i ∈ s, a i - ∏ i ∈ s, b i| ≤ ∑ i ∈ s, |a i - b i| := by
  classical
  refine Finset.induction_on s (by simp) ?_
  intro j s hj ih
  rw [Finset.prod_insert hj, Finset.prod_insert hj, Finset.sum_insert hj]
  have hB0 : 0 ≤ ∏ i ∈ s, b i := Finset.prod_nonneg fun i _ => (hb i).1
  have hB1 : ∏ i ∈ s, b i ≤ 1 := Finset.prod_le_one (fun i _ => (hb i).1) (fun i _ => (hb i).2)
  have e : a j * ∏ i ∈ s, a i - b j * ∏ i ∈ s, b i =
      a j * (∏ i ∈ s, a i - ∏ i ∈ s, b i) + (a j - b j) * ∏ i ∈ s, b i := by ring
  rw [e]
  have h1 : |a j * (∏ i ∈ s, a i - ∏ i ∈ s, b i)| ≤ ∑ i ∈ s, |a i - b i| := by
    rw [abs_mul, abs_of_nonneg (ha j).1]
    calc a j * |∏ i ∈ s, a i - ∏ i ∈ s, b i| ≤ 1 * |∏ i ∈ s, a i - ∏ i ∈ s, b i| :=
          mul_le_mul_of_nonneg_right (ha j).2 (abs_nonneg _)
      _ ≤ _ := by rw [one_mul]; exact ih
  have h2 : |(a j - b j) * ∏ i ∈ s, b i| ≤ |a j - b j| := by
    rw [abs_mul, abs_of_nonneg hB0]
    exact mul_le_of_le_one_right (abs_nonneg _) hB1
  calc _ ≤ |a j * (∏ i ∈ s, a i - ∏ i ∈ s, b i)| + |(a j - b j) * ∏ i ∈ s, b i| := abs_add_le _ _
    _ ≤ _ := by linarith

/-- uniqueness of the lattice point when all slot values lie in a half-open interval of length one -/
theorem slot_unique' (m d : ℕ) (P : (i : Fin d) → MvPolynomial (Fin m ⊕ Fin i) ℝ) (t : Fin m → ℝ)
    (b b' : Fin d → ℤ) (hb : ∀ i, -(3 / 4) < slotv m d P t b i ∧ slotv m d P t b i ≤ 1 / 4)
    (hb' : ∀ i, -(3 / 4) < slotv m d P t b' i ∧ slotv m d P t b' i ≤ 1 / 4) : b = b' := by
  have key : ∀ N : ℕ, ∀ i : Fin d, i.val < N → b i = b' i := by
    intro N
    induction N with
    | zero => intro i hi; omega
    | succ N ih =>
      intro i hi
      have e : (Sum.elim t fun j : Fin i => (b (j.castLE i.2.le) : ℝ) : Fin m ⊕ Fin i → ℝ) =
          Sum.elim t fun j : Fin i => (b' (j.castLE i.2.le) : ℝ) := by
        funext x
        rcases x with x | j
        · rfl
        · simp only [Sum.elim_inr]
          rw [ih (j.castLE i.2.le) (by simp only [Fin.val_castLE]; have := j.isLt; omega)]
      have h1 := hb i
      have h2 := hb' i
      unfold slotv at h1 h2
      rw [e] at h1
      have h3 : |((b i - b' i : ℤ) : ℝ)| < 1 := by
        rw [abs_lt]
        push_cast
        constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]
      have h4 : |b i - b' i| < 1 := by exact_mod_cast h3
      have h5 := Int.abs_lt_one_iff.mp h4
      omega
  funext i
  exact key (i.val + 1) i (Nat.lt_succ_self _)

/-- trapezoid: 0 outside (0, lam), 1 on [w, lam - w] -/
noncomputable def trap (lam w s : ℝ) : ℝ := max (min (min s (lam - s) / w) 1) 0

/-- tent of radius 1/4 around 0 -/
noncomputable def tent (v : ℝ) : ℝ := max (1 - 4 * |v|) 0

theorem trap_mem (lam w s : ℝ) : 0 ≤ trap lam w s ∧ trap lam w s ≤ 1 :=
  ⟨le_max_right _ _, max_le (min_le_right _ _) zero_le_one⟩

theorem trap_ne (lam w s : ℝ) (hw : 0 < w) (h : trap lam w s ≠ 0) : 0 < s ∧ s < lam := by
  unfold trap at h
  by_contra hc
  apply h
  apply max_eq_right
  refine (min_le_left _ _).trans ?_
  apply div_nonpos_of_nonpos_of_nonneg _ hw.le
  rw [not_and_or, not_lt, not_lt] at hc
  rcases hc with hc | hc
  · exact (min_le_left _ _).trans hc
  · exact (min_le_right _ _).trans (by linarith)

theorem trap_one (lam w s : ℝ) (hw : 0 < w) (h1 : w ≤ s) (h2 : s ≤ lam - w) : trap lam w s = 1 := by
  unfold trap
  have : 1 ≤ min s (lam - s) / w := by
    rw [le_div_iff₀ hw, one_mul]
    exact le_min h1 (by linarith)
  rw [min_eq_right this, max_eq_left zero_le_one]

theorem trap_lip (lam w s s' : ℝ) (hw : 0 < w) : |trap lam w s - trap lam w s'| ≤ 1 / w * |s - s'| := by
  unfold trap
  refine (abs_max_sub_max_le_abs _ _ _).trans ?_
  refine (abs_min_sub_min_le_max _ _ _ _).trans ?_
  rw [sub_self, abs_zero, max_eq_left (abs_nonneg _), ← sub_div, abs_div, abs_of_pos hw, div_eq_mul_inv,
    one_div, mul_comm]
  apply mul_le_mul_of_nonneg_left _ (inv_nonneg.mpr hw.le)
  refine (abs_min_sub_min_le_max _ _ _ _).trans ?_
  apply max_le le_rfl
  rw [show lam - s - (lam - s') = -(s - s') by ring, abs_neg]

theorem tent_mem (v : ℝ) : 0 ≤ tent v ∧ tent v ≤ 1 :=
  ⟨le_max_right _ _, max_le (by linarith [abs_nonneg v]) zero_le_one⟩

theorem tent_zero : tent 0 = 1 := by
  unfold tent
  rw [abs_zero, mul_zero, sub_zero, max_eq_left zero_le_one]

theorem tent_ne (v : ℝ) (h : tent v ≠ 0) : |v| ≤ 1 / 4 := by
  unfold tent at h
  by_contra hc
  apply h
  apply max_eq_right
  push Not at hc
  linarith

theorem tent_lip (v v' : ℝ) : |tent v - tent v'| ≤ 4 * |v - v'| := by
  unfold tent
  refine (abs_max_sub_max_le_abs _ _ _).trans ?_
  rw [show 1 - 4 * |v| - (1 - 4 * |v'|) = 4 * (|v'| - |v|) by ring, abs_mul, abs_of_pos (by norm_num : (0:ℝ) < 4)]
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  rw [abs_sub_comm v v']
  exact abs_abs_sub_abs_le_abs_sub v' v

section Front2
variable (n : ℕ) (M : ℕ → ℕ)

/-- the front bump: trapezoids on the quotient slots, tents on the digit slots -/
noncomputable def psi (lam : ℕ → ℝ) (w : ℝ) (v : Fin (n + n) → ℝ) : ℝ :=
  ∏ j : Fin n, (trap (lam j) w (1 / 4 - v (Fin.castAdd n j)) * tent (v (Fin.natAdd n j)))

theorem psi_mem (lam : ℕ → ℝ) (w : ℝ) (v : Fin (n + n) → ℝ) : 0 ≤ psi n lam w v ∧ psi n lam w v ≤ 1 := by
  unfold psi
  constructor
  · exact Finset.prod_nonneg fun j _ => mul_nonneg (trap_mem _ _ _).1 (tent_mem _).1
  · exact Finset.prod_le_one (fun j _ => mul_nonneg (trap_mem _ _ _).1 (tent_mem _).1)
      (fun j _ => mul_le_one₀ (trap_mem _ _ _).2 (tent_mem _).1 (tent_mem _).2)

theorem psi_supp (lam : ℕ → ℝ) (w : ℝ) (hw : 0 < w) (hlam : ∀ j, lam j ≤ 1 / 2) (v : Fin (n + n) → ℝ)
    (hv : psi n lam w v ≠ 0) (i : Fin (n + n)) : |v i| ≤ 1 / 4 := by
  unfold psi at hv
  rw [Finset.prod_ne_zero_iff] at hv
  refine Fin.addCases (fun j => ?_) (fun j => ?_) i
  · have h := trap_ne _ _ _ hw (left_ne_zero_of_mul (hv j (Finset.mem_univ _)))
    rw [abs_le]
    constructor <;> linarith [h.1, h.2, hlam j]
  · exact tent_ne _ (right_ne_zero_of_mul (hv j (Finset.mem_univ _)))

theorem psi_lip (lam : ℕ → ℝ) (w : ℝ) (hw : 0 < w) :
    LipschitzWith (Real.toNNReal (n * (1 / w + 4))) (psi n lam w) := by
  have hK : 0 ≤ (n : ℝ) * (1 / w + 4) := by positivity
  refine LipschitzWith.of_dist_le_mul fun v v' => ?_
  rw [Real.coe_toNNReal _ hK, Real.dist_eq]
  unfold psi
  refine (prod_sub_prod_le _ _ _
    (fun j => ⟨mul_nonneg (trap_mem _ _ _).1 (tent_mem _).1,
      mul_le_one₀ (trap_mem _ _ _).2 (tent_mem _).1 (tent_mem _).2⟩)
    (fun j => ⟨mul_nonneg (trap_mem _ _ _).1 (tent_mem _).1,
      mul_le_one₀ (trap_mem _ _ _).2 (tent_mem _).1 (tent_mem _).2⟩)).trans ?_
  have hterm : ∀ j : Fin n, |trap (lam j) w (1 / 4 - v (Fin.castAdd n j)) * tent (v (Fin.natAdd n j)) -
      trap (lam j) w (1 / 4 - v' (Fin.castAdd n j)) * tent (v' (Fin.natAdd n j))| ≤ (1 / w + 4) * dist v v' := by
    intro j
    obtain ⟨A, hA⟩ : ∃ A, A = trap (lam j) w (1 / 4 - v (Fin.castAdd n j)) := ⟨_, rfl⟩
    obtain ⟨A', hA'⟩ : ∃ A', A' = trap (lam j) w (1 / 4 - v' (Fin.castAdd n j)) := ⟨_, rfl⟩
    obtain ⟨T, hT⟩ : ∃ T, T = tent (v (Fin.natAdd n j)) := ⟨_, rfl⟩
    obtain ⟨T', hT'⟩ : ∃ T', T' = tent (v' (Fin.natAdd n j)) := ⟨_, rfl⟩
    have h1 : |A - A'| ≤ 1 / w * dist v v' := by
      rw [hA, hA']
      refine (trap_lip _ _ _ _ hw).trans ?_
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      rw [show 1 / 4 - v (Fin.castAdd n j) - (1 / 4 - v' (Fin.castAdd n j)) =
        -(v (Fin.castAdd n j) - v' (Fin.castAdd n j)) by ring, abs_neg, ← Real.dist_eq]
      exact dist_le_pi_dist v v' _
    have h2 : |T - T'| ≤ 4 * dist v v' := by
      rw [hT, hT']
      refine (tent_lip _ _).trans ?_
      apply mul_le_mul_of_nonneg_left _ (by norm_num)
      rw [← Real.dist_eq]
      exact dist_le_pi_dist v v' _
    have hA1 : 0 ≤ A' ∧ A' ≤ 1 := by rw [hA']; exact trap_mem _ _ _
    have hT1 : 0 ≤ T ∧ T ≤ 1 := by rw [hT]; exact tent_mem _
    rw [← hA, ← hA', ← hT, ← hT', show A * T - A' * T' = (A - A') * T + A' * (T - T') by ring]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul, abs_of_nonneg hT1.1, abs_of_nonneg hA1.1]
    have t1 : |A - A'| * T ≤ |A - A'| := mul_le_of_le_one_right (abs_nonneg _) hT1.2
    have t2 : A' * |T - T'| ≤ |T - T'| := mul_le_of_le_one_left (abs_nonneg _) hA1.2
    linarith
  refine (Finset.sum_le_sum fun j _ => hterm j).trans ?_
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  linarith

/-- the lattice point of the digit vector r: quotients, then digits -/
def bf (r : ℕ → ℤ) : Fin (n + n) → ℤ :=
  fun i => if i.val < n then hq M r (n - 1 - i.val) (i.val + 1) else r (i.val - n)

theorem bx_bf_q (r : ℕ → ℤ) (j : ℕ) (hj : j < n) : bx n (bf n M r) j = hq M r (n - 1 - j) (j + 1) := by
  unfold bx bf
  rw [dif_pos (by omega)]
  simp only
  rw [if_pos hj]

theorem hq_step (r : ℕ → ℤ) (j : ℕ) (hj : j < n) :
    hq M r (n - j) j = r j + (M j : ℤ) * hq M r (n - 1 - j) (j + 1) := by
  have : n - j = (n - 1 - j) + 1 := by omega
  rw [this, hq_succ]

theorem pre_bf (r : ℕ → ℤ) (t : Fin 1 → ℝ) (ht : t 0 = (hq M r n 0 : ℝ)) (j : ℕ) (hj : j < n) :
    pre n t (bf n M r) j = (hq M r (n - j) j : ℝ) := by
  unfold pre
  by_cases h0 : j = 0
  · rw [if_pos h0, ht, h0, Nat.sub_zero]
  · rw [if_neg h0, bx_bf_q n M r (j - 1) (by omega)]
    have e1 : n - 1 - (j - 1) = n - j := by omega
    have e2 : j - 1 + 1 = j := by omega
    rw [e1, e2]

theorem slot_q_bf (r : ℕ → ℤ) (t : Fin 1 → ℝ) (ht : t 0 = (hq M r n 0 : ℝ)) (i : Fin (n + n)) (hi : i.val < n)
    (hM : 0 < M i.val) :
    slotv 1 (n + n) (Pf n M) t (bf n M r) i = 1 / 4 - (r i.val : ℝ) / (M i.val : ℝ) := by
  rw [slot_q n M t _ i hi, pre_bf n M r t ht i.val hi, hq_step n M r i.val hi]
  have e : bf n M r i = hq M r (n - 1 - i.val) (i.val + 1) := by
    unfold bf
    rw [if_pos hi]
  have hM' : (M i.val : ℝ) ≠ 0 := by positivity
  rw [e]
  push_cast
  field_simp
  ring

theorem slot_d_bf (r : ℕ → ℤ) (t : Fin 1 → ℝ) (ht : t 0 = (hq M r n 0 : ℝ)) (i : Fin (n + n)) (hi : n ≤ i.val) :
    slotv 1 (n + n) (Pf n M) t (bf n M r) i = 0 := by
  have := i.isLt
  rw [slot_d n M t _ i hi, pre_bf n M r t ht (i.val - n) (by omega), hq_step n M r (i.val - n) (by omega),
    bx_bf_q n M r (i.val - n) (by omega)]
  have e : bf n M r i = r (i.val - n) := by
    unfold bf
    rw [if_neg (by omega)]
  rw [e]
  push_cast
  ring

theorem psi_bf (lam : ℕ → ℝ) (w : ℝ) (r : ℕ → ℤ) (t : Fin 1 → ℝ) (ht : t 0 = (hq M r n 0 : ℝ))
    (hM : ∀ j, j < n → 0 < M j) :
    psi n lam w (slotv 1 (n + n) (Pf n M) t (bf n M r)) =
      ∏ j : Fin n, trap (lam j) w ((r j : ℝ) / (M j : ℝ)) := by
  unfold psi
  apply Finset.prod_congr rfl
  intro j _
  rw [slot_q_bf n M r t ht (Fin.castAdd n j) j.isLt (hM _ j.isLt),
    slot_d_bf n M r t ht (Fin.natAdd n j) (by simp), tent_zero, mul_one]
  simp

/-- THE FRONT FORMULA: at the point t = mixed-radix value of the digits r, the combined patch (digit slots in
front, a patch on the digits behind) is the product of the trapezoids of the normalised digits and the back patch
evaluated at the digits. -/
theorem front_V (d' : ℕ) (Pb : (i : Fin d') → MvPolynomial (Fin n ⊕ Fin i) ℝ) (φ' : (Fin d' → ℝ) → ℝ)
    (hφs : ∀ x, φ' x ≠ 0 → ∀ i, |x i| ≤ 1 / 4) (lam : ℕ → ℝ) (w : ℝ) (hw : 0 < w) (hlam : ∀ j, lam j ≤ 1 / 2)
    (r : ℕ → ℤ) (t : Fin 1 → ℝ) (ht : t 0 = (hq M r n 0 : ℝ)) (hM : ∀ j, j < n → 0 < M j)
    (hr : ∀ j, j < n → 0 ≤ r j ∧ r j < M j) :
    Vp 1 (n + n + d') (Pc 1 (n + n) n d' (Fin.natAdd n) (Pf n M) Pb) (phic (n + n) d' (psi n lam w) φ') t =
      (∏ j : Fin n, trap (lam j) w ((r j : ℝ) / (M j : ℝ))) * Vp n d' Pb φ' (fun j => (r j : ℝ)) := by
  have hbnd : ∀ i, -(3 / 4) < slotv 1 (n + n) (Pf n M) t (bf n M r) i ∧
      slotv 1 (n + n) (Pf n M) t (bf n M r) i ≤ 1 / 4 := by
    intro i
    by_cases hi : i.val < n
    · rw [slot_q_bf n M r t ht i hi (hM _ hi)]
      have hMp : (0 : ℝ) < M i.val := by exact_mod_cast hM _ hi
      have h0 : (0 : ℝ) ≤ r i.val := by exact_mod_cast (hr _ hi).1
      have h1 : (r i.val : ℝ) < M i.val := by exact_mod_cast (hr _ hi).2
      have h2 : (r i.val : ℝ) / (M i.val : ℝ) < 1 := by rw [div_lt_one hMp]; exact h1
      have h3 : 0 ≤ (r i.val : ℝ) / (M i.val : ℝ) := div_nonneg h0 hMp.le
      constructor <;> linarith
    · rw [slot_d_bf n M r t ht i (by omega)]
      constructor <;> norm_num
  rw [Vc_value 1 (n + n) n d' (Fin.natAdd n) (Pf n M) Pb (psi n lam w) φ' hφs t (bf n M r) ?_,
    psi_bf n M lam w r t ht hM]
  · congr 2
    funext j
    unfold bf
    rw [if_neg (by simp)]
    simp
  · intro bf' hbf'
    apply slot_unique' 1 (n + n) (Pf n M) t bf' (bf n M r) _ hbnd
    intro i
    have := abs_le.mp (psi_supp n lam w hw hlam _ hbf' i)
    constructor <;> linarith [this.1, this.2]

end Front2
end OMA.L2

namespace OMA.L2
open Finset
open scoped BigOperators NNReal

/-- Averaging over translates: if g has sum at least a (T + R) + R on [0, T + R) and all shifts s i are at most R,
then some translate t0 < T has sum of g over t0 + s(A) at least a |A|. -/
theorem translate_pigeon {ι : Type} (A : Finset ι) (s : ι → ℕ) (g : ℕ → ℝ) (hg : ∀ t, 0 ≤ g t ∧ g t ≤ 1)
    (T R : ℕ) (hT : 0 < T) (hs : ∀ i ∈ A, s i ≤ R) (a : ℝ) (ha : 0 ≤ a)
    (h : a * ((T + R : ℕ) : ℝ) + R ≤ ∑ t ∈ Finset.range (T + R), g t) :
    ∃ t0, t0 < T ∧ a * A.card ≤ ∑ i ∈ A, g (t0 + s i) := by
  have hper : ∀ i ∈ A, a * T ≤ ∑ t0 ∈ Finset.range T, g (t0 + s i) := by
    intro i hi
    have hsi := hs i hi
    have e : T + R = s i + (T + (R - s i)) := by omega
    rw [e, Finset.sum_range_add, Finset.sum_range_add] at h
    have b1 : ∑ x ∈ Finset.range (s i), g x ≤ s i := by
      refine (Finset.sum_le_sum fun x _ => (hg x).2).trans ?_
      rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
    have b2 : ∑ x ∈ Finset.range (R - s i), g (s i + (T + x)) ≤ ((R - s i : ℕ) : ℝ) := by
      refine (Finset.sum_le_sum fun x _ => (hg _).2).trans ?_
      rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
    have e2 : ∑ t0 ∈ Finset.range T, g (t0 + s i) = ∑ x ∈ Finset.range T, g (s i + x) :=
      Finset.sum_congr rfl fun x _ => by rw [add_comm]
    rw [e2]
    have c1 : ((R - s i : ℕ) : ℝ) = (R : ℝ) - s i := by rw [Nat.cast_sub hsi]
    have c2 : ((s i + (T + (R - s i)) : ℕ) : ℝ) = (T : ℝ) + R := by rw [← e]; push_cast; ring
    rw [c2] at h
    rw [c1] at b2
    have hR : (0 : ℝ) ≤ a * R := mul_nonneg ha (Nat.cast_nonneg _)
    linarith
  have hsum : ∑ t0 ∈ Finset.range T, a * A.card ≤ ∑ t0 ∈ Finset.range T, ∑ i ∈ A, g (t0 + s i) := by
    rw [Finset.sum_comm, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    calc (T : ℝ) * (a * A.card) = ∑ i ∈ A, a * T := by
          rw [Finset.sum_const, nsmul_eq_mul]; ring
      _ ≤ _ := Finset.sum_le_sum hper
  obtain ⟨t0, ht0, hle⟩ := Finset.exists_le_of_sum_le (Finset.nonempty_range_iff.mpr hT.ne') hsum
  exact ⟨t0, Finset.mem_range.mp ht0, hle⟩

/-- Admissibility through the mixed-radix map with doubled radices. -/
theorem admissible_dbl (k n : ℕ) (hk : 2 ≤ k) (N : Fin n → ℕ) (N0 : ℕ) (t0 : ℕ)
    (htile : t0 + ∏ i, (2 * N i) ≤ N0) (f : (Fin 1 → ℤ) → ℝ)
    (hF : (∀ x ∈ Fintype.piFinset (fun _ : Fin 1 => Ico (0 : ℤ) N0), f x ∈ Set.Icc (0 : ℝ) 1) ∧
      ∀ u v : Fin 1 → ℤ, v ≠ 0 → ∃ j < k, (∃ i, ¬ (0 ≤ u i + j * v i ∧ u i + j * v i < N0)) ∨
        f (u + (j : ℤ) • v) = 0) :
    (∀ x ∈ Fintype.piFinset (fun i => Ico (0 : ℤ) (N i)),
        f (fun _ => (t0 : ℤ) + mr (fun i => 2 * N i) x) ∈ Set.Icc (0 : ℝ) 1) ∧
      ∀ u v : Fin n → ℤ, v ≠ 0 → ∃ j < k, (∃ i, ¬ (0 ≤ u i + j * v i ∧ u i + j * v i < N i)) ∨
        f (fun _ => (t0 : ℤ) + mr (fun i => 2 * N i) (u + (j : ℤ) • v)) = 0 := by
  obtain ⟨h1, h2⟩ := admissible_tile k n hk (fun i => 2 * N i) N0 t0 htile f hF
  have hle : ∀ i, (N i : ℤ) ≤ ((2 * N i : ℕ) : ℤ) := fun i => by
    exact_mod_cast Nat.le_mul_of_pos_left (N i) two_pos
  refine ⟨fun x hx => h1 x ?_, fun u v hv => ?_⟩
  · rw [Fintype.mem_piFinset] at hx ⊢
    intro i
    have := Finset.mem_Ico.mp (hx i)
    exact Finset.mem_Ico.mpr ⟨this.1, lt_of_lt_of_le this.2 (hle i)⟩
  · obtain ⟨j, hj, h⟩ := h2 u v hv
    refine ⟨j, hj, h.imp (fun ⟨i, hi⟩ => ⟨i, fun hc => hi ⟨hc.1, lt_of_lt_of_le hc.2 (hle i)⟩⟩) id⟩

theorem cnt_low (l : ℕ) (c : ℝ) : ((Finset.range l).filter (fun a : ℕ => (a : ℝ) < c)).card ≤ ⌈c⌉₊ := by
  rw [← Finset.card_range ⌈c⌉₊]
  apply Finset.card_le_card
  intro a ha
  rw [Finset.mem_filter] at ha
  exact Finset.mem_range.mpr (Nat.lt_ceil.mpr ha.2)

theorem cnt_high (l : ℕ) (c : ℝ) : ((Finset.range l).filter (fun a : ℕ => (l : ℝ) - c < a)).card ≤ ⌈c⌉₊ := by
  rw [← Finset.card_range ⌈c⌉₊]
  apply Finset.card_le_card_of_injOn (fun a => l - 1 - a)
  · intro a ha
    rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_range] at ha
    rw [Finset.mem_coe, Finset.mem_range, Nat.lt_ceil]
    have h1 : a + 1 ≤ l := ha.1
    have e : ((l - 1 - a : ℕ) : ℝ) = (l : ℝ) - 1 - a := by
      rw [Nat.sub_sub, Nat.cast_sub (by omega)]
      push_cast
      ring
    rw [e]
    linarith [ha.2]
  · intro a ha a' ha' h
    rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_range] at ha ha'
    simp only at h
    omega

/-- the trapezoid of a digit differs from one on at most 2 (w M + 1) values -/
theorem trap_defect (l M : ℕ) (hM : 0 < M) (w : ℝ) (hw : 0 < w) :
    ∑ a ∈ Finset.range l, (1 - trap ((l : ℝ) / M) w ((a : ℝ) / M)) ≤ 2 * (w * M + 1) := by
  have hMp : (0 : ℝ) < M := by exact_mod_cast hM
  have hpt : ∀ a : ℕ, 1 - trap ((l : ℝ) / M) w ((a : ℝ) / M) ≤
      (if (a : ℝ) < w * M then (1 : ℝ) else 0) + (if (l : ℝ) - w * M < a then (1 : ℝ) else 0) := by
    intro a
    by_cases h1 : (a : ℝ) < w * M
    · rw [if_pos h1]
      have := (trap_mem ((l : ℝ) / M) w ((a : ℝ) / M)).1
      split_ifs <;> linarith
    · by_cases h2 : (l : ℝ) - w * M < a
      · rw [if_pos h2]
        have := (trap_mem ((l : ℝ) / M) w ((a : ℝ) / M)).1
        split_ifs <;> linarith
      · rw [if_neg h1, if_neg h2]
        push Not at h1 h2
        rw [trap_one _ _ _ hw]
        · norm_num
        · rw [le_div_iff₀ hMp]; exact h1
        · rw [div_le_iff₀ hMp, sub_mul, div_mul_cancel₀ _ hMp.ne']
          linarith
  refine (Finset.sum_le_sum fun a _ => hpt a).trans ?_
  rw [Finset.sum_add_distrib, Finset.sum_boole, Finset.sum_boole]
  have c1 : (((Finset.range l).filter (fun a : ℕ => (a : ℝ) < w * M)).card : ℝ) ≤ ⌈w * M⌉₊ := by
    exact_mod_cast cnt_low l (w * M)
  have c2 : (((Finset.range l).filter (fun a : ℕ => (l : ℝ) - w * M < a)).card : ℝ) ≤ ⌈w * M⌉₊ := by
    exact_mod_cast cnt_high l (w * M)
  have c3 : (⌈w * M⌉₊ : ℝ) < w * M + 1 := Nat.ceil_lt_add_one (by positivity)
  linarith

/-- marginal of a function of one coordinate over a product of Fin types -/
theorem marginal (n : ℕ) (l : Fin n → ℕ) (j : Fin n) (g : ℕ → ℝ) :
    ∃ C : ℕ, C * l j = Fintype.card ((i : Fin n) → Fin (l i)) ∧
      ∑ y : (i : Fin n) → Fin (l i), g (y j) = C * ∑ a ∈ Finset.range (l j), g a := by
  classical
  refine ⟨Fintype.card ((i : {i : Fin n // i ≠ j}) → Fin (l i)), ?_, ?_⟩
  · rw [Fintype.card_congr (Equiv.piSplitAt j (fun i => Fin (l i))), Fintype.card_prod, Fintype.card_fin,
      mul_comm]
  · rw [Fintype.sum_equiv (Equiv.piSplitAt j (fun i => Fin (l i))) (fun y => g (y j))
      (fun p : Fin (l j) × ((i : {i : Fin n // i ≠ j}) → Fin (l i)) => g (p.1 : ℕ)) (fun y => rfl),
      Fintype.sum_prod_type]
    simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    rw [← Finset.mul_sum, Fin.sum_univ_eq_sum_range (fun a => g a) (l j)]

/-- FRINGE: the product of the trapezoids differs from one on a small part of the sub-box -/
theorem fringe_bound (n : ℕ) (l M : Fin n → ℕ) (w ε : ℝ) (hw : 0 < w) (hM : ∀ j, 0 < M j)
    (hB : ∀ j, 2 * (w * M j + 1) ≤ ε * l j) :
    ∑ y : (i : Fin n) → Fin (l i), (1 - ∏ j, trap ((l j : ℝ) / M j) w (((y j : ℕ) : ℝ) / M j)) ≤
      n * ε * Fintype.card ((i : Fin n) → Fin (l i)) := by
  have hpt : ∀ y : (i : Fin n) → Fin (l i), (1 - ∏ j, trap ((l j : ℝ) / M j) w (((y j : ℕ) : ℝ) / M j)) ≤
      ∑ j, (1 - trap ((l j : ℝ) / M j) w (((y j : ℕ) : ℝ) / M j)) := by
    intro y
    have h := prod_sub_prod_le Finset.univ (fun j => trap ((l j : ℝ) / M j) w (((y j : ℕ) : ℝ) / M j))
      (fun _ => (1 : ℝ)) (fun j => trap_mem _ _ _) (fun _ => ⟨zero_le_one, le_rfl⟩)
    rw [Finset.prod_const_one] at h
    have h2 : ∑ j, |trap ((l j : ℝ) / M j) w (((y j : ℕ) : ℝ) / M j) - 1| =
        ∑ j, (1 - trap ((l j : ℝ) / M j) w (((y j : ℕ) : ℝ) / M j)) := by
      apply Finset.sum_congr rfl
      intro j _
      rw [abs_sub_comm, abs_of_nonneg (by linarith [(trap_mem ((l j : ℝ) / M j) w (((y j : ℕ) : ℝ) / M j)).2])]
    rw [h2] at h
    linarith [(abs_le.mp h).1]
  refine (Finset.sum_le_sum fun y _ => hpt y).trans ?_
  rw [Finset.sum_comm]
  have hj : ∀ j : Fin n, ∑ y : (i : Fin n) → Fin (l i), (1 - trap ((l j : ℝ) / M j) w (((y j : ℕ) : ℝ) / M j)) ≤
      ε * Fintype.card ((i : Fin n) → Fin (l i)) := by
    intro j
    obtain ⟨C, hC, hs⟩ := marginal n l j (fun a => 1 - trap ((l j : ℝ) / M j) w ((a : ℝ) / M j))
    rw [hs, ← hC]
    push_cast
    have := trap_defect (l j) (M j) (hM j) w hw
    have hC0 : (0 : ℝ) ≤ C := Nat.cast_nonneg _
    calc (C : ℝ) * ∑ a ∈ Finset.range (l j), (1 - trap ((l j : ℝ) / M j) w ((a : ℝ) / M j))
        ≤ C * (ε * l j) := mul_le_mul_of_nonneg_left (this.trans (hB j)) hC0
      _ = ε * (C * l j) := by ring
  refine (Finset.sum_le_sum fun j _ => hj j).trans ?_
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  linarith

/-- SCORE TRANSFER: weights T close to one on average keep a positive score, also at a lower level. -/
theorem score_transfer {Y : Type} [Fintype Y] (F V T : Y → ℝ) (Λ Λ2 e δ : ℝ)
    (hF : ∀ y, 0 ≤ F y ∧ F y ≤ 1) (hV : ∀ y, 0 ≤ V y ∧ V y ≤ 1) (hT : ∀ y, 0 ≤ T y ∧ T y ≤ 1)
    (hΛ2 : Λ2 ≤ Λ) (hΛ0 : 0 ≤ Λ) (hΛ1 : Λ ≤ 1)
    (hsc : e * Fintype.card Y ≤ ∑ y, (F y - Λ) * V y) (hfr : ∑ y, (1 - T y) ≤ δ * Fintype.card Y) :
    (e - δ) * Fintype.card Y ≤ ∑ y, (F y - Λ2) * (T y * V y) := by
  have hpt : ∀ y, (F y - Λ) * V y - (1 - T y) ≤ (F y - Λ2) * (T y * V y) := by
    intro y
    have h1 : (F y - Λ) * (T y * V y) ≤ (F y - Λ2) * (T y * V y) :=
      mul_le_mul_of_nonneg_right (by linarith) (mul_nonneg (hT y).1 (hV y).1)
    have h2 : (F y - Λ) * V y * (1 - T y) ≤ 1 * (1 - T y) := by
      apply mul_le_mul_of_nonneg_right _ (by linarith [(hT y).2])
      have : (F y - Λ) * V y ≤ 1 * 1 := by
        by_cases hneg : F y - Λ ≤ 0
        · have := mul_nonpos_of_nonpos_of_nonneg hneg (hV y).1
          linarith
        · push Not at hneg
          exact mul_le_mul (by linarith [(hF y).2]) (hV y).2 (hV y).1 zero_le_one
      linarith
    have e1 : (F y - Λ) * (T y * V y) = (F y - Λ) * V y - (F y - Λ) * V y * (1 - T y) := by ring
    linarith
  have := Finset.sum_le_sum (fun y (_ : y ∈ Finset.univ) => hpt y)
  rw [Finset.sum_sub_distrib] at this
  linarith

end OMA.L2

namespace OMA.L2
open Finset
open scoped BigOperators NNReal

/-- extension of a real vector by zeros -/
noncomputable def lx {n : ℕ} (lam : Fin n → ℝ) : ℕ → ℝ := fun i => if h : i < n then lam ⟨i, h⟩ else 0

theorem zx_fin {n : ℕ} (z : Fin n → ℤ) (j : Fin n) : zx z j.val = z j := by
  unfold zx
  rw [dif_pos j.isLt]

theorem Mx_fin {n : ℕ} (M : Fin n → ℕ) (j : Fin n) : Mx M j.val = M j := by
  unfold Mx
  rw [dif_pos j.isLt]

theorem lx_fin {n : ℕ} (lam : Fin n → ℝ) (j : Fin n) : lx lam j.val = lam j := by
  unfold lx
  rw [dif_pos j.isLt]

/-- the front formula for Fin-indexed radices and digits -/
theorem front_V_fin (n d' : ℕ) (M : Fin n → ℕ) (hM : ∀ j, 0 < M j)
    (Pb : (i : Fin d') → MvPolynomial (Fin n ⊕ Fin i) ℝ) (φ' : (Fin d' → ℝ) → ℝ)
    (hφs : ∀ x, φ' x ≠ 0 → ∀ i, |x i| ≤ 1 / 4) (lam : Fin n → ℝ) (w : ℝ) (hw : 0 < w)
    (hlam : ∀ j, lam j ≤ 1 / 2) (z : Fin n → ℤ) (hz : z ∈ Fintype.piFinset (fun i => Ico (0 : ℤ) (M i))) :
    Vp 1 (n + n + d') (Pc 1 (n + n) n d' (Fin.natAdd n) (Pf n (Mx M)) Pb)
        (phic (n + n) d' (psi n (lx lam) w) φ') (fun _ => ((mr M z : ℤ) : ℝ)) =
      (∏ j : Fin n, trap (lam j) w ((z j : ℝ) / (M j : ℝ))) * Vp n d' Pb φ' (fun j => (z j : ℝ)) := by
  have h1 : ∀ j, lx lam j ≤ 1 / 2 := by
    intro j
    unfold lx
    split_ifs
    · exact hlam _
    · norm_num
  have h2 : (fun _ : Fin 1 => ((mr M z : ℤ) : ℝ)) 0 = (hq (Mx M) (zx z) n 0 : ℝ) := by
    show ((mr M z : ℤ) : ℝ) = _
    rw [mr_eq_hq]
  have h3 : ∀ j, j < n → 0 < Mx M j := by
    intro j hj
    unfold Mx
    rw [dif_pos hj]
    exact hM _
  have h4 : ∀ j, j < n → 0 ≤ zx z j ∧ zx z j < Mx M j := by
    intro j hj
    unfold zx Mx
    rw [dif_pos hj, dif_pos hj]
    have := Finset.mem_Ico.mp (Fintype.mem_piFinset.mp hz ⟨j, hj⟩)
    exact this
  rw [front_V n (Mx M) d' Pb φ' hφs (lx lam) w hw h1 (zx z) _ h2 h3 h4]
  simp only [zx_fin, Mx_fin, lx_fin]

/-- CORE TRANSFER (no numerics). A patch of rank d' on a sub-box (step q', corner u', sides l') of a box with
radices M, with score e at level Lam for z -> f (t0 + mr M z), gives on the progression
t0 + mr M u' + q' * [0, prod M) the patch with the 2n digit slots in front, with score e - n eps in sums. -/
theorem core_transfer (n d' : ℕ) (M : Fin n → ℕ) (hM : ∀ i, 0 < M i) (N0 t0 q' : ℕ) (u' l' : Fin n → ℕ)
    (hu : ∀ i j, j < l' i → u' i + q' * j < M i) (hu' : ∀ i, u' i < M i) (hl : ∀ i, 2 * l' i ≤ M i)
    (hroom : t0 + ∏ i, M i + q' * ∏ i, M i ≤ N0)
    (f : (Fin 1 → ℤ) → ℝ)
    (hval : ∀ x ∈ Fintype.piFinset (fun _ : Fin 1 => Ico (0 : ℤ) N0), f x ∈ Set.Icc (0 : ℝ) 1)
    (Pb : (i : Fin d') → MvPolynomial (Fin n ⊕ Fin i) ℝ) (φ' : (Fin d' → ℝ) → ℝ)
    (hφ : ∀ x, 0 ≤ φ' x ∧ φ' x ≤ 1) (hφs : ∀ x, φ' x ≠ 0 → ∀ i, |x i| ≤ 1 / 4)
    (Λ Λ2 e ε w : ℝ) (hw : 0 < w) (hΛ2 : Λ2 ≤ Λ) (hΛ0 : 0 ≤ Λ) (hΛ1 : Λ ≤ 1)
    (hB : ∀ j, 2 * (w * (M j : ℝ) + 1) ≤ ε * l' j)
    (hsc : e * Fintype.card ((i : Fin n) → Fin (l' i)) ≤ ∑ y : (i : Fin n) → Fin (l' i),
      (f (fun _ => (t0 : ℤ) + mr M (fun i => ((u' i + q' * (y i : ℕ) : ℕ) : ℤ))) - Λ) *
        Vp n d' Pb φ' (fun i => ((y i : ℕ) : ℝ))) :
    (∀ j, j < ∏ i, M i → t0 + (mr M (fun i => (u' i : ℤ))).toNat + q' * j < N0) ∧
    (e - n * ε) * Fintype.card ((i : Fin n) → Fin (l' i)) ≤
      ∑ x : Fin 1 → Fin (∏ i, M i),
        (f (fun i => ((t0 + (mr M (fun i => (u' i : ℤ))).toNat + q' * (x i : ℕ) : ℕ) : ℤ)) - Λ2) *
          Vp 1 (n + n + d') (Pc 1 (n + n) n d' (Fin.natAdd n) (Pf n (Mx M)) Pb)
            (phic (n + n) d' (psi n (lx fun j => (l' j : ℝ) / (M j : ℝ)) w) φ') (fun i => ((x i : ℕ) : ℝ)) := by
  classical
  have hu0 : (fun i => (u' i : ℤ)) ∈ Fintype.piFinset (fun i => Ico (0 : ℤ) (M i)) := by
    rw [Fintype.mem_piFinset]
    intro i
    exact Finset.mem_Ico.mpr ⟨by positivity, by exact_mod_cast hu' i⟩
  have hmu := mr_mem M _ hu0
  have hU : (((mr M (fun i => (u' i : ℤ))).toNat : ℕ) : ℤ) = mr M (fun i => (u' i : ℤ)) :=
    Int.toNat_of_nonneg hmu.1
  have hUlt : (mr M (fun i => (u' i : ℤ))).toNat < ∏ i, M i := by
    have := hmu.2
    omega
  have hlam : ∀ j, (l' j : ℝ) / (M j : ℝ) ≤ 1 / 2 := by
    intro j
    have hMp : (0 : ℝ) < M j := by exact_mod_cast hM j
    rw [div_le_iff₀ hMp]
    have : ((2 * l' j : ℕ) : ℝ) ≤ M j := by exact_mod_cast hl j
    push_cast at this
    linarith
  constructor
  · intro j hj
    have h2 : q' * j ≤ q' * ∏ i, M i := Nat.mul_le_mul_left _ hj.le
    obtain ⟨a, ha⟩ : ∃ a, a = q' * j := ⟨_, rfl⟩
    obtain ⟨b, hb⟩ : ∃ b, b = q' * ∏ i, M i := ⟨_, rfl⟩
    rw [← ha, ← hb] at h2
    rw [← hb] at hroom
    rw [← ha]
    omega
  · obtain ⟨H, hH⟩ : ∃ H : ℤ → ℝ, H = fun s =>
        (f (fun _ => (t0 : ℤ) + mr M (fun i => (u' i : ℤ)) + q' * s) - Λ2) *
          Vp 1 (n + n + d') (Pc 1 (n + n) n d' (Fin.natAdd n) (Pf n (Mx M)) Pb)
            (phic (n + n) d' (psi n (lx fun j => (l' j : ℝ) / (M j : ℝ)) w) φ') (fun _ => (s : ℝ)) := ⟨_, rfl⟩
    have hA : ∑ x : Fin 1 → Fin (∏ i, M i),
        (f (fun i => ((t0 + (mr M (fun i => (u' i : ℤ))).toNat + q' * (x i : ℕ) : ℕ) : ℤ)) - Λ2) *
          Vp 1 (n + n + d') (Pc 1 (n + n) n d' (Fin.natAdd n) (Pf n (Mx M)) Pb)
            (phic (n + n) d' (psi n (lx fun j => (l' j : ℝ) / (M j : ℝ)) w) φ') (fun i => ((x i : ℕ) : ℝ)) =
        ∑ z ∈ Fintype.piFinset (fun i => Ico (0 : ℤ) (M i)), H (mr M z) := by
      rw [sum_box M H, ← Fin.sum_univ_eq_sum_range (fun a => H (a : ℤ)) (∏ i, M i)]
      refine Fintype.sum_equiv (Equiv.funUnique (Fin 1) (Fin (∏ i, M i))) _ _ (fun x => ?_)
      have e1 : (fun i : Fin 1 => ((t0 + (mr M (fun i => (u' i : ℤ))).toNat + q' * (x i : ℕ) : ℕ) : ℤ)) =
          fun _ => (t0 : ℤ) + mr M (fun i => (u' i : ℤ)) + q' * (((x 0 : ℕ) : ℤ)) := by
        funext i
        rw [Fin.fin_one_eq_zero i]
        push_cast
        rw [hU]
      have e2 : (fun i : Fin 1 => ((x i : ℕ) : ℝ)) = fun _ => ((((x 0 : ℕ) : ℤ)) : ℝ) := by
        funext i
        rw [Fin.fin_one_eq_zero i]
        push_cast
        rfl
      rw [e1, e2, hH]
      rfl
    rw [hA]
    obtain ⟨ι, hι⟩ : ∃ ι : ((i : Fin n) → Fin (l' i)) → (Fin n → ℤ), ι = fun y i => ((y i : ℕ) : ℤ) :=
      ⟨_, rfl⟩
    have hιbox : ∀ y, ι y ∈ Fintype.piFinset (fun i => Ico (0 : ℤ) (M i)) := by
      intro y
      rw [Fintype.mem_piFinset]
      intro i
      rw [hι]
      refine Finset.mem_Ico.mpr ⟨by positivity, ?_⟩
      have h1 := (y i).isLt
      have h2 := hl i
      have : (y i : ℕ) < M i := by omega
      show ((y i : ℕ) : ℤ) < (M i : ℤ)
      exact_mod_cast this
    have hιinj : Function.Injective ι := by
      intro y y' h
      funext i
      apply Fin.ext
      have := congrFun h i
      rw [hι] at this
      have this' : ((y i : ℕ) : ℤ) = ((y' i : ℕ) : ℤ) := this
      exact_mod_cast this'
    have hB1 : ∀ z ∈ Fintype.piFinset (fun i => Ico (0 : ℤ) (M i)), H (mr M z) =
        (f (fun _ => (t0 : ℤ) + mr M (fun i => (u' i : ℤ)) + q' * mr M z) - Λ2) *
          ((∏ j : Fin n, trap ((l' j : ℝ) / (M j : ℝ)) w ((z j : ℝ) / (M j : ℝ))) *
            Vp n d' Pb φ' (fun j => (z j : ℝ))) := by
      intro z hz
      rw [hH]
      simp only
      rw [front_V_fin n d' M hM Pb φ' hφs _ w hw hlam z hz]
    have hsub : Finset.univ.image ι ⊆ Fintype.piFinset (fun i => Ico (0 : ℤ) (M i)) := by
      intro z hz
      obtain ⟨y, -, rfl⟩ := Finset.mem_image.mp hz
      exact hιbox y
    rw [← Finset.sum_subset hsub, Finset.sum_image (fun y _ y' _ h => hιinj h)]
    · have hterm : ∀ y : (i : Fin n) → Fin (l' i), H (mr M (ι y)) =
          (f (fun _ => (t0 : ℤ) + mr M (fun i => ((u' i + q' * (y i : ℕ) : ℕ) : ℤ))) - Λ2) *
            ((∏ j : Fin n, trap ((l' j : ℝ) / (M j : ℝ)) w (((y j : ℕ) : ℝ) / (M j : ℝ))) *
              Vp n d' Pb φ' (fun i => ((y i : ℕ) : ℝ))) := by
        intro y
        rw [hB1 _ (hιbox y)]
        have efun : (fun i => ((u' i + q' * (y i : ℕ) : ℕ) : ℤ)) =
            (fun i => (u' i : ℤ)) + (q' : ℤ) • ι y := by
          funext i
          rw [hι]
          simp
        rw [efun, mr_add_smul, add_assoc]
        have ev : (fun j => ((ι y j : ℤ) : ℝ)) = fun i => ((y i : ℕ) : ℝ) := by
          funext j
          rw [hι]
          simp
        rw [ev]
        congr 2
        apply Finset.prod_congr rfl
        intro j _
        rw [hι]
        simp
      rw [Finset.sum_congr rfl (fun y _ => hterm y)]
      apply score_transfer _ _ _ Λ Λ2 e (n * ε) _ _ _ hΛ2 hΛ0 hΛ1 hsc
        (fringe_bound n l' M w ε hw hM hB)
      · intro y
        apply hval
        rw [Fintype.mem_piFinset]
        intro _
        have hp : (fun i => ((u' i + q' * (y i : ℕ) : ℕ) : ℤ)) ∈
            Fintype.piFinset (fun i => Ico (0 : ℤ) (M i)) := by
          rw [Fintype.mem_piFinset]
          intro i
          exact Finset.mem_Ico.mpr ⟨by positivity, by exact_mod_cast hu i _ (y i).isLt⟩
        have hm := mr_mem M _ hp
        have hr : t0 + ∏ i, M i ≤ N0 := by omega
        have hr' : (t0 : ℤ) + ((∏ i, M i : ℕ) : ℤ) ≤ N0 := by exact_mod_cast hr
        exact Finset.mem_Ico.mpr ⟨by linarith [hm.1, (Nat.cast_nonneg t0 : (0 : ℤ) ≤ t0)], by linarith [hm.2]⟩
      · intro y
        exact Vp_mem n d' Pb φ' hφ hφs _
      · intro y
        exact ⟨Finset.prod_nonneg fun j _ => (trap_mem _ _ _).1,
          Finset.prod_le_one (fun j _ => (trap_mem _ _ _).1) (fun j _ => (trap_mem _ _ _).2)⟩
    · intro z hz hnot
      rw [hB1 z hz]
      have hzb := Fintype.mem_piFinset.mp hz
      have hex : ∃ j, (l' j : ℤ) ≤ z j := by
        by_contra hc
        push Not at hc
        apply hnot
        refine Finset.mem_image.mpr ⟨fun i => ⟨(z i).toNat, ?_⟩, Finset.mem_univ _, ?_⟩
        · have := hc i
          have := (Finset.mem_Ico.mp (hzb i)).1
          omega
        · rw [hι]
          funext i
          exact Int.toNat_of_nonneg (Finset.mem_Ico.mp (hzb i)).1
      obtain ⟨j, hj⟩ := hex
      have hT0 : trap ((l' j : ℝ) / (M j : ℝ)) w ((z j : ℝ) / (M j : ℝ)) = 0 := by
        by_contra hne
        have h1 := (trap_ne _ _ _ hw hne).2
        have hMp : (0 : ℝ) < M j := by exact_mod_cast hM j
        rw [div_lt_div_iff_of_pos_right hMp] at h1
        have h2 : (l' j : ℝ) ≤ z j := by exact_mod_cast hj
        linarith
      rw [Finset.prod_eq_zero (Finset.mem_univ j) hT0, zero_mul, mul_zero]

end OMA.L2

namespace OMA.L2
open Finset
open scoped BigOperators

/-- a prime in (a, 2a] (Bertrand), 2 if a = 0 -/
noncomputable def nextP (a : ℕ) : ℕ :=
  if h : a ≠ 0 then Classical.choose (Nat.exists_prime_lt_and_le_two_mul a h) else 2

theorem nextP_spec (a : ℕ) (h : a ≠ 0) : (nextP a).Prime ∧ a < nextP a ∧ nextP a ≤ 2 * a := by
  unfold nextP
  rw [dif_pos h]
  exact Classical.choose_spec (Nat.exists_prime_lt_and_le_two_mul a h)

/-- the chain of primes above m: each in (previous, 2 * previous] -/
noncomputable def pseq (m : ℕ) : ℕ → ℕ
  | 0 => nextP m
  | (i + 1) => nextP (pseq m i)

theorem pseq_facts (m : ℕ) (hm : m ≠ 0) :
    ∀ i, (pseq m i).Prime ∧ m < pseq m i ∧ pseq m i ≤ 2 ^ (i + 1) * m
  | 0 => by
    obtain ⟨h1, h2, h3⟩ := nextP_spec m hm
    exact ⟨h1, h2, by simpa [pseq] using h3⟩
  | (i + 1) => by
    obtain ⟨h1, h2, h3⟩ := pseq_facts m hm i
    obtain ⟨g1, g2, g3⟩ := nextP_spec (pseq m i) (by omega)
    refine ⟨g1, by show m < nextP (pseq m i); omega, ?_⟩
    show nextP (pseq m i) ≤ 2 ^ (i + 1 + 1) * m
    calc nextP (pseq m i) ≤ 2 * pseq m i := g3
      _ ≤ 2 * (2 ^ (i + 1) * m) := Nat.mul_le_mul_left 2 h3
      _ = 2 ^ (i + 1 + 1) * m := by ring

theorem pseq_step (m : ℕ) (hm : m ≠ 0) (i : ℕ) : pseq m i < pseq m (i + 1) ∧ pseq m (i + 1) ≤ 2 * pseq m i := by
  obtain ⟨-, h2, -⟩ := pseq_facts m hm i
  obtain ⟨-, g2, g3⟩ := nextP_spec (pseq m i) (by omega)
  exact ⟨g2, g3⟩

theorem pseq_mono (m : ℕ) (hm : m ≠ 0) : StrictMono (pseq m) :=
  strictMono_nat_of_lt_succ fun i => (pseq_step m hm i).1

theorem pseq_ratio (m : ℕ) (hm : m ≠ 0) (i : ℕ) : ∀ e : ℕ, pseq m (i + e) ≤ 2 ^ e * pseq m i
  | 0 => by simp
  | (e + 1) => by
    have h1 := pseq_ratio m hm i e
    have h2 := (pseq_step m hm (i + e)).2
    calc pseq m (i + (e + 1)) = pseq m (i + e + 1) := rfl
      _ ≤ 2 * pseq m (i + e) := h2
      _ ≤ 2 * (2 ^ e * pseq m i) := Nat.mul_le_mul_left 2 h1
      _ = 2 ^ (e + 1) * pseq m i := by ring

/-- (A) Choice of the prime box: n distinct primes above Lb, pairwise within a factor 2^(n+1), whose product Q
satisfies Q <= X < 2^(n*n) * Q, provided 2^(n*n) * Lb^n <= X. -/
theorem primes_box (n : ℕ) (hn : 0 < n) (X Lb : ℕ) (hLb : 0 < Lb) (hX : 2 ^ (n * n) * Lb ^ n ≤ X) :
    ∃ N : Fin n → ℕ, (∀ i, (N i).Prime) ∧ Function.Injective N ∧ (∀ i j, N i ≤ 2 ^ (n + 1) * N j) ∧
      (∀ i, Lb < N i) ∧ (∏ i, N i ≤ X) ∧ X < 2 ^ (n * n) * ∏ i, N i := by
  classical
  have hn0 : n ≠ 0 := by omega
  have hLbX : Lb ≤ X := by
    calc Lb ≤ Lb ^ n := Nat.le_self_pow hn0 Lb
      _ = 1 * Lb ^ n := (one_mul _).symm
      _ ≤ 2 ^ (n * n) * Lb ^ n := Nat.mul_le_mul_right _ (Nat.one_le_two_pow)
      _ ≤ X := hX
  obtain ⟨m, hmdef⟩ : ∃ m : ℕ, m = Nat.findGreatest (fun m => 2 ^ (n * n) * m ^ n ≤ X) X := ⟨_, rfl⟩
  have hPm : 2 ^ (n * n) * m ^ n ≤ X := by
    rw [hmdef]
    exact Nat.findGreatest_spec (P := fun m => 2 ^ (n * n) * m ^ n ≤ X) hLbX hX
  have hLbm : Lb ≤ m := by
    rw [hmdef]
    exact Nat.le_findGreatest hLbX hX
  have hm0 : m ≠ 0 := by omega
  have hmX : m ≤ X := by
    rw [hmdef]
    exact Nat.findGreatest_le X
  have hmltX : m < X := by
    rcases Nat.lt_or_ge m X with h | h
    · exact h
    · exfalso
      have hmeq : m = X := le_antisymm hmX h
      have h1 : m ≤ m ^ n := Nat.le_self_pow hn0 m
      have h2 : 2 ≤ 2 ^ (n * n) := by
        calc 2 = 2 ^ 1 := (pow_one 2).symm
          _ ≤ 2 ^ (n * n) := Nat.pow_le_pow_right (by norm_num) (Nat.mul_pos hn hn)
      have h3 : 2 * m ≤ 2 ^ (n * n) * m ^ n := Nat.mul_le_mul h2 h1
      omega
  have hnP : X < 2 ^ (n * n) * (m + 1) ^ n := by
    by_contra hc
    rw [not_lt] at hc
    have := Nat.findGreatest_is_greatest (P := fun m => 2 ^ (n * n) * m ^ n ≤ X) (n := X) (k := m + 1)
      (by rw [← hmdef]; omega) (by omega)
    exact this hc
  refine ⟨fun i => pseq m i.val, fun i => (pseq_facts m hm0 i.val).1, ?_, ?_, ?_, ?_, ?_⟩
  · intro i j h
    exact Fin.ext ((pseq_mono m hm0).injective h)
  · intro i j
    rcases Nat.le_total i.val j.val with h | h
    · calc pseq m i.val ≤ pseq m j.val := (pseq_mono m hm0).monotone h
        _ = 1 * pseq m j.val := (one_mul _).symm
        _ ≤ 2 ^ (n + 1) * pseq m j.val := Nat.mul_le_mul_right _ Nat.one_le_two_pow
    · obtain ⟨e, he⟩ := Nat.exists_eq_add_of_le h
      have h1 := pseq_ratio m hm0 j.val e
      rw [← he] at h1
      have he' : e ≤ n + 1 := by have := i.isLt; omega
      calc pseq m i.val ≤ 2 ^ e * pseq m j.val := h1
        _ ≤ 2 ^ (n + 1) * pseq m j.val :=
            Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by norm_num) he')
  · intro i
    show Lb < pseq m i.val
    have := (pseq_facts m hm0 i.val).2.1
    omega
  · calc ∏ i : Fin n, pseq m i.val ≤ ∏ _i : Fin n, 2 ^ n * m := by
          refine Finset.prod_le_prod' fun i _ => ?_
          have h1 := (pseq_facts m hm0 i.val).2.2
          have h2 : 2 ^ (i.val + 1) ≤ 2 ^ n := Nat.pow_le_pow_right (by norm_num) (by have := i.isLt; omega)
          exact h1.trans (Nat.mul_le_mul_right m h2)
      _ = 2 ^ (n * n) * m ^ n := by
          rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, mul_pow, ← pow_mul]
      _ ≤ X := hPm
  · calc X < 2 ^ (n * n) * (m + 1) ^ n := hnP
      _ ≤ 2 ^ (n * n) * ∏ i : Fin n, pseq m i.val := by
          apply Nat.mul_le_mul_left
          calc (m + 1) ^ n = ∏ _i : Fin n, (m + 1) := by
                rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
            _ ≤ _ := Finset.prod_le_prod' fun i _ => by
                have := (pseq_facts m hm0 i.val).2.1
                omega

end OMA.L2

namespace OMA.L2
open Finset
open scoped BigOperators NNReal

theorem two_le_exp_one : (2 : ℝ) ≤ Real.exp 1 := by
  have := Real.add_one_le_exp (1 : ℝ)
  linarith

theorem two_pow_le_exp (m : ℕ) : (2 : ℝ) ^ m ≤ Real.exp m := by
  have h := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 2) two_le_exp_one m
  rw [← Real.exp_nat_mul, mul_one] at h
  exact h

/-- the numerical heart: everything that the construction multiplies fits under exp c -/
theorem nu1 (n : ℕ) (hn : 1 ≤ n) (p c : ℝ) (hp : 2 ≤ p) (hc : (30 * (n : ℝ) ^ 2 + 10) * (p + 2) ≤ c) :
    ((⌈8 * (n : ℝ) * Real.exp (2 * p)⌉₊ : ℕ) : ℝ) ^ n *
      (2 * ((⌈2 * Real.exp p⌉₊ + 1 : ℕ) : ℝ) * 2 ^ n * 2 ^ (n * n) * Real.exp p) ≤ Real.exp c := by
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hep : 1 ≤ Real.exp p := Real.one_le_exp (by linarith)
  have he2p : 1 ≤ Real.exp (2 * p) := Real.one_le_exp (by linarith)
  have b0 : ((⌈8 * (n : ℝ) * Real.exp (2 * p)⌉₊ : ℕ) : ℝ) ≤ Real.exp (9 * n + 2 * p) := by
    have h1 := Nat.ceil_lt_add_one (show (0 : ℝ) ≤ 8 * (n : ℝ) * Real.exp (2 * p) by positivity)
    have h2 : 8 * (n : ℝ) * Real.exp (2 * p) + 1 ≤ 9 * (n : ℝ) * Real.exp (2 * p) := by nlinarith
    have h3 : 9 * (n : ℝ) ≤ Real.exp (9 * n) := by
      have := Real.add_one_le_exp (9 * (n : ℝ))
      linarith
    rw [Real.exp_add]
    have h4 : 9 * (n : ℝ) * Real.exp (2 * p) ≤ Real.exp (9 * n) * Real.exp (2 * p) :=
      mul_le_mul_of_nonneg_right h3 (Real.exp_pos _).le
    linarith
  have b1 : ((⌈8 * (n : ℝ) * Real.exp (2 * p)⌉₊ : ℕ) : ℝ) ^ n ≤ Real.exp (n * (9 * n + 2 * p)) := by
    rw [Real.exp_nat_mul]
    exact pow_le_pow_left₀ (Nat.cast_nonneg _) b0 n
  have b3 : ((⌈2 * Real.exp p⌉₊ + 1 : ℕ) : ℝ) ≤ Real.exp (2 + p) := by
    have h1 := Nat.ceil_lt_add_one (show (0 : ℝ) ≤ 2 * Real.exp p by positivity)
    have h2 : (3 : ℝ) ≤ Real.exp 2 := by
      have := Real.add_one_le_exp (2 : ℝ)
      linarith
    rw [Real.exp_add]
    push_cast
    have h5 := Real.add_one_le_exp p
    have h6 := mul_le_mul_of_nonneg_right h2 (Real.exp_pos p).le
    linarith
  have b4 := two_pow_le_exp n
  have b5 := two_pow_le_exp (n * n)
  have hprod : ((⌈8 * (n : ℝ) * Real.exp (2 * p)⌉₊ : ℕ) : ℝ) ^ n *
      (2 * ((⌈2 * Real.exp p⌉₊ + 1 : ℕ) : ℝ) * 2 ^ n * 2 ^ (n * n) * Real.exp p) ≤
      Real.exp (n * (9 * n + 2 * p)) *
        (Real.exp 1 * Real.exp (2 + p) * Real.exp n * Real.exp ((n * n : ℕ) : ℝ) * Real.exp p) := by
    have := two_le_exp_one
    gcongr
  refine hprod.trans ?_
  rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
  apply Real.exp_le_exp.mpr
  push_cast
  nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ n - 1) (by linarith : (0 : ℝ) ≤ p),
    mul_nonneg (mul_nonneg (by linarith : (0 : ℝ) ≤ n) (by linarith : (0 : ℝ) ≤ n - 1)) (by linarith : (0 : ℝ) ≤ p),
    mul_nonneg (by linarith : (0 : ℝ) ≤ n) (by linarith : (0 : ℝ) ≤ n - 1)]

/-- cost of the output patch -/
theorem nu3 (n : ℕ) (hn : 1 ≤ n) (p c : ℝ) (hp : 2 ≤ p) (hc : (30 * (n : ℝ) ^ 2 + 10) * (p + 2) ≤ c) :
    2 * (n : ℝ) + p + Real.log (1 + n * (16 * n * Real.exp (2 * p) + 4)) ≤ c := by
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have he2p : 1 ≤ Real.exp (2 * p) := Real.one_le_exp (by linarith)
  have h1 : 1 + (n : ℝ) * (16 * n * Real.exp (2 * p) + 4) ≤ Real.exp (21 * n ^ 2 + 2 * p) := by
    rw [Real.exp_add]
    have h2 : 21 * (n : ℝ) ^ 2 ≤ Real.exp (21 * n ^ 2) := by
      have := Real.add_one_le_exp (21 * (n : ℝ) ^ 2)
      linarith
    have h3 : 21 * (n : ℝ) ^ 2 * Real.exp (2 * p) ≤ Real.exp (21 * n ^ 2) * Real.exp (2 * p) :=
      mul_le_mul_of_nonneg_right h2 (Real.exp_pos _).le
    have h4 : (n : ℝ) ≤ n ^ 2 := by nlinarith
    nlinarith [mul_nonneg (sq_nonneg (n : ℝ)) (by linarith : (0 : ℝ) ≤ Real.exp (2 * p) - 1)]
  have h5 : Real.log (1 + n * (16 * n * Real.exp (2 * p) + 4)) ≤ 21 * (n : ℝ) ^ 2 + 2 * p := by
    rw [← Real.log_exp (21 * (n : ℝ) ^ 2 + 2 * p)]
    exact Real.log_le_log (by positivity) h1
  nlinarith [mul_nonneg (sq_nonneg (n : ℝ)) (by linarith : (0 : ℝ) ≤ p)]

/-- score of the output patch -/
theorem nu2 (n : ℕ) (hn : 1 ≤ n) (p c : ℝ) (hp : 2 ≤ p) (hc : (30 * (n : ℝ) ^ 2 + 10) * (p + 2) ≤ c) :
    Real.exp (-c) ≤ Real.exp (-p) / 2 * (Real.exp (-p) ^ n / 2 ^ n) := by
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have h1 : Real.exp (-1) ≤ 1 / 2 := by
    rw [Real.exp_neg, inv_eq_one_div]
    exact one_div_le_one_div_of_le (by norm_num) two_le_exp_one
  have h2 : Real.exp (-(n : ℝ)) ≤ 1 / 2 ^ n := by
    rw [Real.exp_neg, inv_eq_one_div]
    exact one_div_le_one_div_of_le (by positivity) (two_pow_le_exp n)
  have h3 : Real.exp (-p) ^ n = Real.exp (-(n * p)) := by
    rw [← Real.exp_nat_mul]
    congr 1
    ring
  have h4 : Real.exp (-c) ≤ Real.exp (-p) * Real.exp (-1) * (Real.exp (-(n * p)) * Real.exp (-(n : ℝ))) := by
    rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
    apply Real.exp_le_exp.mpr
    nlinarith [mul_nonneg (sq_nonneg (n : ℝ)) (by linarith : (0 : ℝ) ≤ p),
      mul_nonneg (by linarith : (0 : ℝ) ≤ n) (by linarith : (0 : ℝ) ≤ n - 1),
      mul_nonneg (mul_nonneg (by linarith : (0 : ℝ) ≤ n) (by linarith : (0 : ℝ) ≤ n - 1))
        (by linarith : (0 : ℝ) ≤ p)]
  refine h4.trans ?_
  rw [h3]
  have e : Real.exp (-p) / 2 * (Real.exp (-(n * p)) / 2 ^ n) =
      Real.exp (-p) * (1 / 2) * (Real.exp (-(n * p)) * (1 / 2 ^ n)) := by ring
  rw [e]
  gcongr

end OMA.L2

namespace OMA.L2
open Finset
open scoped BigOperators NNReal

/-- choice of the prime box for the interval base -/
theorem setup (n : ℕ) (hn : 1 ≤ n) (p c : ℝ) (hp : 2 ≤ p) (hc : (30 * (n:ℝ)^2 + 10) * (p + 2) ≤ c) (N0 : ℕ)
    (hN0 : Real.exp c ≤ N0) :
    ∃ Np : Fin n → ℕ, (∀ i, (Np i).Prime) ∧ Function.Injective Np ∧ (∀ i j, Np i ≤ 2^(n+1) * Np j) ∧
      (∀ i, 8 * (n:ℝ) * Real.exp (2*p) ≤ Np i) ∧
      ((⌈2 * Real.exp p⌉₊ + 1 : ℕ) : ℝ) * ((∏ i, (2 * Np i) : ℕ) : ℝ) ≤ Real.exp (-p) * N0 ∧
      Real.exp (-c) * N0 ≤ ((∏ i, (2 * Np i) : ℕ) : ℝ) := by
  have hnu := nu1 n hn p c hp hc
  obtain ⟨K, hK⟩ : ∃ K : ℕ, K = ⌈2 * Real.exp p⌉₊ + 1 := ⟨_, rfl⟩
  obtain ⟨Lb, hLb⟩ : ∃ Lb : ℕ, Lb = ⌈8 * (n : ℝ) * Real.exp (2 * p)⌉₊ := ⟨_, rfl⟩
  rw [← hK, ← hLb] at hnu
  rw [← hK]
  obtain ⟨ep, hep⟩ : ∃ ep : ℝ, ep = Real.exp p := ⟨_, rfl⟩
  obtain ⟨ec, hec⟩ : ∃ ec : ℝ, ec = Real.exp c := ⟨_, rfl⟩
  have hem : Real.exp (-p) = ep⁻¹ := by rw [hep, Real.exp_neg]
  have hecm : Real.exp (-c) = ec⁻¹ := by rw [hec, Real.exp_neg]
  have hep0 : 0 < ep := by rw [hep]; exact Real.exp_pos _
  have hec0 : 0 < ec := by rw [hec]; exact Real.exp_pos _
  rw [← hep, ← hec] at hnu
  rw [← hec] at hN0
  rw [hem, hecm]
  have hKr : (1:ℝ) ≤ K := by rw [hK]; push_cast; linarith [Nat.cast_nonneg (α := ℝ) ⌈2 * Real.exp p⌉₊]
  have hLbge : 8 * (n:ℝ) * Real.exp (2*p) ≤ Lb := by rw [hLb]; exact Nat.le_ceil _
  have hn1 : (1:ℝ) ≤ n := by exact_mod_cast hn
  have hLb1 : (1:ℝ) ≤ Lb := by
    have : (1:ℝ) ≤ Real.exp (2*p) := Real.one_le_exp (by linarith)
    nlinarith
  have hLbpos : 0 < Lb := by exact_mod_cast (lt_of_lt_of_le one_pos hLb1)
  -- names for the big constants
  obtain ⟨T, hT⟩ : ∃ T : ℝ, T = (2:ℝ) ^ n := ⟨_, rfl⟩
  obtain ⟨S, hS⟩ : ∃ S : ℝ, S = (2:ℝ) ^ (n * n) := ⟨_, rfl⟩
  obtain ⟨B, hB⟩ : ∃ B : ℝ, B = (Lb : ℝ) ^ n := ⟨_, rfl⟩
  have hT1 : 1 ≤ T := by rw [hT]; exact one_le_pow₀ (by norm_num)
  have hS1 : 1 ≤ S := by rw [hS]; exact one_le_pow₀ (by norm_num)
  have hB1 : 1 ≤ B := by rw [hB]; exact one_le_pow₀ hLb1
  rw [← hT, ← hS, ← hB] at hnu
  have hKT : 0 < (K:ℝ) * T := by positivity
  -- main inequality: B * (2 K T S ep) ≤ N0
  have hmain : B * (2 * K * T * S * ep) ≤ N0 := hnu.trans hN0
  set X : ℕ := ⌊ep⁻¹ * N0 / (K * T)⌋₊ with hX
  have hXnn : 0 ≤ ep⁻¹ * (N0:ℝ) / (K * T) := by positivity
  have hXle : (X : ℝ) ≤ ep⁻¹ * N0 / (K * T) := Nat.floor_le hXnn
  have hXlt : ep⁻¹ * N0 / (K * T) < X + 1 := Nat.lt_floor_add_one _
  have hXcond : 2 ^ (n * n) * Lb ^ n ≤ X := by
    apply Nat.le_floor
    push_cast
    rw [← hS, ← hB, le_div_iff₀ hKT, ← div_eq_inv_mul, le_div_iff₀ hep0]
    have h0 : 0 ≤ B * (K * T * S * ep) := by positivity
    nlinarith
  obtain ⟨N, hprime, hinj, hcomp, hbig, hQX, hXQ⟩ := primes_box n (by omega) X Lb hLbpos hXcond
  obtain ⟨Q, hQ⟩ : ∃ Q : ℕ, Q = ∏ i, N i := ⟨_, rfl⟩
  rw [← hQ] at hQX hXQ
  have hW : ((∏ i, (2 * N i) : ℕ) : ℝ) = T * Q := by
    rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← hQ, hT]
    push_cast; ring
  refine ⟨N, hprime, hinj, hcomp, ?_, ?_, ?_⟩
  · intro i
    have : (Lb : ℝ) ≤ N i := by exact_mod_cast (hbig i).le
    linarith
  · rw [hW]
    have h1 : (Q : ℝ) ≤ X := by exact_mod_cast hQX
    have h2 : (Q : ℝ) * (K * T) ≤ ep⁻¹ * N0 := by
      have := h1.trans hXle
      rwa [le_div_iff₀ hKT] at this
    linarith
  · rw [hW]
    have h1 : (X : ℝ) + 1 ≤ S * Q := by
      have : X + 1 ≤ 2 ^ (n * n) * Q := hXQ
      have h := (Nat.cast_le (α := ℝ)).mpr this
      push_cast at h
      rw [hS]; exact h
    have h2 : ep⁻¹ * N0 / (K * T) < S * Q := lt_of_lt_of_le hXlt h1
    rw [div_lt_iff₀ hKT, ← div_eq_inv_mul, div_lt_iff₀ hep0] at h2
    -- N0 < S Q K T ep, and K S ep ≤ ec
    have h3 : (K:ℝ) * S * ep ≤ ec := by
      have h0 : 0 ≤ (K:ℝ) * S * ep := by positivity
      have : (K:ℝ) * S * ep ≤ B * (2 * K * T * S * ep) := by
        have h5 : (K:ℝ) * S * ep * 1 ≤ (K * S * ep) * (2 * B * T) :=
          mul_le_mul_of_nonneg_left (by nlinarith) h0
        nlinarith
      exact this.trans hnu
    rw [← div_eq_inv_mul, div_le_iff₀ hec0]
    have hQ0 : (0:ℝ) ≤ T * Q := by positivity
    have h4 : T * Q * (K * S * ep) ≤ T * Q * ec := mul_le_mul_of_nonneg_left h3 hQ0
    nlinarith

end OMA.L2

namespace OMA.L2
open Finset
open scoped BigOperators NNReal

theorem lx_le {n : ℕ} (lam : Fin n → ℝ) (h : ∀ j, lam j ≤ 1 / 2) (j : ℕ) : lx lam j ≤ 1 / 2 := by
  unfold lx
  split_ifs
  · exact h _
  · norm_num

theorem sum_box1 (N : Fin 1 → ℕ) (h : (Fin 1 → ℤ) → ℝ) :
    ∑ x ∈ Fintype.piFinset (fun i => Ico (0 : ℤ) (N i)), h x =
      ∑ t ∈ Finset.range (N 0), h (fun _ => (t : ℤ)) := by
  have key := sum_box N (fun s => h (fun _ => s))
  rw [Fin.prod_univ_one] at key
  rw [← key]
  apply Finset.sum_congr rfl
  intro z _
  congr 1
  funext i
  rw [Fin.fin_one_eq_zero i]
  unfold mr
  simp

theorem Vp_zero_const (P0 : (i : Fin 0) → MvPolynomial (Fin 1 ⊕ Fin i) ℝ) (φ0 : (Fin 0 → ℝ) → ℝ)
    (t t' : Fin 1 → ℝ) : Vp 1 0 P0 φ0 t = Vp 1 0 P0 φ0 t' := by
  unfold Vp
  congr 1
  funext b
  congr 1
  funext i
  exact i.elim0

theorem pow_E (n : ℕ) (p : ℝ) (hp : 2 ≤ p) :
    (30 * (n : ℝ) ^ 2 + 10) * (p + 2) ≤ (p + 2) ^ (30 * n ^ 2 + 12) := by
  have h1 : (1 : ℝ) + ((30 * n ^ 2 + 11 : ℕ) : ℝ) * 3 ≤ (1 + 3) ^ (30 * n ^ 2 + 11) :=
    one_add_mul_le_pow (by norm_num) _
  have h2 : ((1 : ℝ) + 3) ^ (30 * n ^ 2 + 11) ≤ (p + 2) ^ (30 * n ^ 2 + 11) :=
    pow_le_pow_left₀ (by norm_num) (by linarith) _
  have e : 30 * n ^ 2 + 12 = (30 * n ^ 2 + 11) + 1 := by ring
  rw [e, pow_succ]
  push_cast at h1
  have h3 : 30 * (n : ℝ) ^ 2 + 10 ≤ (p + 2) ^ (30 * n ^ 2 + 11) := by
    have : (0 : ℝ) ≤ (n : ℝ) ^ 2 := sq_nonneg _
    linarith
  exact mul_le_mul_of_nonneg_right h3 (by linarith)

/-- mean of f from the score against the constant patch -/
theorem mean_of_const_score (N0 : ℕ) (f : (Fin 1 → ℤ) → ℝ) (a ep v0 : ℝ) (hep : 0 < ep) (hv : 0 ≤ v0 ∧ v0 ≤ 1)
    (h : ep ≤ 𝔼 x ∈ Fintype.piFinset (fun _ : Fin 1 => Ico (0 : ℤ) N0), (f x - a) * v0) :
    (a + ep) * N0 ≤ ∑ t ∈ Finset.range N0, f (fun _ => (t : ℤ)) := by
  rw [Finset.expect_eq_sum_div_card, ← Finset.sum_mul, Finset.sum_sub_distrib,
    sum_box1 (fun _ => N0) f, Finset.sum_const, card_box, Fin.prod_univ_one, nsmul_eq_mul] at h
  by_cases hN : N0 = 0
  · subst hN
    simp at h
    linarith
  have hNp : (0 : ℝ) < N0 := by exact_mod_cast Nat.pos_of_ne_zero hN
  rw [le_div_iff₀ hNp] at h
  obtain ⟨S, hS⟩ : ∃ S : ℝ, S = ∑ t ∈ Finset.range N0, f (fun _ => (t : ℤ)) := ⟨_, rfl⟩
  rw [← hS] at h ⊢
  have h1 : 0 < ep * N0 := mul_pos hep hNp
  have h2 : 0 < S - N0 * a := by
    by_contra hc
    push Not at hc
    have := mul_nonpos_of_nonpos_of_nonneg hc hv.1
    linarith
  have h3 : (S - N0 * a) * v0 ≤ S - N0 * a := mul_le_of_le_one_right h2.le hv.2
  linarith

end OMA.L2

namespace OMA.L2
open Finset
open scoped BigOperators NNReal

theorem box_dbl {n : ℕ} (Np : Fin n → ℕ) (z : Fin n → ℤ)
    (hz : z ∈ Fintype.piFinset (fun i => Ico (0 : ℤ) (Np i))) :
    z ∈ Fintype.piFinset (fun i => Ico (0 : ℤ) ((fun i => 2 * Np i) i)) := by
  rw [Fintype.mem_piFinset] at hz ⊢
  intro i
  have := Finset.mem_Ico.mp (hz i)
  refine Finset.mem_Ico.mpr ⟨this.1, lt_of_lt_of_le this.2 ?_⟩
  exact_mod_cast Nat.le_mul_of_pos_left (Np i) two_pos

/-- a translate of the doubled-radix image of the prime box with mean at least a, with room K W on its right -/
theorem pick_translate (n : ℕ) (Np : Fin n → ℕ) (hNp : ∀ i, 0 < Np i) (N0 K : ℕ) (hK : 1 ≤ K)
    (f : (Fin 1 → ℤ) → ℝ)
    (hval : ∀ x ∈ Fintype.piFinset (fun _ : Fin 1 => Ico (0 : ℤ) N0), f x ∈ Set.Icc (0 : ℝ) 1)
    (a ep : ℝ) (ha : 0 ≤ a) (hep0 : 0 < ep) (hep1 : ep < 1)
    (hR : ((K * ∏ i, (2 * Np i) : ℕ) : ℝ) ≤ ep * N0)
    (hmean : (a + ep) * N0 ≤ ∑ t ∈ Finset.range N0, f (fun _ => (t : ℤ))) :
    ∃ t0 : ℕ, t0 + K * ∏ i, (2 * Np i) < N0 ∧
      a ≤ 𝔼 x ∈ Fintype.piFinset (fun i => Ico (0 : ℤ) (Np i)), f (fun _ => (t0 : ℤ) + mr (fun i => 2 * Np i) x) := by
  obtain ⟨W, hW⟩ : ∃ W : ℕ, W = ∏ i, (2 * Np i) := ⟨_, rfl⟩
  have hWpos : 0 < W := by
    rw [hW]
    exact Finset.prod_pos fun i _ => Nat.mul_pos two_pos (hNp i)
  rw [← hW] at hR ⊢
  obtain ⟨R, hRdef⟩ : ∃ R : ℕ, R = K * W := ⟨_, rfl⟩
  have hWR : W ≤ R := by rw [hRdef]; exact Nat.le_mul_of_pos_left W hK
  rw [← hRdef] at hR ⊢
  have hRpos : (1 : ℝ) ≤ R := by exact_mod_cast (lt_of_lt_of_le hWpos hWR)
  have hN0pos : (0 : ℝ) < N0 := by
    by_contra hc
    push Not at hc
    have : ep * N0 ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hep0.le hc
    linarith
  have hRlt : R < N0 := by
    have : (R : ℝ) < N0 := by nlinarith
    exact_mod_cast this
  obtain ⟨T, hT⟩ : ∃ T : ℕ, T = N0 - R := ⟨_, rfl⟩
  have hTR : T + R = N0 := by omega
  have hTpos : 0 < T := by omega
  obtain ⟨gc, hgc⟩ : ∃ gc : ℕ → ℝ, gc = fun t => if t < N0 then f (fun _ => (t : ℤ)) else 0 := ⟨_, rfl⟩
  have hgc01 : ∀ t, 0 ≤ gc t ∧ gc t ≤ 1 := by
    intro t
    rw [hgc]
    simp only
    split_ifs with h
    · apply hval
      rw [Fintype.mem_piFinset]
      intro _
      exact Finset.mem_Ico.mpr ⟨by positivity, by exact_mod_cast h⟩
    · exact ⟨le_rfl, zero_le_one⟩
  have hs : ∀ z ∈ Fintype.piFinset (fun i => Ico (0 : ℤ) (Np i)),
      (mr (fun i => 2 * Np i) z).toNat ≤ R := by
    intro z hz
    have := mr_mem (fun i => 2 * Np i) z (box_dbl Np z hz)
    rw [← hW] at this
    omega
  have hsum : a * ((T + R : ℕ) : ℝ) + R ≤ ∑ t ∈ Finset.range (T + R), gc t := by
    rw [hTR]
    have e : ∑ t ∈ Finset.range N0, gc t = ∑ t ∈ Finset.range N0, f (fun _ => (t : ℤ)) := by
      apply Finset.sum_congr rfl
      intro t ht
      rw [hgc]
      simp only
      rw [if_pos (Finset.mem_range.mp ht)]
    rw [e]
    linarith
  obtain ⟨t0, ht0, hle⟩ := translate_pigeon (Fintype.piFinset (fun i => Ico (0 : ℤ) (Np i)))
    (fun z => (mr (fun i => 2 * Np i) z).toNat) gc hgc01 T R hTpos hs a ha hsum
  refine ⟨t0, by omega, ?_⟩
  have hcard : (0 : ℝ) < ((Fintype.piFinset (fun i => Ico (0 : ℤ) (Np i))).card : ℝ) := by
    rw [card_box]
    exact_mod_cast Finset.prod_pos fun i _ => hNp i
  rw [Finset.expect_eq_sum_div_card, le_div_iff₀ hcard]
  refine hle.trans (le_of_eq ?_)
  apply Finset.sum_congr rfl
  intro z hz
  have h1 := hs z hz
  have h2 := (mr_mem (fun i => 2 * Np i) z (box_dbl Np z hz)).1
  rw [hgc]
  simp only
  rw [if_pos (by omega)]
  congr 1
  funext _
  push_cast
  rw [Int.toNat_of_nonneg h2]

/-- what one coordinate of the sub-box of the absolute rule gives -/
theorem sub_facts (p : ℝ) (hp : 2 ≤ p) (n : ℕ) (hn : 1 ≤ n) (Npj q' u' l' : ℕ) (hq : 0 < q')
    (hbig : 8 * (n : ℝ) * Real.exp (2 * p) ≤ Npj) (hu : ∀ j, j < l' → u' + q' * j < Npj)
    (hlow : Real.exp (-p) * Npj ≤ l') :
    2 ≤ l' ∧ u' < 2 * Npj ∧ 2 * l' ≤ 2 * Npj ∧ q' + 1 ≤ ⌈2 * Real.exp p⌉₊ + 1 ∧
      2 * (1 / (16 * (n : ℝ) * Real.exp (2 * p)) * ((2 * Npj : ℕ) : ℝ) + 1) ≤
        Real.exp (-p) / (2 * n) * l' := by
  obtain ⟨Ep, hEp⟩ : ∃ Ep : ℝ, Ep = Real.exp p := ⟨_, rfl⟩
  have h2p : Real.exp (2 * p) = Ep * Ep := by rw [hEp, two_mul, Real.exp_add]
  have hmp : Real.exp (-p) = Ep⁻¹ := by rw [hEp, Real.exp_neg]
  rw [h2p] at hbig ⊢
  rw [hmp] at hlow ⊢
  rw [← hEp]
  have hEp3 : 3 ≤ Ep := by
    rw [hEp]
    have := Real.add_one_le_exp p
    linarith
  have hEpos : 0 < Ep := by linarith
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hNpos : (0 : ℝ) < Npj := by
    have : 0 < 8 * (n : ℝ) * (Ep * Ep) := by positivity
    linarith
  have hl8 : 8 * (n : ℝ) * Ep ≤ l' := by
    have h1 : Ep⁻¹ * (8 * (n : ℝ) * (Ep * Ep)) ≤ Ep⁻¹ * Npj :=
      mul_le_mul_of_nonneg_left hbig (inv_nonneg.mpr hEpos.le)
    have e : Ep⁻¹ * (8 * (n : ℝ) * (Ep * Ep)) = 8 * n * Ep := by
      field_simp
    rw [e] at h1
    linarith
  have hl2r : (2 : ℝ) ≤ l' := by nlinarith
  have hl2 : 2 ≤ l' := by exact_mod_cast hl2r
  have hu0 := hu 0 (by omega)
  have hul := hu (l' - 1) (by omega)
  have hmul : l' - 1 ≤ q' * (l' - 1) := Nat.le_mul_of_pos_left _ hq
  obtain ⟨m, hm⟩ : ∃ m : ℕ, m = q' * (l' - 1) := ⟨_, rfl⟩
  rw [← hm] at hul hmul
  refine ⟨hl2, by omega, by omega, ?_, ?_⟩
  · have hq2 : (q' : ℝ) < 2 * Ep := by
      by_contra hc
      push Not at hc
      have hmr : (m : ℝ) = q' * ((l' : ℝ) - 1) := by
        rw [hm]
        push_cast [Nat.cast_sub (by omega : 1 ≤ l')]
        ring
      have hmlt : (m : ℝ) < Npj := by
        have : m < Npj := by omega
        exact_mod_cast this
      have h3 : (Npj : ℝ) / (2 * Ep) ≤ (l' : ℝ) - 1 := by
        rw [div_le_iff₀ (by positivity)]
        have h4 : (Npj : ℝ) ≤ Ep * l' := by
          have := mul_le_mul_of_nonneg_left hlow hEpos.le
          rw [← mul_assoc, mul_inv_cancel₀ hEpos.ne', one_mul] at this
          exact this
        nlinarith
      have h5 : 2 * Ep * ((Npj : ℝ) / (2 * Ep)) ≤ q' * ((l' : ℝ) - 1) :=
        mul_le_mul hc h3 (by positivity) (by positivity)
      have e : 2 * Ep * ((Npj : ℝ) / (2 * Ep)) = Npj := by field_simp
      rw [e] at h5
      linarith
    have := Nat.lt_ceil.mpr hq2
    omega
  · obtain ⟨Yv, hYv⟩ : ∃ Yv : ℝ, Yv = (Npj : ℝ) / (n * (Ep * Ep)) := ⟨_, rfl⟩
    have hY8 : 8 ≤ Yv := by
      rw [hYv, le_div_iff₀ (by positivity)]
      linarith
    have e1 : 2 * (1 / (16 * (n : ℝ) * (Ep * Ep)) * ((2 * Npj : ℕ) : ℝ) + 1) = Yv / 4 + 2 := by
      rw [hYv]
      push_cast
      field_simp
      ring
    have e2 : Ep⁻¹ / (2 * (n : ℝ)) * (Ep⁻¹ * Npj) = Yv / 2 := by
      rw [hYv]
      field_simp
    have h6 : Ep⁻¹ / (2 * (n : ℝ)) * (Ep⁻¹ * Npj) ≤ Ep⁻¹ / (2 * (n : ℝ)) * l' :=
      mul_le_mul_of_nonneg_left hlow (by positivity)
    rw [e1]
    rw [e2] at h6
    linarith

end OMA.L2

namespace OMA.L2
open Finset
open scoped BigOperators NNReal

/-- THE INTERVAL BASE (R5.H2 with n free and the patch sums written with Vp). -/
theorem base (k n : ℕ) (hk : 4 ≤ k) (hn : 1 ≤ n) (τ : ℝ) (hτ : 0 < τ) (hτ2 : τ ≤ 1 / 2) :
    ∃ E : ℕ, 2 ≤ E ∧ ∀ (p a Λ : ℝ) (D : ℕ), 2 ≤ p → Real.exp (-p) ≤ a → a ≤ Λ → Λ ≤ 1 →
    (∀ N : Fin n → ℕ, (∀ i, (N i).Prime) → N.Injective → (∀ i j, N i ≤ 2 ^ (n + 1) * N j) →
      (∀ i, Real.exp p ≤ N i) → ∀ f : (Fin n → ℤ) → ℝ,
      ((∀ x ∈ Fintype.piFinset (fun i => Ico (0 : ℤ) (N i)), f x ∈ Set.Icc (0 : ℝ) 1) ∧
        ∀ u v : Fin n → ℤ, v ≠ 0 → ∃ j < k, (∃ i, ¬ (0 ≤ u i + j * v i ∧ u i + j * v i < N i)) ∨
          f (u + (j : ℤ) • v) = 0) →
      a ≤ 𝔼 x ∈ Fintype.piFinset (fun i => Ico (0 : ℤ) (N i)), f x →
      ∃ q > 0, ∃ (u l : Fin n → ℕ) (d : ℕ) (w : Fin d → ℕ) (P : (i : Fin d) → MvPolynomial (Fin n ⊕ Fin i) ℝ)
        (φ : (Fin d → ℝ) → ℝ) (L : ℝ≥0),
        (∀ i j, j < l i → u i + q * j < N i) ∧ (∀ i, Real.exp (-p) * N i ≤ l i) ∧
        ((∀ i, 1 ≤ w i ∧ w i ≤ k - 2) ∧ Monotone w ∧
          (∀ i : Fin d, P i ∈ MvPolynomial.restrictSupport ℝ
            {m | Finsupp.weight (Sum.elim 1 fun j : Fin i => w (j.castLE i.2.le) : Fin n ⊕ Fin i → ℕ) m ≤ w i}) ∧
          (∀ x, 0 ≤ φ x ∧ φ x ≤ 1) ∧ (∀ x, φ x ≠ 0 → ∀ i, |x i| ≤ 1 / 4) ∧ LipschitzWith L φ) ∧
        d ≤ D ∧ d + Real.log (1 + L) ≤ p ∧
        Real.exp (-p) ≤ 𝔼 x : (i : Fin n) → Fin (l i),
          (f (fun i => ((u i + q * (x i : ℕ) : ℕ) : ℤ)) - Λ) * Vp n d P φ (fun i => ((x i : ℕ) : ℝ))) →
    ∀ N : Fin 1 → ℕ, (∀ i, Real.exp ((p + 2) ^ E) ≤ N i) → ∀ f : (Fin 1 → ℤ) → ℝ,
      ((∀ x ∈ Fintype.piFinset (fun i => Ico (0 : ℤ) (N i)), f x ∈ Set.Icc (0 : ℝ) 1) ∧
        ∀ u v : Fin 1 → ℤ, v ≠ 0 → ∃ j < k, (∃ i, ¬ (0 ≤ u i + j * v i ∧ u i + j * v i < N i)) ∨
          f (u + (j : ℤ) • v) = 0) →
    ∀ (P0 : (i : Fin 0) → MvPolynomial (Fin 1 ⊕ Fin i) ℝ) (φ0 : (Fin 0 → ℝ) → ℝ), (∀ x, 0 ≤ φ0 x ∧ φ0 x ≤ 1) →
      Real.exp (-p) ≤ 𝔼 x ∈ Fintype.piFinset (fun i => Ico (0 : ℤ) (N i)),
        (f x - a) * Vp 1 0 P0 φ0 (fun i => (x i : ℝ)) →
    ∃ q > 0, ∃ (u l : Fin 1 → ℕ) (d : ℕ) (w : Fin d → ℕ) (P : (i : Fin d) → MvPolynomial (Fin 1 ⊕ Fin i) ℝ)
        (φ : (Fin d → ℝ) → ℝ) (L : ℝ≥0),
        (∀ i j, j < l i → u i + q * j < N i) ∧ (∀ i, Real.exp (-((p + 2) ^ E)) * N i ≤ l i) ∧
        ((∀ i, 1 ≤ w i ∧ w i ≤ k - 2) ∧ Monotone w ∧
          (∀ i : Fin d, P i ∈ MvPolynomial.restrictSupport ℝ
            {m | Finsupp.weight (Sum.elim 1 fun j : Fin i => w (j.castLE i.2.le) : Fin 1 ⊕ Fin i → ℕ) m ≤ w i}) ∧
          (∀ x, 0 ≤ φ x ∧ φ x ≤ 1) ∧ (∀ x, φ x ≠ 0 → ∀ i, |x i| ≤ 1 / 4) ∧ LipschitzWith L φ) ∧
        d ≤ D + 2 * n ∧ d + Real.log (1 + L) ≤ (p + 2) ^ E ∧
        Real.exp (-((p + 2) ^ E)) ≤ 𝔼 x : (i : Fin 1) → Fin (l i),
          (f (fun i => ((u i + q * (x i : ℕ) : ℕ) : ℤ)) - (1 - τ) ^ (k - 1) * Λ) *
            Vp 1 d P φ (fun i => ((x i : ℕ) : ℝ)) := by
  refine ⟨30 * n ^ 2 + 12, by omega, ?_⟩
  intro p a Λ D hp ha haΛ hΛ1 hABS N hN f hF P0 φ0 hφ0 hscore
  have hcc := pow_E n p hp
  obtain ⟨c, hc⟩ : ∃ c : ℝ, c = (p + 2) ^ (30 * n ^ 2 + 12) := ⟨_, rfl⟩
  rw [← hc] at hN hcc ⊢
  obtain ⟨N0, hN0⟩ : ∃ N0 : ℕ, N0 = N 0 := ⟨_, rfl⟩
  have hNf : N = fun _ => N0 := by
    funext i
    rw [hN0, Fin.fin_one_eq_zero i]
  subst hNf
  have hN' : Real.exp c ≤ N0 := hN 0
  obtain ⟨Np, hpr, hinj, hrat, hbig, hroomR, hWlow⟩ := setup n hn p c hp hcc N0 hN'
  obtain ⟨ep, hep⟩ : ∃ ep : ℝ, ep = Real.exp (-p) := ⟨_, rfl⟩
  have hep0 : 0 < ep := by rw [hep]; exact Real.exp_pos _
  have hep1 : ep < 1 := by
    rw [hep, ← Real.exp_zero]
    exact Real.exp_lt_exp.mpr (by linarith)
  have ha0 : 0 ≤ a := by rw [hep] at hep0; linarith
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hNppos : ∀ i, 0 < Np i := fun i => (hpr i).pos
  have hv := Vp_mem 1 0 P0 φ0 hφ0 (fun x _ i => i.elim0) (fun _ => 0)
  have hmean : (a + ep) * N0 ≤ ∑ t ∈ Finset.range N0, f (fun _ => (t : ℤ)) := by
    apply mean_of_const_score N0 f a ep (Vp 1 0 P0 φ0 (fun _ => 0)) hep0 hv
    rw [hep]
    refine hscore.trans (le_of_eq ?_)
    apply Finset.expect_congr rfl
    intro x _
    rw [Vp_zero_const P0 φ0 _ (fun _ => 0)]
  obtain ⟨K, hK⟩ : ∃ K : ℕ, K = ⌈2 * Real.exp p⌉₊ + 1 := ⟨_, rfl⟩
  rw [← hK] at hroomR
  obtain ⟨t0, ht0, hmean'⟩ := pick_translate n Np hNppos N0 K (by omega) f hF.1 a ep ha0 hep0 hep1
    (by rw [Nat.cast_mul, hep]; exact hroomR) hmean
  have hNpe : ∀ i, Real.exp p ≤ Np i := by
    intro i
    have h2p : Real.exp (2 * p) = Real.exp p * Real.exp p := by rw [two_mul, Real.exp_add]
    have h1 : 1 ≤ Real.exp p := Real.one_le_exp (by linarith)
    have h2 := hbig i
    rw [h2p] at h2
    have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
    nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ n - 1)
        (mul_nonneg (by linarith : (0 : ℝ) ≤ Real.exp p) (by linarith : (0 : ℝ) ≤ Real.exp p)),
      mul_nonneg (by linarith : (0 : ℝ) ≤ Real.exp p - 1) (by linarith : (0 : ℝ) ≤ Real.exp p)]
  have htile : t0 + ∏ i, (2 * Np i) ≤ N0 := by
    have : ∏ i, (2 * Np i) ≤ K * ∏ i, (2 * Np i) := Nat.le_mul_of_pos_left _ (by omega)
    omega
  have hF' := admissible_dbl k n (by omega) Np N0 t0 htile f hF
  obtain ⟨q', hq', u', l', d', w', P', φ', L', hu, hlow, ⟨hw', hmono', hP', hφ', hφs', hLip'⟩, hd', hcost', hsc⟩ :=
    hABS Np hpr hinj hrat hNpe (fun z => f (fun _ => (t0 : ℤ) + mr (fun i => 2 * Np i) z)) hF' hmean'
  have hfacts := fun i => sub_facts p hp n hn (Np i) q' (u' i) (l' i) hq' (hbig i) (hu i) (hlow i)
  obtain ⟨w, hw⟩ : ∃ w : ℝ, w = 1 / (16 * (n : ℝ) * Real.exp (2 * p)) := ⟨_, rfl⟩
  have hwpos : 0 < w := by
    rw [hw]
    exact one_div_pos.mpr (mul_pos (mul_pos (by norm_num) hn0) (Real.exp_pos _))
  have hw1 : 1 / w = 16 * (n : ℝ) * Real.exp (2 * p) := by rw [hw, one_div_one_div]
  have hΛ0 : 0 ≤ Λ := le_trans ha0 haΛ
  have hΛ2 : (1 - τ) ^ (k - 1) * Λ ≤ Λ :=
    mul_le_of_le_one_left hΛ0 (pow_le_one₀ (by linarith) (by linarith))
  have hcardpos : (0 : ℝ) < Fintype.card ((i : Fin n) → Fin (l' i)) := by
    have : Nonempty ((i : Fin n) → Fin (l' i)) := ⟨fun i => ⟨0, by have := (hfacts i).1; omega⟩⟩
    exact_mod_cast Fintype.card_pos
  have hsc' : ep * Fintype.card ((i : Fin n) → Fin (l' i)) ≤ ∑ y : (i : Fin n) → Fin (l' i),
      (f (fun _ => (t0 : ℤ) + mr (fun i => 2 * Np i) (fun i => ((u' i + q' * (y i : ℕ) : ℕ) : ℤ))) - Λ) *
        Vp n d' P' φ' (fun i => ((y i : ℕ) : ℝ)) := by
    rw [Fintype.expect_eq_sum_div_card, le_div_iff₀ hcardpos] at hsc
    rw [hep]
    exact hsc
  have hroom : t0 + ∏ i, (fun i => 2 * Np i) i + q' * ∏ i, (fun i => 2 * Np i) i ≤ N0 := by
    have hqK : q' + 1 ≤ K := by rw [hK]; exact (hfacts ⟨0, hn⟩).2.2.2.1
    have h1 := Nat.mul_le_mul_right (∏ i, (2 * Np i)) hqK
    show t0 + ∏ i, (2 * Np i) + q' * ∏ i, (2 * Np i) ≤ N0
    obtain ⟨W, hW⟩ : ∃ W : ℕ, W = ∏ i, (2 * Np i) := ⟨_, rfl⟩
    rw [← hW] at h1 ht0 ⊢
    rw [add_mul, one_mul] at h1
    obtain ⟨A1, hA1⟩ : ∃ A1, A1 = q' * W := ⟨_, rfl⟩
    obtain ⟨A2, hA2⟩ : ∃ A2, A2 = K * W := ⟨_, rfl⟩
    rw [← hA1, ← hA2] at h1
    rw [← hA2] at ht0
    rw [← hA1]
    omega
  obtain ⟨hrange, hsum⟩ := core_transfer n d' (fun i => 2 * Np i) (fun i => Nat.mul_pos two_pos (hNppos i))
    N0 t0 q' u' l' (fun i j hj => lt_of_lt_of_le (hu i j hj) (Nat.le_mul_of_pos_left _ two_pos))
    (fun i => (hfacts i).2.1) (fun i => (hfacts i).2.2.1) hroom f hF.1 P' φ' hφ' hφs' Λ
    ((1 - τ) ^ (k - 1) * Λ) ep (ep / (2 * n)) w hwpos hΛ2 hΛ0 hΛ1
    (fun j => by rw [hw, hep]; exact (hfacts j).2.2.2.2) hsc'
  have hlam : ∀ j : Fin n, (l' j : ℝ) / (((fun i => 2 * Np i) j : ℕ) : ℝ) ≤ 1 / 2 := by
    intro j
    have h1 : ((2 * l' j : ℕ) : ℝ) ≤ ((2 * Np j : ℕ) : ℝ) := by exact_mod_cast (hfacts j).2.2.1
    have h2 : (0 : ℝ) < ((2 * Np j : ℕ) : ℝ) := by exact_mod_cast Nat.mul_pos two_pos (hNppos j)
    show (l' j : ℝ) / ((2 * Np j : ℕ) : ℝ) ≤ 1 / 2
    rw [div_le_iff₀ h2]
    push_cast at h1 ⊢
    linarith
  refine ⟨q', hq', fun _ => t0 + (mr (fun i => 2 * Np i) (fun i => (u' i : ℤ))).toNat,
    fun _ => ∏ i, (fun i => 2 * Np i) i, n + n + d', wc (n + n) d' w',
    Pc 1 (n + n) n d' (Fin.natAdd n) (Pf n (Mx fun i => 2 * Np i)) P',
    phic (n + n) d' (psi n (lx fun j => (l' j : ℝ) / (((fun i => 2 * Np i) j : ℕ) : ℝ)) w) φ',
    Real.toNNReal (n * (1 / w + 4)) + L', ?_, ?_, ⟨?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_⟩
  · intro i j hj
    exact hrange j hj
  · intro i
    exact hWlow
  · exact wc_bounds (n + n) d' w' (k - 2) (by omega) hw'
  · exact wc_mono (n + n) d' w' (fun i => (hw' i).1) hmono'
  · exact Pc_support 1 (n + n) n d' (Fin.natAdd n) (Fin.natAdd_injective _ _) w' _ P' (Pf_mem n _) hP'
  · exact phic_mem (n + n) d' _ φ' (psi_mem n _ w) hφ'
  · exact phic_supp (n + n) d' _ φ' (psi_supp n _ w hwpos (lx_le _ hlam)) hφs'
  · exact phic_lip (n + n) d' _ φ' _ L' (psi_mem n _ w) hφ' (psi_lip n _ w hwpos) hLip'
  · omega
  · have hnn : 0 ≤ (n : ℝ) * (1 / w + 4) := by rw [hw1]; positivity
    have h3 := nu3 n hn p c hp hcc
    have hL0 : (0 : ℝ) ≤ L' := L'.coe_nonneg
    obtain ⟨Lp, hLp⟩ : ∃ Lp : ℝ, Lp = n * (16 * n * Real.exp (2 * p) + 4) := ⟨_, rfl⟩
    have hLp0 : 0 ≤ Lp := by rw [hLp]; positivity
    rw [← hLp] at h3
    have hlog : Real.log (1 + (Lp + L')) ≤ Real.log (1 + Lp) + Real.log (1 + L') := by
      rw [← Real.log_mul (by positivity) (by positivity)]
      apply Real.log_le_log (by positivity)
      nlinarith
    push_cast
    rw [Real.coe_toNNReal _ hnn, hw1, ← hLp]
    linarith
  · rw [Fintype.expect_eq_sum_div_card]
    refine le_trans ?_ (div_le_div_of_nonneg_right hsum (Nat.cast_nonneg _))
    have e1 : (Fintype.card ((i : Fin n) → Fin (l' i)) : ℝ) = ∏ i, (l' i : ℝ) := by
      rw [Fintype.card_pi]
      simp
    have e2 : (Fintype.card (Fin 1 → Fin (∏ i, (2 * Np i))) : ℝ) = 2 ^ n * ∏ i, (Np i : ℝ) := by
      rw [Fintype.card_pi]
      simp [Finset.prod_mul_distrib]
    show Real.exp (-c) ≤ (ep - n * (ep / (2 * n))) * (Fintype.card ((i : Fin n) → Fin (l' i)) : ℝ) /
      (Fintype.card (Fin 1 → Fin (∏ i, (2 * Np i))) : ℝ)
    rw [e1, e2]
    obtain ⟨Q, hQ⟩ : ∃ Q : ℝ, Q = ∏ i, (Np i : ℝ) := ⟨_, rfl⟩
    have hQpos : 0 < Q := by
      rw [hQ]
      exact Finset.prod_pos fun i _ => by exact_mod_cast hNppos i
    have hY : ep ^ n * Q ≤ ∏ i, (l' i : ℝ) := by
      have h := Finset.prod_le_prod (s := Finset.univ) (f := fun i : Fin n => ep * (Np i : ℝ))
        (g := fun i => (l' i : ℝ)) (fun i _ => by positivity) (fun i _ => by rw [hep]; exact hlow i)
      rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← hQ] at h
      exact h
    rw [← hQ]
    have e3 : ep - n * (ep / (2 * n)) = ep / 2 := by
      field_simp
      ring
    rw [e3, le_div_iff₀ (by positivity)]
    have nu := nu2 n hn p c hp hcc
    rw [← hep] at nu
    obtain ⟨B2, hB2⟩ : ∃ B2 : ℝ, B2 = 2 ^ n := ⟨_, rfl⟩
    obtain ⟨en, hen⟩ : ∃ en : ℝ, en = ep ^ n := ⟨_, rfl⟩
    have hB2pos : 0 < B2 := by rw [hB2]; positivity
    have henpos : 0 < en := by rw [hen]; positivity
    rw [← hB2, ← hen] at nu
    rw [← hen] at hY
    rw [← hB2]
    calc Real.exp (-c) * (B2 * Q) ≤ ep / 2 * (en / B2) * (B2 * Q) :=
          mul_le_mul_of_nonneg_right nu (by positivity)
      _ = ep / 2 * (en * Q) := by field_simp
      _ ≤ ep / 2 * ∏ i, (l' i : ℝ) := mul_le_mul_of_nonneg_left hY (by positivity)

end OMA.L2

open Finset Real MvPolynomial
open scoped BigOperators NNReal

theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R1_H1_R3_H1_R5.H2 := by
  intro k hk n τ hτ hτ2
  obtain ⟨E, hE, h⟩ := OMA.L2.base k ((k - 1) * (k + 1)) hk (Nat.mul_pos (by omega) (by omega)) τ hτ hτ2
  refine ⟨E, hE, ?_⟩
  intro B T V G F S p a Λ D hp ha haΛ hΛ1 hABS N hN f hF d w P φ L hd hG hcost hscore
  subst hd
  exact h p a Λ D hp ha haΛ hΛ1 hABS N hN f hF P φ hG.2.2.2.1 hscore
