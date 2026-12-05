import OMAReductions.R_Erdos101_erdos_101_R1

/-!
# Squarefree linear-free reduction and sixteen-anchor-disjoint sparsity on curves

We reduce the bounded-degree algebraic curve quadruple-line estimate
`Erdos101.erdos_101.R1.H2` via squarefree linear-factor stripping and an
anchor-generation pipeline, completely independent of the irreducible-component
mixed-triple decomposition in `Erdos101.erdos_101.R1.H2.R1`.

Unconditionally proved below:
1. Squarefree linear-factor-free reduction (`squarefree_nonlinear_part`): from any
   nonzero `F : MvPolynomial (Fin 2) ℝ` (`4 ≤ deg F ≤ d`), we build a pairwise
   non-associated set of prime factors, discard linear factors (losing at most `4 * d`
   points under `NonCollinearFor 5`), and obtain a squarefree polynomial `G` with no
   linear factors and `deg G ≤ d`. If `deg G ≤ 3`, `four_lines_near_cubic` finishes
   immediately; otherwise `4 ≤ deg G ≤ d` and `delete_points_bound` preserves quadratic
   four-point-line density on `S' = S ∩ V(G)`.
2. Anchor-meeting elimination (`anchor_meeting_bound_four`) and shared-anchor elimination
   (`shared_anchor_bound_four`): on an anchor-generated subset `T ⊆ V(G)` with anchor set
   `B ⊆ T` (`|B|^2 ≤ C |T|`), at most `|B| * |T|` four-point lines meet `B`, and at most
   `4 * |B|^3` lines outside `B` have any two points sharing an anchor.

Hence all but `O_C(|T|^{3/2})` four-point lines of `T` avoid `B` and have four points
whose sixteen generating anchors in `B` are pairwise distinct. This splits `R1.H2` cleanly
into:
- `H1`: anchor-generated subset extraction on dense four-point-line configurations
  (which automatically preserves membership in `V(G)` since `T ⊆ S'`).
- `H2`: sixteen-anchor-disjoint four-point-line sparsity on squarefree, linear-factor-free
  algebraic curves of degree `4 ≤ deg G ≤ d`.
-/

namespace OMA.R_Erdos101_erdos_101_R1_H2_R4

open EuclideanGeometry MvPolynomial
open scoped Classical

/-- Extracting a positive-fraction anchor-generated subset retaining quadratically many
four-point lines from any dense four-point-line planar configuration. -/
def H1 : Prop :=
  ∀ δ : ℝ, 0 < δ → ∃ η : ℝ, 0 < η ∧ ∃ C N : ℕ,
    ∀ S : Finset ℝ², N ≤ S.card → NonCollinearFor 5 (S : Set ℝ²) →
      δ * (S.card : ℝ)^2 ≤ (linesWithPointsFor 4 (S : Set ℝ²)).ncard →
      ∃ T B : Finset ℝ², T ⊆ S ∧ B ⊆ T ∧
        η * (S.card : ℝ) ≤ T.card ∧ (B.card : ℝ)^2 ≤ (C : ℝ) * T.card ∧
        η * (T.card : ℝ)^2 ≤ (linesWithPointsFor 4 (T : Set ℝ²)).ncard ∧
        ∀ p ∈ T, p ∈ B ∨ ∃ a ∈ B, ∃ b ∈ B, ∃ c ∈ B, ∃ d ∈ B,
          a ≠ b ∧ c ≠ d ∧ line[ℝ, a, b] ≠ line[ℝ, c, d] ∧
          p ∈ line[ℝ, a, b] ∧ p ∈ line[ℝ, c, d]

/-- Sixteen-anchor-disjoint four-point-line sparsity on squarefree, linear-factor-free
real algebraic curves of degree between 4 and d. -/
def H2 : Prop :=
  ∀ d C : ℕ, ∀ η : ℝ, 0 < η → ∃ N : ℕ,
    ∀ T B : Finset ℝ², N ≤ T.card → NonCollinearFor 5 (T : Set ℝ²) →
      B ⊆ T → (B.card : ℝ)^2 ≤ (C : ℝ) * T.card →
      ∀ G : MvPolynomial (Fin 2) ℝ, G ≠ 0 → Squarefree G →
        4 ≤ G.totalDegree → G.totalDegree ≤ d →
        (∀ Q : MvPolynomial (Fin 2) ℝ, Irreducible Q → Q ∣ G → 2 ≤ Q.totalDegree) →
        (∀ p ∈ T, eval (fun i => p i) G = 0) →
        ∀ A : Finset (AffineSubspace ℝ ℝ²),
          (∀ L ∈ A, L ∈ linesWithPointsFor 4 (T : Set ℝ²) ∧ (∀ q ∈ B, q ∉ L) ∧
            ∃ p₁ ∈ T \ B, ∃ p₂ ∈ T \ B, ∃ p₃ ∈ T \ B, ∃ p₄ ∈ T \ B,
              ({p₁, p₂, p₃, p₄} : Finset ℝ²).card = 4 ∧
              p₁ ∈ L ∧ p₂ ∈ L ∧ p₃ ∈ L ∧ p₄ ∈ L ∧
              ∃ a₁ b₁ c₁ d₁ a₂ b₂ c₂ d₂ a₃ b₃ c₃ d₃ a₄ b₄ c₄ d₄ : ℝ²,
                ({a₁, b₁, c₁, d₁, a₂, b₂, c₂, d₂, a₃, b₃, c₃, d₃, a₄, b₄, c₄, d₄} : Finset ℝ²) ⊆ B ∧
                ({a₁, b₁, c₁, d₁, a₂, b₂, c₂, d₂, a₃, b₃, c₃, d₃, a₄, b₄, c₄, d₄} : Finset ℝ²).card = 16 ∧
                line[ℝ, a₁, b₁] ≠ line[ℝ, c₁, d₁] ∧ p₁ ∈ line[ℝ, a₁, b₁] ∧ p₁ ∈ line[ℝ, c₁, d₁] ∧
                line[ℝ, a₂, b₂] ≠ line[ℝ, c₂, d₂] ∧ p₂ ∈ line[ℝ, a₂, b₂] ∧ p₂ ∈ line[ℝ, c₂, d₂] ∧
                line[ℝ, a₃, b₃] ≠ line[ℝ, c₃, d₃] ∧ p₃ ∈ line[ℝ, a₃, b₃] ∧ p₃ ∈ line[ℝ, c₃, d₃] ∧
                line[ℝ, a₄, b₄] ≠ line[ℝ, c₄, d₄] ∧ p₄ ∈ line[ℝ, a₄, b₄] ∧ p₄ ∈ line[ℝ, c₄, d₄]) →
          (A.card : ℝ) < η * (T.card : ℝ)^2

/-- A nonconstant irreducible bivariate polynomial has positive total degree. -/
lemma irreducible_degree_pos {F : MvPolynomial (Fin 2) ℝ} (h : Irreducible F) :
    0 < F.totalDegree := by
  by_contra! hdeg
  have he := totalDegree_eq_zero_iff_eq_C.mp (Nat.eq_zero_of_le_zero hdeg)
  have hc : F.coeff 0 ≠ 0 := by
    intro hz
    rw [hz, map_zero] at he
    exact h.ne_zero he
  exact h.not_isUnit (he ▸ (isUnit_iff_ne_zero.mpr hc).map C)

/-- Any polynomial of total degree at most 1 is affine. -/
lemma affine_polynomial_form {F : MvPolynomial (Fin 2) ℝ} (hd : F.totalDegree ≤ 1) :
    ∃ a b c : ℝ, F = C c + C a * X 0 + C b * X 1 := by
  let u : Fin 2 →₀ ℕ := Finsupp.single 0 1
  let v : Fin 2 →₀ ℕ := Finsupp.single 1 1
  have hu : u ≠ 0 := by simp [u]
  have hv : v ≠ 0 := by simp [v]
  have huv : u ≠ v := by
    intro he
    have := DFunLike.congr_fun he 0
    simp [u, v] at this
  refine ⟨F.coeff u, F.coeff v, F.coeff 0, ?_⟩
  apply MvPolynomial.ext
  intro w
  rw [C_mul_X_eq_monomial, C_mul_X_eq_monomial]
  simp only [C_apply, coeff_add, coeff_monomial]
  change F.coeff w = (if 0 = w then F.coeff 0 else 0) +
    (if u = w then F.coeff u else 0) + (if v = w then F.coeff v else 0)
  by_cases h0 : w = 0
  · simp [h0, hu, hv]
  by_cases h1 : w = u
  · simp [h1, hu.symm, huv.symm]
  by_cases h2 : w = v
  · simp [h2, hv.symm, huv]
  simp only [if_neg (Ne.symm h0), if_neg (Ne.symm h1), if_neg (Ne.symm h2), add_zero]
  by_contra hne
  have he := (le_totalDegree (mem_support_iff.mpr hne)).trans hd
  rw [Finsupp.sum_fintype _ _ (by simp), Fin.sum_univ_two] at he
  have hcases : (w 0 = 0 ∧ w 1 = 0) ∨ (w 0 = 1 ∧ w 1 = 0) ∨ (w 0 = 0 ∧ w 1 = 1) := by omega
  rcases hcases with h | h | h
  · apply h0; ext i; fin_cases i <;> simp [h]
  · apply h1; ext i; fin_cases i <;> simp [u, h]
  · apply h2; ext i; fin_cases i <;> simp [v, h]

/-- Zero set of a nonzero degree ≤ 1 polynomial is collinear. -/
lemma linear_zeros_collinear {F : MvPolynomial (Fin 2) ℝ} (hF : F ≠ 0) (hd : F.totalDegree ≤ 1) :
    Collinear ℝ {p : ℝ² | eval (fun i => p i) F = 0} := by
  obtain ⟨a, b, c, rfl⟩ := affine_polynomial_form hd
  rw [collinear_iff_exists_forall_eq_smul_vadd]
  by_cases ha : a = 0
  · subst a
    by_cases hb : b = 0
    · subst b
      have hc : c ≠ 0 := by rintro rfl; simp at hF
      exact ⟨0, 0, fun p hp => False.elim (hc (by simpa using hp))⟩
    refine ⟨!₂[0, -c / b], !₂[1, 0], ?_⟩
    intro p hp
    have h : c + b * p 1 = 0 := by simpa using hp
    refine ⟨p 0, ?_⟩
    ext i
    fin_cases i
    · simp
    · simp; exact (eq_div_iff hb).mpr (by linarith)
  · refine ⟨!₂[-c / a, 0], !₂[-b / a, 1], ?_⟩
    intro p hp
    have h : c + a * p 0 + b * p 1 = 0 := by simpa using hp
    refine ⟨p 1, ?_⟩
    ext i
    fin_cases i
    · simp; field_simp; linarith
    · simp

/-- Under NonCollinearFor 5, any nonzero degree ≤ 1 factor contains at most 4 points of S. -/
lemma linear_component_card {F : MvPolynomial (Fin 2) ℝ} (hF : F ≠ 0) (hd : F.totalDegree ≤ 1)
    {S : Finset ℝ²} (hcap : NonCollinearFor 5 (S : Set ℝ²)) :
    (S.filter (fun p => eval (fun i => p i) F = 0)).card ≤ 4 := by
  by_contra! h
  obtain ⟨T, hT, hsize⟩ := Finset.exists_subset_card_eq
    (show 5 ≤ (S.filter (fun p => eval (fun i => p i) F = 0)).card by omega)
  apply hcap (T : Set ℝ²) (Finset.coe_subset.mpr (hT.trans (Finset.filter_subset ..)))
    T.finite_toSet (by simpa using hsize)
  exact Collinear.subset (fun p hp => (Finset.mem_filter.mp (hT hp)).2) (linear_zeros_collinear hF hd)

/-- From any multiset of primes, extract a pairwise non-associated Finset of primes
with the same zero set and bounded cardinality. -/
lemma deduplicate_primes (s : Multiset (MvPolynomial (Fin 2) ℝ))
    (hs : ∀ G ∈ s, Prime G) :
    ∃ D : Finset (MvPolynomial (Fin 2) ℝ),
      D.card ≤ s.card ∧
      (∀ G ∈ D, Prime G ∧ G ∈ s) ∧
      (∀ G ∈ D, ∀ H ∈ D, G ≠ H → ¬ Associated G H) ∧
      (∀ G ∈ s, ∃ H ∈ D, Associated G H) := by
  induction s using Multiset.induction_on with
  | empty =>
    exact ⟨∅, by simp, fun _ h => by simp at h, fun _ h => by simp at h, fun _ h => by simp at h⟩
  | cons G s ih =>
    have hG : Prime G := hs G (by simp)
    obtain ⟨D, hcard, hD, hnonassoc, hcov⟩ := ih fun H hH => hs H (by simp [hH])
    by_cases hex : ∃ H ∈ D, Associated G H
    · refine ⟨D, by rw [Multiset.card_cons]; exact hcard.trans (Nat.le_succ _),
        fun H hH => ⟨(hD H hH).1, Multiset.mem_cons_of_mem (hD H hH).2⟩,
        hnonassoc, ?_⟩
      intro K hK
      rcases Multiset.mem_cons.mp hK with hKG | hKs
      · rw [hKG]; exact hex
      · exact hcov K hKs
    · have hGnD : G ∉ D := fun hmem => hex ⟨G, hmem, Associated.refl G⟩
      refine ⟨insert G D, ?_, ?_, ?_, ?_⟩
      · rw [Finset.card_insert_of_notMem hGnD, Multiset.card_cons]
        omega
      · intro H hH
        rcases Finset.mem_insert.mp hH with hHG | hHD
        · rw [hHG]; exact ⟨hG, Multiset.mem_cons_self G s⟩
        · exact ⟨(hD H hHD).1, Multiset.mem_cons_of_mem (hD H hHD).2⟩
      · intro K hK L hL hKL hassoc
        rcases Finset.mem_insert.mp hK with hKG | hKD
        · rcases Finset.mem_insert.mp hL with hLG | hLD
          · exact hKL (hKG.trans hLG.symm)
          · rw [hKG] at hassoc; exact hex ⟨L, hLD, hassoc⟩
        · rcases Finset.mem_insert.mp hL with hLG | hLD
          · rw [hLG] at hassoc; exact hex ⟨K, hKD, hassoc.symm⟩
          · exact hnonassoc K hKD L hLD hKL hassoc
      · intro K hK
        rcases Multiset.mem_cons.mp hK with hKG | hKs
        · rw [hKG]; exact ⟨G, Finset.mem_insert_self G D, Associated.refl G⟩
        · obtain ⟨H, hHD, hassoc⟩ := hcov K hKs
          exact ⟨H, Finset.mem_insert_of_mem hHD, hassoc⟩

/-- A pairwise non-associated Finset of primes has a nonzero, squarefree product dividing
any element divisible by each member. -/
lemma prod_nonassoc_primes_props {D : Finset (MvPolynomial (Fin 2) ℝ)}
    (hprime : ∀ G ∈ D, Prime G)
    (hnonassoc : ∀ G ∈ D, ∀ H ∈ D, G ≠ H → ¬ Associated G H) :
    (∏ G ∈ D, G) ≠ 0 ∧ Squarefree (∏ G ∈ D, G) ∧
      (∀ F : MvPolynomial (Fin 2) ℝ, (∀ G ∈ D, G ∣ F) → (∏ G ∈ D, G) ∣ F) ∧
      (∀ Q : MvPolynomial (Fin 2) ℝ, Irreducible Q → Q ∣ ∏ G ∈ D, G → ∃ G ∈ D, Associated Q G) := by
  induction D using Finset.induction_on with
  | empty =>
    refine ⟨by simp, by simp, fun _ _ => by simp, fun Q hQ hdvd => ?_⟩
    simp only [Finset.prod_empty] at hdvd
    exact False.elim (hQ.not_isUnit (isUnit_of_dvd_one hdvd))
  | @insert G D' hGD' ih =>
    have hG : Prime G := hprime G (Finset.mem_insert_self G D')
    have hD'p : ∀ H ∈ D', Prime H := fun H hH => hprime H (Finset.mem_insert_of_mem hH)
    have hD'na : ∀ H ∈ D', ∀ K ∈ D', H ≠ K → ¬ Associated H K :=
      fun H hH K hK => hnonassoc H (Finset.mem_insert_of_mem hH) K (Finset.mem_insert_of_mem hK)
    obtain ⟨hPne, hPsq, hPdvd, hPirr⟩ := ih hD'p hD'na
    set P := ∏ H ∈ D', H
    have hGnotP : ¬ G ∣ P := by
      intro hGP
      obtain ⟨H, hHD', hassoc⟩ := hPirr G hG.irreducible hGP
      have hGH : G ≠ H := fun h => hGD' (h ▸ hHD')
      exact hnonassoc G (Finset.mem_insert_self G D') H (Finset.mem_insert_of_mem hHD') hGH hassoc
    rw [Finset.prod_insert hGD']
    refine ⟨mul_ne_zero hG.ne_zero hPne, ?_, ?_, ?_⟩
    · intro r hr
      by_cases hGr : G ∣ r
      · obtain ⟨t, rfl⟩ := hGr
        obtain ⟨u, hu⟩ := hr
        have hmul : G * P = G * (G * (t * t * u)) := by linear_combination hu
        have hP : P = G * (t * t * u) := mul_left_cancel₀ hG.ne_zero hmul
        exact False.elim (hGnotP ⟨t * t * u, hP⟩)
      · obtain ⟨u, hu⟩ := hr
        have hGu : G ∣ u := by
          have hG_rru : G ∣ (r * r) * u := ⟨P, hu.symm⟩
          rcases hG.dvd_or_dvd hG_rru with hGrr | hGu
          · exact False.elim ((hG.dvd_or_dvd hGrr).elim hGr hGr)
          · exact hGu
        obtain ⟨v, rfl⟩ := hGu
        have hmul : G * P = G * (r * r * v) := by linear_combination hu
        have hP : P = r * r * v := mul_left_cancel₀ hG.ne_zero hmul
        exact hPsq r ⟨v, hP⟩
    · intro F hF
      have hPF : P ∣ F := hPdvd F fun H hH => hF H (Finset.mem_insert_of_mem hH)
      obtain ⟨u, rfl⟩ := hPF
      have hGF : G ∣ P * u := hF G (Finset.mem_insert_self G D')
      have hGu : G ∣ u := (hG.dvd_or_dvd hGF).resolve_left hGnotP
      obtain ⟨v, rfl⟩ := hGu
      exact ⟨v, by ring⟩
    · intro Q hQ hQGP
      have hQp : Prime Q := UniqueFactorizationMonoid.irreducible_iff_prime.mp hQ
      rcases hQp.dvd_or_dvd hQGP with hQG | hQP
      · obtain ⟨u, hu⟩ := hQG
        rcases hG.irreducible.isUnit_or_isUnit hu with hQu | huu
        · exact False.elim (hQ.not_isUnit hQu)
        · exact ⟨G, Finset.mem_insert_self G D', ⟨huu.unit, by simpa using hu.symm⟩⟩
      · obtain ⟨H, hHD', hassoc⟩ := hPirr Q hQ hQP
        exact ⟨H, Finset.mem_insert_of_mem hHD', hassoc⟩

/-- Squarefree linear-factor-free reduction: given nonzero F of degree ≤ d vanishing on S,
obtain a squarefree, linear-factor-free polynomial G of degree ≤ F.totalDegree that vanishes
on all but at most 4 * F.totalDegree points of S. -/
lemma squarefree_nonlinear_part {F : MvPolynomial (Fin 2) ℝ} (hF : F ≠ 0)
    (S : Finset ℝ²) (hcap : NonCollinearFor 5 (S : Set ℝ²))
    (hS : ∀ p ∈ S, eval (fun i => p i) F = 0) :
    ∃ G : MvPolynomial (Fin 2) ℝ, G ≠ 0 ∧ Squarefree G ∧ G.totalDegree ≤ F.totalDegree ∧
      (∀ Q : MvPolynomial (Fin 2) ℝ, Irreducible Q → Q ∣ G → 2 ≤ Q.totalDegree) ∧
      (S.filter (fun p => eval (fun i => p i) G ≠ 0)).card ≤ 4 * F.totalDegree := by
  obtain ⟨s, hs_prime, hassoc⟩ := UniqueFactorizationMonoid.exists_prime_factors F hF
  have hs_card : s.card ≤ F.totalDegree := by
    have haux : ∀ m : Multiset (MvPolynomial (Fin 2) ℝ), (∀ H ∈ m, Prime H) → m.card ≤ m.prod.totalDegree := by
      intro m
      induction m using Multiset.induction_on with
      | empty => intro _; simp
      | cons H m ih =>
        intro hm
        have hH : Prime H := hm H (by simp)
        have hm' : ∀ K ∈ m, Prime K := fun K hK => hm K (by simp [hK])
        have hmne : m.prod ≠ 0 := fun h0 => (hm' 0 (Multiset.prod_eq_zero_iff.mp h0)).ne_zero rfl
        rw [Multiset.card_cons, Multiset.prod_cons, totalDegree_mul_of_isDomain hH.ne_zero hmne]
        have := irreducible_degree_pos hH.irreducible
        have := ih hm'
        omega
    exact (haux s hs_prime).trans (totalDegree_le_of_dvd_of_isDomain hassoc.dvd hF)
  obtain ⟨D, hDcard, hDmem, hDna, hDcov⟩ := deduplicate_primes s hs_prime
  let D_nl := D.filter (fun H => 2 ≤ H.totalDegree)
  let D_lin := D.filter (fun H => H.totalDegree ≤ 1)
  have hDnl_p : ∀ H ∈ D_nl, Prime H := fun H hH => (hDmem H (Finset.mem_filter.mp hH).1).1
  have hDnl_na : ∀ H ∈ D_nl, ∀ K ∈ D_nl, H ≠ K → ¬ Associated H K :=
    fun H hH K hK => hDna H (Finset.mem_filter.mp hH).1 K (Finset.mem_filter.mp hK).1
  obtain ⟨hGne, hGsq, hGdvd, hGirr⟩ := prod_nonassoc_primes_props hDnl_p hDnl_na
  set G := ∏ H ∈ D_nl, H
  have hG_dvd_F : G ∣ F := hGdvd F fun H hH =>
    (Multiset.dvd_prod (hDmem H (Finset.mem_filter.mp hH).1).2).trans hassoc.dvd
  refine ⟨G, hGne, hGsq, totalDegree_le_of_dvd_of_isDomain hG_dvd_F hF, ?_, ?_⟩
  · intro Q hQ hQG
    obtain ⟨H, hHDnl, hQH⟩ := hGirr Q hQ hQG
    have hdeg_eq : Q.totalDegree = H.totalDegree :=
      le_antisymm (totalDegree_le_of_dvd_of_isDomain hQH.dvd (hDnl_p H hHDnl).ne_zero)
        (totalDegree_le_of_dvd_of_isDomain hQH.symm.dvd hQ.ne_zero)
    rw [hdeg_eq]
    exact (Finset.mem_filter.mp hHDnl).2
  · have hsub : S.filter (fun p => eval (fun i => p i) G ≠ 0) ⊆
        D_lin.biUnion (fun H => S.filter (fun p => eval (fun i => p i) H = 0)) := by
      intro p hp
      obtain ⟨hpS, hpG⟩ := Finset.mem_filter.mp hp
      let e := eval (fun i => p i)
      have hsp : e s.prod = 0 := (Associated.map e hassoc).eq_zero_iff.mpr (hS p hpS)
      rw [← Multiset.prod_hom s e] at hsp
      obtain ⟨K, hKs, hKp⟩ := Multiset.mem_map.mp (Multiset.prod_eq_zero_iff.mp hsp)
      obtain ⟨H, hHD, hKH⟩ := hDcov K hKs
      have hHp : e H = 0 := (Associated.map e hKH).eq_zero_iff.mp hKp
      have hHlin : H.totalDegree ≤ 1 := by
        by_contra! hge2
        have hHDnl : H ∈ D_nl := Finset.mem_filter.mpr ⟨hHD, hge2⟩
        have heG : e G = 0 := by
          dsimp only [G]
          rw [map_prod]
          exact Finset.prod_eq_zero hHDnl hHp
        exact hpG heG
      exact Finset.mem_biUnion.mpr ⟨H, Finset.mem_filter.mpr ⟨hHD, hHlin⟩,
        Finset.mem_filter.mpr ⟨hpS, hHp⟩⟩
    calc
      (S.filter (fun p => eval (fun i => p i) G ≠ 0)).card
          ≤ (D_lin.biUnion (fun H => S.filter (fun p => eval (fun i => p i) H = 0))).card :=
            Finset.card_le_card hsub
      _ ≤ ∑ H ∈ D_lin, (S.filter (fun p => eval (fun i => p i) H = 0)).card := Finset.card_biUnion_le
      _ ≤ ∑ _H ∈ D_lin, 4 := Finset.sum_le_sum fun H hH =>
            linear_component_card (hDmem H (Finset.mem_filter.mp hH).1).1.ne_zero
              (Finset.mem_filter.mp hH).2 hcap
      _ = 4 * D_lin.card := by simp [mul_comm]
      _ ≤ 4 * F.totalDegree := Nat.mul_le_mul_left 4
            ((Finset.card_filter_le ..).trans (hDcard.trans hs_card))

/-- Any anchor line line[ℝ, x, y] (x, y ∈ B, x ≠ y) contains at most two points of T \ B
under NonCollinearFor 5 T. -/
lemma off_anchor_line_card_le_two {T B : Finset ℝ²} (hBT : B ⊆ T)
    (hcap : NonCollinearFor 5 (T : Set ℝ²)) {x y : ℝ²} (hx : x ∈ B) (hy : y ∈ B) (hxy : x ≠ y) :
    ((T \ B).filter (fun p => p ∈ line[ℝ, x, y])).card ≤ 2 := by
  set K := (T \ B).filter (fun p => p ∈ line[ℝ, x, y])
  by_contra! hgt
  have hxK : x ∉ K := fun h => (Finset.mem_sdiff.mp (Finset.mem_filter.mp h).1).2 hx
  have hyK : y ∉ K := fun h => (Finset.mem_sdiff.mp (Finset.mem_filter.mp h).1).2 hy
  have h5 : 5 ≤ (insert x (insert y K)).card := by
    rw [Finset.card_insert_of_notMem (by simp [hxy, hxK]), Finset.card_insert_of_notMem hyK]
    omega
  obtain ⟨U, hUsub, hUcard⟩ := Finset.exists_subset_card_eq h5
  have hUT : (U : Set ℝ²) ⊆ (T : Set ℝ²) := by
    intro p hp
    have hp' := hUsub hp
    simp only [Finset.mem_insert] at hp'
    rcases hp' with rfl | rfl | hpK
    · exact hBT hx
    · exact hBT hy
    · exact (Finset.mem_sdiff.mp (Finset.mem_filter.mp hpK).1).1
  have hUcol : Collinear ℝ (U : Set ℝ²) := by
    rw [collinear_iff_exists_forall_eq_smul_vadd]
    refine ⟨x, x -ᵥ y, ?_⟩
    intro p hp
    have hpL : p ∈ line[ℝ, x, y] := by
      have hp' := hUsub hp
      simp only [Finset.mem_insert] at hp'
      rcases hp' with hpx | hpy | hpK
      · rw [hpx]; exact left_mem_affineSpan_pair ℝ x y
      · rw [hpy]; exact right_mem_affineSpan_pair ℝ x y
      · exact (Finset.mem_filter.mp hpK).2
    have hv' : p -ᵥ x ∈ Submodule.span ℝ ({x -ᵥ y} : Set ℝ²) := by
      simpa only [vectorSpan_pair] using
        vsub_mem_vectorSpan_of_mem_affineSpan_of_mem_affineSpan hpL (left_mem_affineSpan_pair ℝ x y)
    obtain ⟨r, hr⟩ := Submodule.mem_span_singleton.mp hv'
    exact ⟨r, by rw [hr, vsub_vadd]⟩
  exact hcap (U : Set ℝ²) hUT U.finite_toSet (by simpa using hUcard) hUcol

/-- For any point p ∉ B at the intersection of two distinct anchor lines line[ℝ, a, b]
and line[ℝ, c, d] with a, b, c, d ∈ B, the four anchors are pairwise distinct. -/
lemma four_anchors_distinct {B : Finset ℝ²} {p a b c d : ℝ²}
    (hpB : p ∉ B) (ha : a ∈ B) (hb : b ∈ B) (_hc : c ∈ B) (_hd : d ∈ B)
    (hab : a ≠ b) (hcd : c ≠ d) (hline : line[ℝ, a, b] ≠ line[ℝ, c, d])
    (hp1 : p ∈ line[ℝ, a, b]) (hp2 : p ∈ line[ℝ, c, d]) :
    ({a, b, c, d} : Finset ℝ²).card = 4 := by
  have hdisj : ∀ u ∈ ({a, b} : Finset ℝ²), u ∉ ({c, d} : Finset ℝ²) := by
    intro u hu1 hu2
    have huB : u ∈ B := by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hu1
      rcases hu1 with hua | hub
      · rw [hua]; exact ha
      · rw [hub]; exact hb
    have hpu : p ≠ u := fun h => hpB (h ▸ huB)
    have huL1 : u ∈ line[ℝ, a, b] := by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hu1
      rcases hu1 with hua | hub
      · rw [hua]; exact left_mem_affineSpan_pair ℝ a b
      · rw [hub]; exact right_mem_affineSpan_pair ℝ a b
    have huL2 : u ∈ line[ℝ, c, d] := by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hu2
      rcases hu2 with huc | hud
      · rw [huc]; exact left_mem_affineSpan_pair ℝ c d
      · rw [hud]; exact right_mem_affineSpan_pair ℝ c d
    exact hline ((affineSpan_pair_eq_of_mem_of_mem_of_ne hp1 huL1 hpu).symm.trans
      (affineSpan_pair_eq_of_mem_of_mem_of_ne hp2 huL2 hpu))
  have hac : a ≠ c := fun h => hdisj a (by simp) (by simp [h])
  have had : a ≠ d := fun h => hdisj a (by simp) (by simp [h])
  have hbc : b ≠ c := fun h => hdisj b (by simp) (by simp [h])
  have hbd : b ≠ d := fun h => hdisj b (by simp) (by simp [h])
  rw [Finset.card_insert_of_notMem (by simp [hab, hac, had]),
    Finset.card_insert_of_notMem (by simp [hbc, hbd]),
    Finset.card_insert_of_notMem (by simp [hcd]),
    Finset.card_singleton]

/-- Anchor-meeting four-point lines number at most |B| * |T|. -/
lemma anchor_meeting_bound_four {T B : Finset ℝ²} (hBT : B ⊆ T)
    {A : Finset (AffineSubspace ℝ ℝ²)}
    (hA : ∀ L ∈ A, L ∈ linesWithPointsFor 4 (T : Set ℝ²)) :
    (A.filter (fun L => ∃ q ∈ B, q ∈ L)).card ≤ B.card * T.card := by
  have hsub : A.filter (fun L => ∃ q ∈ B, q ∈ L) ⊆ B.biUnion (fun q => A.filter (fun L => q ∈ L)) := by
    intro L hL
    obtain ⟨hLA, q, hqB, hqL⟩ := Finset.mem_filter.mp hL
    exact Finset.mem_biUnion.mpr ⟨q, hqB, Finset.mem_filter.mpr ⟨hLA, hqL⟩⟩
  calc
    _ ≤ (B.biUnion (fun q => A.filter (fun L => q ∈ L))).card := Finset.card_le_card hsub
    _ ≤ ∑ q ∈ B, (A.filter (fun L => q ∈ L)).card := Finset.card_biUnion_le
    _ ≤ ∑ _q ∈ B, T.card := Finset.sum_le_sum fun q hq => by
      have hp := OMA.R_Erdos101_erdos_101_R1.pencil_bound hA (hBT hq)
      omega
    _ = B.card * T.card := by simp

/-- Shared-anchor elimination for four-point lines outside B: at most 4 * |B|^3 lines contain
two distinct points of T \ B whose four-anchor sets intersect. -/
lemma shared_anchor_bound_four {T B : Finset ℝ²} (hBT : B ⊆ T)
    (hcap : NonCollinearFor 5 (T : Set ℝ²))
    (anc : ℝ² → ℝ² × ℝ² × ℝ² × ℝ²)
    (hanc : ∀ p ∈ T \ B,
      (anc p).1 ∈ B ∧ (anc p).2.1 ∈ B ∧ (anc p).2.2.1 ∈ B ∧ (anc p).2.2.2 ∈ B ∧
      (anc p).1 ≠ (anc p).2.1 ∧ (anc p).2.2.1 ≠ (anc p).2.2.2 ∧
      p ∈ line[ℝ, (anc p).1, (anc p).2.1] ∧ p ∈ line[ℝ, (anc p).2.2.1, (anc p).2.2.2])
    {A₁ : Finset (AffineSubspace ℝ ℝ²)}
    (hA₁ : ∀ L ∈ A₁, L ∈ linesWithPointsFor 4 (T : Set ℝ²)) :
    (A₁.filter (fun L => ∃ p ∈ T \ B, ∃ q ∈ T \ B, p ≠ q ∧ p ∈ L ∧ q ∈ L ∧
      ¬ Disjoint ({(anc p).1, (anc p).2.1, (anc p).2.2.1, (anc p).2.2.2} : Finset ℝ²)
        ({(anc q).1, (anc q).2.1, (anc q).2.2.1, (anc q).2.2.2} : Finset ℝ²))).card ≤
      4 * B.card ^ 3 := by
  let aset (p : ℝ²) : Finset ℝ² := {(anc p).1, (anc p).2.1, (anc p).2.2.1, (anc p).2.2.2}
  let N (x : ℝ²) : Finset ℝ² := (T \ B).filter (fun p => x ∈ aset p)
  have hN_card (x : ℝ²) (hx : x ∈ B) : (N x).card ≤ 2 * B.card := by
    have hsub : N x ⊆ (B.erase x).biUnion (fun y => (T \ B).filter (fun p => p ∈ line[ℝ, x, y])) := by
      intro p hp
      obtain ⟨hpTB, hxp⟩ := Finset.mem_filter.mp hp
      obtain ⟨ha, hb, hc, hd, hab, hcd, hp1, hp2⟩ := hanc p hpTB
      simp only [aset, Finset.mem_insert, Finset.mem_singleton] at hxp
      rcases hxp with rfl | rfl | rfl | rfl
      · exact Finset.mem_biUnion.mpr ⟨(anc p).2.1, Finset.mem_erase.mpr ⟨hab.symm, hb⟩,
          Finset.mem_filter.mpr ⟨hpTB, hp1⟩⟩
      · exact Finset.mem_biUnion.mpr ⟨(anc p).1, Finset.mem_erase.mpr ⟨hab, ha⟩,
          Finset.mem_filter.mpr ⟨hpTB, by simpa only [Set.pair_comm] using hp1⟩⟩
      · exact Finset.mem_biUnion.mpr ⟨(anc p).2.2.2, Finset.mem_erase.mpr ⟨hcd.symm, hd⟩,
          Finset.mem_filter.mpr ⟨hpTB, hp2⟩⟩
      · exact Finset.mem_biUnion.mpr ⟨(anc p).2.2.1, Finset.mem_erase.mpr ⟨hcd, hc⟩,
          Finset.mem_filter.mpr ⟨hpTB, by simpa only [Set.pair_comm] using hp2⟩⟩
    calc
      (N x).card ≤ ((B.erase x).biUnion (fun y => (T \ B).filter (fun p => p ∈ line[ℝ, x, y]))).card :=
        Finset.card_le_card hsub
      _ ≤ ∑ y ∈ B.erase x, ((T \ B).filter (fun p => p ∈ line[ℝ, x, y])).card := Finset.card_biUnion_le
      _ ≤ ∑ _y ∈ B.erase x, 2 := Finset.sum_le_sum fun y hy =>
        off_anchor_line_card_le_two hBT hcap hx (Finset.mem_erase.mp hy).2 (Finset.mem_erase.mp hy).1.symm
      _ = 2 * (B.erase x).card := by simp [mul_comm]
      _ ≤ 2 * B.card := Nat.mul_le_mul_left 2 Finset.card_erase_le
  let Bad := A₁.filter (fun L => ∃ p ∈ T \ B, ∃ q ∈ T \ B, p ≠ q ∧ p ∈ L ∧ q ∈ L ∧
    ¬ Disjoint (aset p) (aset q))
  have hBad_sub : Bad ⊆ B.biUnion (fun x => (N x ×ˢ N x).image (fun pq => line[ℝ, pq.1, pq.2])) := by
    intro L hL
    obtain ⟨hLA₁, p, hpTB, q, hqTB, hpq, hpL, hqL, hnd⟩ := Finset.mem_filter.mp hL
    obtain ⟨x, hxp, hxq⟩ := Finset.not_disjoint_iff.mp hnd
    have hxB : x ∈ B := by
      obtain ⟨ha, hb, hc, hd, _⟩ := hanc p hpTB
      simp only [aset, Finset.mem_insert, Finset.mem_singleton] at hxp
      rcases hxp with rfl | rfl | rfl | rfl <;> assumption
    refine Finset.mem_biUnion.mpr ⟨x, hxB, Finset.mem_image.mpr ⟨(p, q), ?_, ?_⟩⟩
    · exact Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨hpTB, hxp⟩, Finset.mem_filter.mpr ⟨hqTB, hxq⟩⟩
    · exact OMA.R_Erdos101_erdos_101_R1.line_through (hA₁ L hLA₁) hpL hqL hpq
  calc
    Bad.card ≤ (B.biUnion (fun x => (N x ×ˢ N x).image (fun pq => line[ℝ, pq.1, pq.2]))).card :=
      Finset.card_le_card hBad_sub
    _ ≤ ∑ x ∈ B, ((N x ×ˢ N x).image (fun pq => line[ℝ, pq.1, pq.2])).card := Finset.card_biUnion_le
    _ ≤ ∑ x ∈ B, (N x ×ˢ N x).card := Finset.sum_le_sum fun _ _ => Finset.card_image_le
    _ = ∑ x ∈ B, (N x).card * (N x).card := Finset.sum_congr rfl fun _ _ => Finset.card_product _ _
    _ ≤ ∑ _x ∈ B, (2 * B.card) * (2 * B.card) := Finset.sum_le_sum fun x hx =>
      Nat.mul_le_mul (hN_card x hx) (hN_card x hx)
    _ = 4 * B.card ^ 3 := by simp; ring

/-- Extract four distinct elements from a Finset of cardinality 4. -/
lemma exists_four_distinct {s : Finset ℝ²} (hs : s.card = 4) :
    ∃ p₁ ∈ s, ∃ p₂ ∈ s, ∃ p₃ ∈ s, ∃ p₄ ∈ s,
      ({p₁, p₂, p₃, p₄} : Finset ℝ²).card = 4 ∧
      p₁ ≠ p₂ ∧ p₁ ≠ p₃ ∧ p₁ ≠ p₄ ∧ p₂ ≠ p₃ ∧ p₂ ≠ p₄ ∧ p₃ ≠ p₄ := by
  obtain ⟨p₁, hp₁⟩ := Finset.card_pos.mp (by omega : 0 < s.card)
  have h2 : (s.erase p₁).card = 3 := by rw [Finset.card_erase_of_mem hp₁]; omega
  obtain ⟨p₂, hp₂⟩ := Finset.card_pos.mp (by omega : 0 < (s.erase p₁).card)
  have h3 : ((s.erase p₁).erase p₂).card = 2 := by rw [Finset.card_erase_of_mem hp₂]; omega
  obtain ⟨p₃, hp₃⟩ := Finset.card_pos.mp (by omega : 0 < ((s.erase p₁).erase p₂).card)
  have h4 : (((s.erase p₁).erase p₂).erase p₃).card = 1 := by rw [Finset.card_erase_of_mem hp₃]; omega
  obtain ⟨p₄, hp₄⟩ := Finset.card_pos.mp (by omega : 0 < (((s.erase p₁).erase p₂).erase p₃).card)
  obtain ⟨h21, hp₂s⟩ := Finset.mem_erase.mp hp₂
  obtain ⟨h32, hp₃'⟩ := Finset.mem_erase.mp hp₃
  obtain ⟨h31, hp₃s⟩ := Finset.mem_erase.mp hp₃'
  obtain ⟨h43, hp₄'⟩ := Finset.mem_erase.mp hp₄
  obtain ⟨h42, hp₄''⟩ := Finset.mem_erase.mp hp₄'
  obtain ⟨h41, hp₄s⟩ := Finset.mem_erase.mp hp₄''
  refine ⟨p₁, hp₁, p₂, hp₂s, p₃, hp₃s, p₄, hp₄s, ?_,
    h21.symm, h31.symm, h41.symm, h32.symm, h42.symm, h43.symm⟩
  rw [Finset.card_insert_of_notMem (by simp [h21.symm, h31.symm, h41.symm]),
    Finset.card_insert_of_notMem (by simp [h32.symm, h42.symm]),
    Finset.card_insert_of_notMem (by simp [h43.symm]),
    Finset.card_singleton]

/-- Disjoint union of four 4-element Finsets has cardinality 16. -/
lemma card_sixteen_union {a₁ b₁ c₁ d₁ a₂ b₂ c₂ d₂ a₃ b₃ c₃ d₃ a₄ b₄ c₄ d₄ : ℝ²}
    (h1 : ({a₁, b₁, c₁, d₁} : Finset ℝ²).card = 4)
    (h2 : ({a₂, b₂, c₂, d₂} : Finset ℝ²).card = 4)
    (h3 : ({a₃, b₃, c₃, d₃} : Finset ℝ²).card = 4)
    (h4 : ({a₄, b₄, c₄, d₄} : Finset ℝ²).card = 4)
    (hd12 : Disjoint ({a₁, b₁, c₁, d₁} : Finset ℝ²) ({a₂, b₂, c₂, d₂} : Finset ℝ²))
    (hd13 : Disjoint ({a₁, b₁, c₁, d₁} : Finset ℝ²) ({a₃, b₃, c₃, d₃} : Finset ℝ²))
    (hd14 : Disjoint ({a₁, b₁, c₁, d₁} : Finset ℝ²) ({a₄, b₄, c₄, d₄} : Finset ℝ²))
    (hd23 : Disjoint ({a₂, b₂, c₂, d₂} : Finset ℝ²) ({a₃, b₃, c₃, d₃} : Finset ℝ²))
    (hd24 : Disjoint ({a₂, b₂, c₂, d₂} : Finset ℝ²) ({a₄, b₄, c₄, d₄} : Finset ℝ²))
    (hd34 : Disjoint ({a₃, b₃, c₃, d₃} : Finset ℝ²) ({a₄, b₄, c₄, d₄} : Finset ℝ²)) :
    ({a₁, b₁, c₁, d₁, a₂, b₂, c₂, d₂, a₃, b₃, c₃, d₃, a₄, b₄, c₄, d₄} : Finset ℝ²).card = 16 := by
  let s1 : Finset ℝ² := {a₁, b₁, c₁, d₁}
  let s2 : Finset ℝ² := {a₂, b₂, c₂, d₂}
  let s3 : Finset ℝ² := {a₃, b₃, c₃, d₃}
  let s4 : Finset ℝ² := {a₄, b₄, c₄, d₄}
  have heq : ({a₁, b₁, c₁, d₁, a₂, b₂, c₂, d₂, a₃, b₃, c₃, d₃, a₄, b₄, c₄, d₄} : Finset ℝ²) =
      ((s1 ∪ s2) ∪ s3) ∪ s4 := by
    ext x
    simp only [s1, s2, s3, s4, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, or_assoc]
  have hd12_3 : Disjoint (s1 ∪ s2) s3 := Finset.disjoint_union_left.mpr ⟨hd13, hd23⟩
  have hd123_4 : Disjoint ((s1 ∪ s2) ∪ s3) s4 :=
    Finset.disjoint_union_left.mpr ⟨Finset.disjoint_union_left.mpr ⟨hd14, hd24⟩, hd34⟩
  rw [heq, Finset.card_union_of_disjoint hd123_4, Finset.card_union_of_disjoint hd12_3,
    Finset.card_union_of_disjoint hd12, h1, h2, h3, h4]

lemma le_of_sq_le_sq_nonneg {a b : ℝ} (hb : 0 ≤ b) (h : a ^ 2 ≤ b ^ 2) : a ≤ b := by
  by_contra! hlt
  have : b ^ 2 < a ^ 2 := by nlinarith
  linarith

theorem main : H1 → H2 → OMA.R_Erdos101_erdos_101_R1.H2 := by
  intro hextract hsparse d ε hε
  obtain ⟨η, hη, C, N₁, hH1⟩ := hextract (ε / 2) (half_pos hε)
  obtain ⟨N₂, hH2⟩ := hsparse d C (η / 2) (half_pos hη)
  -- Thresholds for anchor-meeting and shared-anchor elimination on T.
  have hη4_pos : 0 < η / 4 := by linarith only [hη]
  have hη4_sq_pos : 0 < (η / 4) ^ 2 := sq_pos_of_pos hη4_pos
  obtain ⟨M₁, hM₁⟩ := exists_nat_gt ((C : ℝ) / (η / 4) ^ 2)
  obtain ⟨M₂, hM₂⟩ := exists_nat_gt (16 * (C : ℝ) ^ 3 / (η / 4) ^ 2)
  let M_T : ℕ := max N₂ (max M₁ (max M₂ 1))
  -- Threshold on S' so η * |S'| ≥ M_T and |S'| ≥ N₁.
  obtain ⟨M_S0, hM_S0⟩ := exists_nat_gt ((M_T : ℝ) / η)
  let M_S : ℕ := max N₁ M_S0
  -- Threshold on n so cubic/linear errors ≤ (ε/2) * n^2 and 6*ε * n^2 ≤ |S'|^2 forces |S'| ≥ M_S.
  obtain ⟨N_cub, hN_cub⟩ := exists_nat_gt ((9 + 4 * (d : ℝ)) / (3 * ε))
  obtain ⟨N_del, hN_del⟩ := exists_nat_gt ((8 * (d : ℝ)) / (3 * ε))
  obtain ⟨N_sz, hN_sz⟩ := exists_nat_gt ((M_S : ℝ) / Real.sqrt (6 * ε))
  refine ⟨max (max N_cub N_del) (max N_sz 1), ?_⟩
  intro n hn S hScard hScap F hF _hF4 hFd hSF
  have hn_pos : (0 : ℝ) < n := by
    have : 1 ≤ n := ((le_max_right N_sz 1).trans (le_max_right _ _)).trans hn
    exact_mod_cast (show 0 < n by omega)
  -- Step 1: Squarefree linear-factor-free reduction.
  obtain ⟨G, hGne, hGsq, hGdegF, hGnl, hGoff⟩ := squarefree_nonlinear_part hF S hScap hSF
  have hGd : G.totalDegree ≤ d := hGdegF.trans hFd
  have hGoff_d : (S.filter (fun p => eval (fun i => p i) G ≠ 0)).card ≤ 4 * d :=
    hGoff.trans (Nat.mul_le_mul_left 4 hFd)
  -- Step 2: If deg G ≤ 3, four_lines_near_cubic resolves the bound unconditionally.
  by_cases hG3 : G.totalDegree ≤ 3
  · have hnear := OMA.R_Erdos101_erdos_101_R1.four_lines_near_cubic S G hGne hG3
    have hnear_r : 3 * ((linesWithPointsFor 4 (S : Set ℝ²)).ncard : ℝ) ≤
        9 + 4 * (d : ℝ) * (n : ℝ) := by
      have h1 : 3 * (linesWithPointsFor 4 (S : Set ℝ²)).ncard ≤ 9 + 4 * d * n := by
        have hS1 : S.card - 1 ≤ n := (Nat.sub_le S.card 1).trans hScard
        calc
          3 * (linesWithPointsFor 4 (S : Set ℝ²)).ncard
              ≤ 3 * G.totalDegree + (S.filter (fun p => eval (fun i => p i) G ≠ 0)).card * (S.card - 1) := hnear
          _ ≤ 3 * 3 + (4 * d) * n := Nat.add_le_add (Nat.mul_le_mul_left 3 hG3) (Nat.mul_le_mul hGoff_d hS1)
          _ = 9 + 4 * d * n := by ring
      exact_mod_cast h1
    have hNcub_n : (N_cub : ℝ) ≤ (n : ℝ) := by
      exact_mod_cast ((le_max_left N_cub N_del).trans (le_max_left _ _)).trans hn
    have h3e_pos : 0 < 3 * ε := by linarith only [hε]
    have h94d : 9 + 4 * (d : ℝ) ≤ 3 * ε * (n : ℝ) := by
      have h1 : 9 + 4 * (d : ℝ) < 3 * ε * (N_cub : ℝ) :=
        ((div_lt_iff₀ h3e_pos).mp hN_cub).trans_eq (mul_comm _ _)
      exact h1.le.trans (mul_le_mul_of_nonneg_left hNcub_n h3e_pos.le)
    have h9_le : (9 : ℝ) ≤ 9 * (n : ℝ) := by
      have : (1 : ℝ) ≤ (n : ℝ) := by
        exact_mod_cast ((le_max_right N_sz 1).trans (le_max_right _ _)).trans hn
      linarith only [this]
    have hbound : 9 + 4 * (d : ℝ) * (n : ℝ) ≤ 3 * ε * (n : ℝ) ^ 2 := by
      have hmul := mul_le_mul_of_nonneg_right h94d hn_pos.le
      nlinarith only [hmul, h9_le]
    linarith only [hnear_r, hbound]
  -- Step 3: Now 4 ≤ G.totalDegree ≤ d. Assume for contradiction > ε * n^2 four-point lines.
  have hG4 : 4 ≤ G.totalDegree := by omega
  by_contra! hgt
  let S' := S.filter (fun p => eval (fun i => p i) G = 0)
  have hS'S : S' ⊆ S := Finset.filter_subset ..
  have hdel := OMA.R_Erdos101_erdos_101_R1.delete_points_bound hS'S
  have hsdiff : S \ S' = S.filter (fun p => eval (fun i => p i) G ≠ 0) := by
    ext p; by_cases hp : p ∈ S <;> simp [hp, S']
  rw [hsdiff] at hdel
  have hS'_dense_n : (ε / 2) * (n : ℝ) ^ 2 ≤ ((linesWithPointsFor 4 (S' : Set ℝ²)).ncard : ℝ) := by
    have hdel_r : 3 * ((linesWithPointsFor 4 (S : Set ℝ²)).ncard : ℝ) ≤
        3 * ((linesWithPointsFor 4 (S' : Set ℝ²)).ncard : ℝ) + 4 * (d : ℝ) * (n : ℝ) := by
      have h1 : 3 * (linesWithPointsFor 4 (S : Set ℝ²)).ncard ≤
          3 * (linesWithPointsFor 4 (S' : Set ℝ²)).ncard + 4 * d * n := by
        have hS1 : S.card - 1 ≤ n := (Nat.sub_le S.card 1).trans hScard
        calc
          3 * (linesWithPointsFor 4 (S : Set ℝ²)).ncard
              ≤ 3 * (linesWithPointsFor 4 (S' : Set ℝ²)).ncard +
                (S.filter (fun p => eval (fun i => p i) G ≠ 0)).card * (S.card - 1) := hdel
          _ ≤ 3 * (linesWithPointsFor 4 (S' : Set ℝ²)).ncard + 4 * d * n :=
            Nat.add_le_add_left (Nat.mul_le_mul hGoff_d hS1) _
      exact_mod_cast h1
    have hNdel_n : (N_del : ℝ) ≤ (n : ℝ) := by
      exact_mod_cast ((le_max_right N_cub N_del).trans (le_max_left _ _)).trans hn
    have h3e_pos : 0 < 3 * ε := by linarith only [hε]
    have h8d : 8 * (d : ℝ) ≤ 3 * ε * (n : ℝ) := by
      have h1 : 8 * (d : ℝ) < 3 * ε * (N_del : ℝ) :=
        ((div_lt_iff₀ h3e_pos).mp hN_del).trans_eq (mul_comm _ _)
      exact h1.le.trans (mul_le_mul_of_nonneg_left hNdel_n h3e_pos.le)
    have h4dn : 4 * (d : ℝ) * (n : ℝ) ≤ (3 / 2) * ε * (n : ℝ) ^ 2 := by
      have hmul := mul_le_mul_of_nonneg_right h8d hn_pos.le
      nlinarith only [hmul]
    linarith only [hgt, hdel_r, h4dn]
  -- Pair bound on S' shows |S'| ≥ √(6 ε) * n ≥ M_S ≥ N₁.
  have hS'_card_ge : M_S ≤ S'.card := by
    have hfin := OMA.R_Erdos101_erdos_101_R1.four_lines_finite S'
    have hpb := OMA.R_Erdos101_erdos_101_R1.pair_bound (S := S') (A := hfin.toFinset)
      (fun _ hL => hfin.mem_toFinset.mp hL)
    rw [← Set.ncard_eq_toFinset_card _ hfin] at hpb
    have h12 : 12 * ((linesWithPointsFor 4 (S' : Set ℝ²)).ncard : ℝ) ≤ (S'.card : ℝ) ^ 2 := by
      have h1 : 12 * (linesWithPointsFor 4 (S' : Set ℝ²)).ncard ≤ S'.card * S'.card :=
        hpb.trans (Nat.mul_le_mul_left _ (Nat.sub_le _ _))
      have h2 : (12 * (linesWithPointsFor 4 (S' : Set ℝ²)).ncard : ℝ) ≤ (S'.card : ℝ) * (S'.card : ℝ) := by
        exact_mod_cast h1
      nlinarith only [h2]
    have hsq : (Real.sqrt (6 * ε) * (n : ℝ)) ^ 2 ≤ (S'.card : ℝ) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (by linarith only [hε])]
      linarith only [hS'_dense_n, h12]
    have hS'lo : Real.sqrt (6 * ε) * (n : ℝ) ≤ (S'.card : ℝ) :=
      le_of_sq_le_sq_nonneg (Nat.cast_nonneg _) hsq
    have hNsz_n : (N_sz : ℝ) ≤ (n : ℝ) := by
      exact_mod_cast ((le_max_left N_sz 1).trans (le_max_right _ _)).trans hn
    have hsqrt_pos : 0 < Real.sqrt (6 * ε) := Real.sqrt_pos.mpr (by linarith only [hε])
    have hMS_lt : (M_S : ℝ) < Real.sqrt (6 * ε) * (N_sz : ℝ) :=
      ((div_lt_iff₀ hsqrt_pos).mp hN_sz).trans_eq (mul_comm _ _)
    have hMS_le : (M_S : ℝ) ≤ (S'.card : ℝ) :=
      (hMS_lt.le.trans (mul_le_mul_of_nonneg_left hNsz_n hsqrt_pos.le)).trans hS'lo
    exact_mod_cast hMS_le
  have hS'_dense : (ε / 2) * (S'.card : ℝ) ^ 2 ≤ ((linesWithPointsFor 4 (S' : Set ℝ²)).ncard : ℝ) := by
    have hle : (S'.card : ℝ) ≤ (n : ℝ) := by
      exact_mod_cast (Finset.card_le_card hS'S).trans hScard
    have hsq : (S'.card : ℝ) ^ 2 ≤ (n : ℝ) ^ 2 := pow_le_pow_left₀ (Nat.cast_nonneg _) hle 2
    exact (mul_le_mul_of_nonneg_left hsq (half_pos hε).le).trans hS'_dense_n
  have hS'cap : NonCollinearFor 5 (S' : Set ℝ²) :=
    NonCollinearFor.subset (Finset.coe_subset.mpr hS'S) hScap
  -- Step 4: Apply H1 to extract anchor-generated (T, B) inside S' ⊆ V(G).
  obtain ⟨T, B, hTS', hBT, hTsize, hBsize, hTdense, hgen⟩ :=
    hH1 S' ((le_max_left N₁ M_S0).trans hS'_card_ge) hS'cap hS'_dense
  have hT_ge_MT : M_T ≤ T.card := by
    have hMS0_le : (M_S0 : ℝ) ≤ (S'.card : ℝ) := by
      exact_mod_cast (le_max_right N₁ M_S0).trans hS'_card_ge
    have hMT_lt : (M_T : ℝ) < η * (M_S0 : ℝ) :=
      ((div_lt_iff₀ hη).mp hM_S0).trans_eq (mul_comm _ _)
    have hMT_le : (M_T : ℝ) ≤ (T.card : ℝ) :=
      (hMT_lt.le.trans (mul_le_mul_of_nonneg_left hMS0_le hη.le)).trans hTsize
    exact_mod_cast hMT_le
  have hTpos : (0 : ℝ) < T.card := by
    have : 1 ≤ T.card := ((le_max_right M₂ 1).trans ((le_max_right M₁ _).trans (le_max_right N₂ _))).trans hT_ge_MT
    exact_mod_cast (show 0 < T.card by omega)
  have hTcap : NonCollinearFor 5 (T : Set ℝ²) :=
    NonCollinearFor.subset (Finset.coe_subset.mpr hTS') hS'cap
  -- Step 5: Choose canonical anchor quadruples on T \ B and eliminate anchor-meeting & shared-anchor lines.
  have hgen_tb (p : ℝ²) (hp : p ∈ T \ B) :
      ∃ q : ℝ² × ℝ² × ℝ² × ℝ²,
        q.1 ∈ B ∧ q.2.1 ∈ B ∧ q.2.2.1 ∈ B ∧ q.2.2.2 ∈ B ∧
        q.1 ≠ q.2.1 ∧ q.2.2.1 ≠ q.2.2.2 ∧
        line[ℝ, q.1, q.2.1] ≠ line[ℝ, q.2.2.1, q.2.2.2] ∧
        p ∈ line[ℝ, q.1, q.2.1] ∧ p ∈ line[ℝ, q.2.2.1, q.2.2.2] := by
    obtain ⟨hpT, hpB⟩ := Finset.mem_sdiff.mp hp
    obtain ⟨a, ha, b, hb, c, hc, d, hd, hab, hcd, hline, hp1, hp2⟩ := (hgen p hpT).resolve_left hpB
    exact ⟨(a, b, c, d), ha, hb, hc, hd, hab, hcd, hline, hp1, hp2⟩
  let anc (p : ℝ²) : ℝ² × ℝ² × ℝ² × ℝ² :=
    if hp : p ∈ T \ B then (hgen_tb p hp).choose else (0, 0, 0, 0)
  have hanc_spec (p : ℝ²) (hp : p ∈ T \ B) :
      (anc p).1 ∈ B ∧ (anc p).2.1 ∈ B ∧ (anc p).2.2.1 ∈ B ∧ (anc p).2.2.2 ∈ B ∧
      (anc p).1 ≠ (anc p).2.1 ∧ (anc p).2.2.1 ≠ (anc p).2.2.2 ∧
      line[ℝ, (anc p).1, (anc p).2.1] ≠ line[ℝ, (anc p).2.2.1, (anc p).2.2.2] ∧
      p ∈ line[ℝ, (anc p).1, (anc p).2.1] ∧ p ∈ line[ℝ, (anc p).2.2.1, (anc p).2.2.2] := by
    simpa only [anc, dif_pos hp] using (hgen_tb p hp).choose_spec
  let A_all := (OMA.R_Erdos101_erdos_101_R1.four_lines_finite T).toFinset
  have hA_all_mem (L) : L ∈ A_all ↔ L ∈ linesWithPointsFor 4 (T : Set ℝ²) :=
    (OMA.R_Erdos101_erdos_101_R1.four_lines_finite T).mem_toFinset
  have hA_all_card : (A_all.card : ℝ) ≥ η * (T.card : ℝ) ^ 2 := by
    rw [← Set.ncard_eq_toFinset_card _ (OMA.R_Erdos101_erdos_101_R1.four_lines_finite T)]
    exact hTdense
  let A₁ := A_all.filter (fun L => ∀ q ∈ B, q ∉ L)
  let A_hit := A_all.filter (fun L => ∃ q ∈ B, q ∈ L)
  have hHit : A_hit.card ≤ B.card * T.card :=
    anchor_meeting_bound_four hBT fun L hL => (hA_all_mem L).mp hL
  let A_sh := A₁.filter (fun L => ∃ p ∈ T \ B, ∃ q ∈ T \ B, p ≠ q ∧ p ∈ L ∧ q ∈ L ∧
    ¬ Disjoint ({(anc p).1, (anc p).2.1, (anc p).2.2.1, (anc p).2.2.2} : Finset ℝ²)
      ({(anc q).1, (anc q).2.1, (anc q).2.2.1, (anc q).2.2.2} : Finset ℝ²))
  have hSh : A_sh.card ≤ 4 * B.card ^ 3 :=
    shared_anchor_bound_four hBT hTcap anc (fun p hp => by
      obtain ⟨h1, h2, h3, h4, h5, h6, _, h8, h9⟩ := hanc_spec p hp
      exact ⟨h1, h2, h3, h4, h5, h6, h8, h9⟩)
      (fun L hL => (hA_all_mem L).mp (Finset.mem_filter.mp hL).1)
  let A₂ := A₁ \ A_sh
  have hcover : A_all ⊆ A_hit ∪ A_sh ∪ A₂ := by
    intro L hL
    by_cases hhit : ∃ q ∈ B, q ∈ L
    · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hL, hhit⟩))
    · have hL1 : L ∈ A₁ := Finset.mem_filter.mpr ⟨hL, by push Not at hhit; exact hhit⟩
      by_cases hsh : L ∈ A_sh
      · exact Finset.mem_union_left _ (Finset.mem_union_right _ hsh)
      · exact Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨hL1, hsh⟩)
  have hcard_split : A_all.card ≤ A_hit.card + A_sh.card + A₂.card :=
    (Finset.card_le_card hcover).trans ((Finset.card_union_le ..).trans
      (Nat.add_le_add_right (Finset.card_union_le ..) _))
  have hHit_real : (A_hit.card : ℝ) ≤ (η / 4) * (T.card : ℝ) ^ 2 := by
    have hM1T : (M₁ : ℝ) ≤ (T.card : ℝ) := by
      exact_mod_cast ((le_max_left M₁ _).trans (le_max_right N₂ _)).trans hT_ge_MT
    have hC_le : (C : ℝ) ≤ (η / 4) ^ 2 * (T.card : ℝ) := by
      have h1 : (C : ℝ) < (η / 4) ^ 2 * (M₁ : ℝ) :=
        ((div_lt_iff₀ hη4_sq_pos).mp hM₁).trans_eq (mul_comm _ _)
      exact h1.le.trans (mul_le_mul_of_nonneg_left hM1T hη4_sq_pos.le)
    have hB_le : (B.card : ℝ) ≤ (η / 4) * (T.card : ℝ) := by
      have hsq : (B.card : ℝ) ^ 2 ≤ ((η / 4) * (T.card : ℝ)) ^ 2 := by
        calc
          (B.card : ℝ) ^ 2 ≤ (C : ℝ) * (T.card : ℝ) := hBsize
          _ ≤ ((η / 4) ^ 2 * (T.card : ℝ)) * (T.card : ℝ) :=
            mul_le_mul_of_nonneg_right hC_le hTpos.le
          _ = ((η / 4) * (T.card : ℝ)) ^ 2 := by ring
      exact le_of_sq_le_sq_nonneg (mul_nonneg hη4_pos.le hTpos.le) hsq
    have hHit' : (A_hit.card : ℝ) ≤ (B.card : ℝ) * (T.card : ℝ) := by exact_mod_cast hHit
    calc
      (A_hit.card : ℝ) ≤ (B.card : ℝ) * (T.card : ℝ) := hHit'
      _ ≤ ((η / 4) * (T.card : ℝ)) * (T.card : ℝ) := mul_le_mul_of_nonneg_right hB_le hTpos.le
      _ = (η / 4) * (T.card : ℝ) ^ 2 := by ring
  have hSh_real : (A_sh.card : ℝ) ≤ (η / 4) * (T.card : ℝ) ^ 2 := by
    have hM2T : (M₂ : ℝ) ≤ (T.card : ℝ) := by
      exact_mod_cast ((le_max_left M₂ 1).trans ((le_max_right M₁ _).trans (le_max_right N₂ _))).trans hT_ge_MT
    have hC3_le : 16 * (C : ℝ) ^ 3 ≤ (η / 4) ^ 2 * (T.card : ℝ) := by
      have h1 : 16 * (C : ℝ) ^ 3 < (η / 4) ^ 2 * (M₂ : ℝ) :=
        ((div_lt_iff₀ hη4_sq_pos).mp hM₂).trans_eq (mul_comm _ _)
      exact h1.le.trans (mul_le_mul_of_nonneg_left hM2T hη4_sq_pos.le)
    have hB6 : (4 * (B.card : ℝ) ^ 3) ^ 2 ≤ ((η / 4) * (T.card : ℝ) ^ 2) ^ 2 := by
      have hBcub : ((B.card : ℝ) ^ 2) ^ 3 ≤ ((C : ℝ) * (T.card : ℝ)) ^ 3 :=
        pow_le_pow_left₀ (sq_nonneg _) hBsize 3
      calc
        (4 * (B.card : ℝ) ^ 3) ^ 2 = 16 * ((B.card : ℝ) ^ 2) ^ 3 := by ring
        _ ≤ 16 * ((C : ℝ) * (T.card : ℝ)) ^ 3 := by linarith only [hBcub]
        _ = (16 * (C : ℝ) ^ 3) * (T.card : ℝ) ^ 3 := by ring
        _ ≤ ((η / 4) ^ 2 * (T.card : ℝ)) * (T.card : ℝ) ^ 3 :=
          mul_le_mul_of_nonneg_right hC3_le (pow_nonneg hTpos.le 3)
        _ = ((η / 4) * (T.card : ℝ) ^ 2) ^ 2 := by ring
    have h4B3 : 4 * (B.card : ℝ) ^ 3 ≤ (η / 4) * (T.card : ℝ) ^ 2 :=
      le_of_sq_le_sq_nonneg (mul_nonneg hη4_pos.le (sq_nonneg _)) hB6
    have hSh' : (A_sh.card : ℝ) ≤ 4 * (B.card : ℝ) ^ 3 := by exact_mod_cast hSh
    exact hSh'.trans h4B3
  have hA2dense : (η / 2) * (T.card : ℝ) ^ 2 ≤ (A₂.card : ℝ) := by
    have hcs : (A_all.card : ℝ) ≤ (A_hit.card : ℝ) + (A_sh.card : ℝ) + (A₂.card : ℝ) := by
      exact_mod_cast hcard_split
    linarith only [hA_all_card, hHit_real, hSh_real, hcs]
  -- Step 6: Apply H2 to A₂ on T ⊆ V(G) to obtain a contradiction.
  have hA2lt : (A₂.card : ℝ) < (η / 2) * (T.card : ℝ) ^ 2 := by
    refine hH2 T B ((le_max_left N₂ _).trans hT_ge_MT) hTcap hBT hBsize G hGne hGsq hG4 hGd hGnl
      (fun p hp => (Finset.mem_filter.mp (hTS' hp)).2) A₂ ?_
    intro L hL
    obtain ⟨hL1, hnotsh⟩ := Finset.mem_sdiff.mp hL
    obtain ⟨hLall, hdisjB⟩ := Finset.mem_filter.mp hL1
    have hL4 : L ∈ linesWithPointsFor 4 (T : Set ℝ²) := (hA_all_mem L).mp hLall
    refine ⟨hL4, hdisjB, ?_⟩
    have h4tb : ((T \ B).filter (fun p => p ∈ L)).card = 4 := by
      have heq : (T \ B).filter (fun p => p ∈ L) = T.filter (fun p => p ∈ L) := by
        ext p
        simp only [Finset.mem_filter, Finset.mem_sdiff]
        exact ⟨fun ⟨⟨hpT, _⟩, hpL⟩ => ⟨hpT, hpL⟩,
          fun ⟨hpT, hpL⟩ => ⟨⟨hpT, fun hpB => hdisjB p hpB hpL⟩, hpL⟩⟩
      rw [heq]
      exact OMA.R_Erdos101_erdos_101_R1.four_points hL4
    obtain ⟨p₁, hp₁, p₂, hp₂, p₃, hp₃, p₄, hp₄, hcard4, h12, h13, h14, h23, h24, h34⟩ :=
      exists_four_distinct h4tb
    obtain ⟨hp₁TB, hp₁L⟩ := Finset.mem_filter.mp hp₁
    obtain ⟨hp₂TB, hp₂L⟩ := Finset.mem_filter.mp hp₂
    obtain ⟨hp₃TB, hp₃L⟩ := Finset.mem_filter.mp hp₃
    obtain ⟨hp₄TB, hp₄L⟩ := Finset.mem_filter.mp hp₄
    obtain ⟨ha1, hb1, hc1, hd1, hab1, hcd1, hln1, h1m1, h1m2⟩ := hanc_spec p₁ hp₁TB
    obtain ⟨ha2, hb2, hc2, hd2, hab2, hcd2, hln2, h2m1, h2m2⟩ := hanc_spec p₂ hp₂TB
    obtain ⟨ha3, hb3, hc3, hd3, hab3, hcd3, hln3, h3m1, h3m2⟩ := hanc_spec p₃ hp₃TB
    obtain ⟨ha4, hb4, hc4, hd4, hab4, hcd4, hln4, h4m1, h4m2⟩ := hanc_spec p₄ hp₄TB
    have hpair_disj : ∀ p ∈ T \ B, ∀ q ∈ T \ B, p ≠ q → p ∈ L → q ∈ L →
        Disjoint ({(anc p).1, (anc p).2.1, (anc p).2.2.1, (anc p).2.2.2} : Finset ℝ²)
          ({(anc q).1, (anc q).2.1, (anc q).2.2.1, (anc q).2.2.2} : Finset ℝ²) := by
      intro p hp q hq hpq hpL hqL
      by_contra hnd
      exact hnotsh (Finset.mem_filter.mpr ⟨hL1, p, hp, q, hq, hpq, hpL, hqL, hnd⟩)
    refine ⟨p₁, hp₁TB, p₂, hp₂TB, p₃, hp₃TB, p₄, hp₄TB, hcard4, hp₁L, hp₂L, hp₃L, hp₄L,
      (anc p₁).1, (anc p₁).2.1, (anc p₁).2.2.1, (anc p₁).2.2.2,
      (anc p₂).1, (anc p₂).2.1, (anc p₂).2.2.1, (anc p₂).2.2.2,
      (anc p₃).1, (anc p₃).2.1, (anc p₃).2.2.1, (anc p₃).2.2.2,
      (anc p₄).1, (anc p₄).2.1, (anc p₄).2.2.1, (anc p₄).2.2.2, ?_, ?_,
      hln1, h1m1, h1m2, hln2, h2m1, h2m2, hln3, h3m1, h3m2, hln4, h4m1, h4m2⟩
    · intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
        rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> assumption
    · exact card_sixteen_union
        (four_anchors_distinct (Finset.mem_sdiff.mp hp₁TB).2 ha1 hb1 hc1 hd1 hab1 hcd1 hln1 h1m1 h1m2)
        (four_anchors_distinct (Finset.mem_sdiff.mp hp₂TB).2 ha2 hb2 hc2 hd2 hab2 hcd2 hln2 h2m1 h2m2)
        (four_anchors_distinct (Finset.mem_sdiff.mp hp₃TB).2 ha3 hb3 hc3 hd3 hab3 hcd3 hln3 h3m1 h3m2)
        (four_anchors_distinct (Finset.mem_sdiff.mp hp₄TB).2 ha4 hb4 hc4 hd4 hab4 hcd4 hln4 h4m1 h4m2)
        (hpair_disj p₁ hp₁TB p₂ hp₂TB h12 hp₁L hp₂L)
        (hpair_disj p₁ hp₁TB p₃ hp₃TB h13 hp₁L hp₃L)
        (hpair_disj p₁ hp₁TB p₄ hp₄TB h14 hp₁L hp₄L)
        (hpair_disj p₂ hp₂TB p₃ hp₃TB h23 hp₂L hp₃L)
        (hpair_disj p₂ hp₂TB p₄ hp₄TB h24 hp₂L hp₄L)
        (hpair_disj p₃ hp₃TB p₄ hp₄TB h34 hp₃L hp₄L)
  linarith only [hA2dense, hA2lt]

end OMA.R_Erdos101_erdos_101_R1_H2_R4
