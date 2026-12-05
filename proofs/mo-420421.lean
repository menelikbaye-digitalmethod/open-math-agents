import OMAStatements.S_mo_420421

/-!
Proof of MathOverflow 420421: for every finite field extension `K / F` and any map
`σ : Kˣ → Kˣ`, `dim_F span_F {(k * σ k, σ k) | k ∈ Kˣ} ≥ dim_F K`.

Notice the statement holds without using the Galois, abelian, or simple hypotheses:
* If `F` is finite of cardinality `q`, then `(k, c) ↦ c • (k * σ k, σ k)` injects
  `Kˣ × Fˣ` into `V \ {0}`, yielding `(q^d - 1) * (q - 1) ≤ q^r - 1`, impossible for `r < d`.
* If `F` is infinite and `1 ≤ r < d`, express `V` in an `F`-basis `(w_j, v_j)_{j < r}` and
  consider the left-multiplication matrix `M(T)` of `∑ T_j v_j` over `MvPolynomial (Fin r) F`.
  Its determinant `Q(T)` and vector `P(T) = M(T).adjugate *ᵥ W(T)` have total degree `≤ d` and
  satisfy `Q(c) • coords(k) = P(c)` whenever `(k * σ k, σ k)` has `V`-coordinates `c`.
  For `N = (2 * d)^(2 * d)` and `M = d * N`, comparing dimensions `(N + 1)^d > (d * M + 1)^r`
  yields a nonzero `R ∈ MvPolynomial (Fin d) F` whose cleared-denominator substitution into
  `(P/Q)` vanishes identically in `MvPolynomial (Fin r) F`. Hence `X 0 * R ≠ 0` vanishes on
  all of `F^d`, contradicting `MvPolynomial.funext`.
-/

namespace OMAMO420421Helpers

lemma totalDegree_det_le {r d : ℕ} {F : Type} [Field F]
    (A : Matrix (Fin d) (Fin d) (MvPolynomial (Fin r) F))
    (k : Fin d → Fin d → ℕ)
    (hk : ∀ i j, (A i j).totalDegree ≤ k i j)
    (B : ℕ) (hB : ∀ σ : Equiv.Perm (Fin d), ∑ i : Fin d, k (σ i) i ≤ B) :
    A.det.totalDegree ≤ B := by
  rw [Matrix.det_apply']
  refine (MvPolynomial.totalDegree_finsetSum _ _).trans ?_
  rw [Finset.sup_le_iff]
  intro σ _
  have hcast : ((Equiv.Perm.sign σ : ℤ) : MvPolynomial (Fin r) F) =
      MvPolynomial.C ((Equiv.Perm.sign σ : ℤ) : F) :=
    (map_intCast (MvPolynomial.C : F →+* MvPolynomial (Fin r) F) _).symm
  rw [hcast]
  refine (MvPolynomial.totalDegree_mul _ _).trans ?_
  rw [MvPolynomial.totalDegree_C, zero_add]
  refine (MvPolynomial.totalDegree_finsetProd _ _).trans ?_
  exact (Finset.sum_le_sum fun i _ => hk (σ i) i).trans (hB σ)

lemma degree_ineq (d r : ℕ) (hd : 2 ≤ d) (hr : r < d) :
    (d * (d * (2 * d) ^ (2 * d)) + 1) ^ r < ((2 * d) ^ (2 * d) + 1) ^ d := by
  set N := (2 * d) ^ (2 * d)
  set M := d * N
  have h4 : 4 ≤ 2 * d := by omega
  have hN1 : 1 ≤ N := Nat.one_le_pow _ _ (by omega)
  have hbase : d * M + 1 ≤ (2 * d) ^ (2 * d + 2) := by
    have h1 : d * M + 1 = d ^ 2 * N + 1 := by simp only [M]; ring
    have h2 : d ^ 2 * N + 1 ≤ (d ^ 2 + 1) * N := by nlinarith
    have h3 : d ^ 2 + 1 ≤ (2 * d) ^ 2 := by nlinarith
    have h4' : (d ^ 2 + 1) * N ≤ (2 * d) ^ 2 * N := Nat.mul_le_mul_right N h3
    have h5 : (2 * d) ^ 2 * N = (2 * d) ^ (2 * d + 2) := by
      simp only [N, ← pow_add, add_comm 2 (2 * d)]
    omega
  have hr_le : r ≤ d - 1 := by omega
  have hpow1 : (d * M + 1) ^ r ≤ ((2 * d) ^ (2 * d + 2)) ^ r :=
    Nat.pow_le_pow_left hbase r
  have hpow2 : ((2 * d) ^ (2 * d + 2)) ^ r ≤ ((2 * d) ^ (2 * d + 2)) ^ (d - 1) :=
    Nat.pow_le_pow_right (Nat.one_le_pow _ _ (by omega)) hr_le
  have hpow3 : ((2 * d) ^ (2 * d + 2)) ^ (d - 1) = (2 * d) ^ ((2 * d + 2) * (d - 1)) := by
    rw [← pow_mul]
  have hexp : (2 * d + 2) * (d - 1) < (2 * d) * d := by
    zify [show 1 ≤ d by omega]
    nlinarith
  have hpow4 : (2 * d) ^ ((2 * d + 2) * (d - 1)) < (2 * d) ^ ((2 * d) * d) :=
    Nat.pow_lt_pow_right (by omega) hexp
  have hpow5 : (2 * d) ^ ((2 * d) * d) = N ^ d := by
    simp only [N, ← pow_mul]
  have hpow6 : N ^ d < (N + 1) ^ d :=
    Nat.pow_lt_pow_left (by omega) (by omega)
  omega

lemma coeff_lin_comb_monomial {F : Type} [Field F] {d N : ℕ}
    (c : (Fin d → Fin (N + 1)) → F) (e₀ : Fin d → Fin (N + 1)) :
    (∑ e : Fin d → Fin (N + 1),
      MvPolynomial.monomial (Finsupp.equivFunOnFinite.symm fun i => (e i : ℕ)) (c e)).coeff
        (Finsupp.equivFunOnFinite.symm fun i => (e₀ i : ℕ)) = c e₀ := by
  rw [MvPolynomial.coeff_sum]
  rw [Finset.sum_eq_single e₀]
  · simp [MvPolynomial.coeff_monomial]
  · intro e _ hne
    rw [MvPolynomial.coeff_monomial, if_neg]
    intro heq
    apply hne
    ext i
    exact congrArg (fun f : Fin d →₀ ℕ => f i) heq
  · intro h; exact absurd (Finset.mem_univ e₀) h

end OMAMO420421Helpers

open OMAMO420421Helpers in
theorem OMA.solution : type_of% @OMA.S_mo_420421.main := by
  intro F K _ _ _ _ _ _ _ _ σ
  by_contra hlt
  push Not at hlt
  set V : Submodule F (K × K) :=
    Submodule.span F (Set.range fun k : Kˣ => (((k * σ k : Kˣ) : K), (σ k : K)))
  set d := Module.finrank F K
  set r := Module.finrank F V
  have hr_pos : 1 ≤ r := by
    by_contra hr0
    have hr_eq : r = 0 := by omega
    have hV_bot : V = ⊥ := (Submodule.finrank_eq_zero).mp hr_eq
    have hmem : (((1 * σ 1 : Kˣ) : K), (σ 1 : K)) ∈ V :=
      Submodule.subset_span ⟨1, rfl⟩
    rw [hV_bot, Submodule.mem_bot] at hmem
    have h2 : (σ 1 : K) = 0 := congrArg Prod.snd hmem
    exact (σ 1).ne_zero h2
  have hd2 : 2 ≤ d := by omega
  by_cases hfin : Finite F
  · classical
    have : Finite F := hfin
    have : Finite K := Module.finite_of_finite F
    let : Fintype F := Fintype.ofFinite F
    let : Fintype K := Fintype.ofFinite K
    let : Fintype V := Fintype.ofFinite V
    let q := Fintype.card F
    have hq2 : 2 ≤ q := Fintype.one_lt_card
    have hcardK : Fintype.card K = q ^ d := by
      have b := Module.finBasis F K
      rw [Fintype.card_congr b.equivFun.toEquiv, Fintype.card_fun, Fintype.card_fin]
    have hcardV : Fintype.card V = q ^ r := by
      have bV := Module.finBasis F V
      rw [Fintype.card_congr bV.equivFun.toEquiv, Fintype.card_fun, Fintype.card_fin]
    let g : Kˣ × Fˣ → {v : V // v ≠ 0} := fun ⟨k, c⟩ =>
      ⟨c.1 • ⟨(((k * σ k : Kˣ) : K), (σ k : K)), Submodule.subset_span ⟨k, rfl⟩⟩, by
        intro h0
        have h2 : c.1 • (σ k : K) = 0 := congrArg (fun x : V => (x.1).2) h0
        rw [Algebra.smul_def, mul_eq_zero] at h2
        rcases h2 with hc0 | hsk0
        · exact c.ne_zero ((algebraMap F K).injective (by simp at hc0))
        · exact (σ k).ne_zero hsk0⟩
    have hg_inj : Function.Injective g := by
      rintro ⟨k₁, c₁⟩ ⟨k₂, c₂⟩ hge
      have hv : c₁.1 • (((k₁ * σ k₁ : Kˣ) : K), (σ k₁ : K)) =
          c₂.1 • (((k₂ * σ k₂ : Kˣ) : K), (σ k₂ : K)) :=
        congrArg (fun x : {v : V // v ≠ 0} => x.1.1) hge
      have hfst : c₁.1 • ((k₁ : K) * (σ k₁ : K)) = c₂.1 • ((k₂ : K) * (σ k₂ : K)) := by
        simpa using congrArg Prod.fst hv
      have hsnd : c₁.1 • (σ k₁ : K) = c₂.1 • (σ k₂ : K) := by
        simpa using congrArg Prod.snd hv
      have hne : c₂.1 • (σ k₂ : K) ≠ 0 := by
        rw [Algebra.smul_def]
        exact mul_ne_zero (fun h => c₂.ne_zero ((algebraMap F K).injective (by simp at h)))
          (σ k₂).ne_zero
      have hk_eq_val : (k₁ : K) = (k₂ : K) := by
        have h1 : (k₁ : K) * (c₁.1 • (σ k₁ : K)) = (k₂ : K) * (c₂.1 • (σ k₂ : K)) := by
          simpa [smul_mul_assoc, mul_left_comm] using hfst
        rw [hsnd] at h1
        exact mul_right_cancel₀ hne h1
      have hk_eq : k₁ = k₂ := Units.ext hk_eq_val
      subst hk_eq
      have hc_eq_val : (algebraMap F K c₁.1) = (algebraMap F K c₂.1) := by
        rw [Algebra.smul_def, Algebra.smul_def] at hsnd
        exact mul_right_cancel₀ (σ k₁).ne_zero hsnd
      have hc_eq : c₁ = c₂ := Units.ext ((algebraMap F K).injective hc_eq_val)
      exact Prod.ext rfl hc_eq
    have hcard_le : Fintype.card (Kˣ × Fˣ) ≤ Fintype.card {v : V // v ≠ 0} :=
      Fintype.card_le_of_injective g hg_inj
    have hcard_zero : Fintype.card {v : V // v = 0} = 1 :=
      Fintype.card_eq_one_iff.mpr ⟨⟨0, rfl⟩, fun ⟨v, hv⟩ => Subtype.ext hv⟩
    have hcard_Vne : Fintype.card {v : V // v ≠ 0} = q ^ r - 1 := by
      rw [Fintype.card_subtype_compl, hcardV, hcard_zero]
    rw [Fintype.card_prod, Fintype.card_units, Fintype.card_units, hcardK, hcard_Vne] at hcard_le
    change (q ^ d - 1) * (q - 1) ≤ q ^ r - 1 at hcard_le
    have hpow_lt : q ^ r < q ^ d := Nat.pow_lt_pow_right hq2 hlt
    have hpow_pos : 1 ≤ q ^ r := Nat.one_le_pow _ _ (by omega)
    have h1 : 1 ≤ q - 1 := by omega
    have h2 : q ^ d - 1 ≤ (q ^ d - 1) * (q - 1) := Nat.le_mul_of_pos_right _ h1
    have h3 : q ^ d - 1 ≤ q ^ r - 1 := Nat.le_trans h2 hcard_le
    omega
  · have : Infinite F := not_finite_iff_infinite.mp hfin
    let b : Module.Basis (Fin d) F K := Module.finBasis F K
    let bV : Module.Basis (Fin r) F V := Module.finBasis F V
    let w : Fin r → K := fun j => (bV j).1.1
    let v : Fin r → K := fun j => (bV j).1.2
    let A : Fin r → Matrix (Fin d) (Fin d) F :=
      fun j => LinearMap.toMatrix b b (LinearMap.mulLeft F (v j))
    let Mmat : Matrix (Fin d) (Fin d) (MvPolynomial (Fin r) F) :=
      Matrix.of fun i l => ∑ j : Fin r, MvPolynomial.C (A j i l) * MvPolynomial.X j
    let Wvec : Fin d → MvPolynomial (Fin r) F :=
      fun i => ∑ j : Fin r, MvPolynomial.C (b.repr (w j) i) * MvPolynomial.X j
    let Q : MvPolynomial (Fin r) F := Mmat.det
    let P : Fin d → MvPolynomial (Fin r) F := Mmat.adjugate.mulVec Wvec
    have hM_deg : ∀ i l, (Mmat i l).totalDegree ≤ 1 := fun i l => by
      change (∑ j : Fin r, MvPolynomial.C (A j i l) * MvPolynomial.X j).totalDegree ≤ 1
      refine (MvPolynomial.totalDegree_finsetSum _ _).trans ?_
      rw [Finset.sup_le_iff]
      intro j _
      refine (MvPolynomial.totalDegree_mul _ _).trans ?_
      rw [MvPolynomial.totalDegree_C, zero_add]
      exact (MvPolynomial.totalDegree_X j).le
    have hW_deg : ∀ i, (Wvec i).totalDegree ≤ 1 := fun i => by
      refine (MvPolynomial.totalDegree_finsetSum _ _).trans ?_
      rw [Finset.sup_le_iff]
      intro j _
      refine (MvPolynomial.totalDegree_mul _ _).trans ?_
      rw [MvPolynomial.totalDegree_C, zero_add]
      exact (MvPolynomial.totalDegree_X j).le
    have hQ_deg : Q.totalDegree ≤ d := by
      refine totalDegree_det_le Mmat (fun _ _ => 1) (fun i l => hM_deg i l) d (fun _ => by simp)
    have hAdj_deg : ∀ i l, (Mmat.adjugate i l).totalDegree ≤ d - 1 := fun i l => by
      rw [Matrix.adjugate_apply]
      refine totalDegree_det_le (Mmat.updateRow l (Pi.single i 1))
        (fun a b => if a = l then 0 else 1) ?_ (d - 1) ?_
      · intro a b'
        by_cases hal : a = l
        · subst hal
          simp only [Matrix.updateRow_self, ↓reduceIte]
          by_cases hbi : b' = i
          · subst hbi; simp
          · simp [hbi]
        · simp only [hal, ↓reduceIte, Matrix.updateRow_ne hal]
          exact hM_deg a b'
      · intro σ'
        have hex : ∃ a : Fin d, σ' a = l := ⟨σ'⁻¹ l, by simp⟩
        obtain ⟨a₀, ha₀⟩ := hex
        have hsum : (∑ x : Fin d, if σ' x = l then 0 else 1) =
            ∑ x ∈ Finset.univ.erase a₀, (1 : ℕ) := by
          rw [← Finset.add_sum_erase Finset.univ (fun x => if σ' x = l then 0 else 1)
              (Finset.mem_univ a₀)]
          simp only [ha₀, ↓reduceIte, zero_add]
          refine Finset.sum_congr rfl fun x hx => ?_
          have hne : x ≠ a₀ := (Finset.mem_erase.mp hx).1
          have hne' : σ' x ≠ l := fun h => hne (σ'.injective (h.trans ha₀.symm))
          simp [hne']
        rw [hsum, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ a₀),
            Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one]
    have hP_deg : ∀ i, (P i).totalDegree ≤ d := fun i => by
      change (∑ l : Fin d, Mmat.adjugate i l * Wvec l).totalDegree ≤ d
      refine (MvPolynomial.totalDegree_finsetSum _ _).trans ?_
      rw [Finset.sup_le_iff]
      intro l _
      refine (MvPolynomial.totalDegree_mul _ _).trans ?_
      have h1 := hAdj_deg i l
      have h2 := hW_deg l
      omega
    set N := (2 * d) ^ (2 * d)
    set M := d * N
    let domPoly (e : Fin d → Fin (N + 1)) : MvPolynomial (Fin r) F :=
      Q ^ (M - ∑ i : Fin d, (e i : ℕ)) * ∏ i : Fin d, (P i) ^ (e i : ℕ)
    have hdom_deg : ∀ e : Fin d → Fin (N + 1), (domPoly e).totalDegree ≤ d * M := fun e => by
      have hsum_le : ∑ i : Fin d, (e i : ℕ) ≤ M := by
        calc ∑ i : Fin d, (e i : ℕ) ≤ ∑ _i : Fin d, N := Finset.sum_le_sum fun i _ => by omega
          _ = d * N := by simp
      refine (MvPolynomial.totalDegree_mul _ _).trans ?_
      have hqpow : (Q ^ (M - ∑ i : Fin d, (e i : ℕ))).totalDegree ≤
          (M - ∑ i : Fin d, (e i : ℕ)) * d :=
        (MvPolynomial.totalDegree_pow Q _).trans (Nat.mul_le_mul_left _ hQ_deg)
      have hppow : (∏ i : Fin d, (P i) ^ (e i : ℕ)).totalDegree ≤
          (∑ i : Fin d, (e i : ℕ)) * d := by
        refine (MvPolynomial.totalDegree_finsetProd _ _).trans ?_
        calc ∑ i : Fin d, ((P i) ^ (e i : ℕ)).totalDegree
            ≤ ∑ i : Fin d, (e i : ℕ) * (P i).totalDegree :=
              Finset.sum_le_sum fun i _ => MvPolynomial.totalDegree_pow _ _
          _ ≤ ∑ i : Fin d, (e i : ℕ) * d :=
              Finset.sum_le_sum fun i _ => Nat.mul_le_mul_left _ (hP_deg i)
          _ = (∑ i : Fin d, (e i : ℕ)) * d := (Finset.sum_mul _ _ _).symm
      calc (Q ^ (M - ∑ i : Fin d, (e i : ℕ))).totalDegree +
            (∏ i : Fin d, (P i) ^ (e i : ℕ)).totalDegree
          ≤ (M - ∑ i : Fin d, (e i : ℕ)) * d + (∑ i : Fin d, (e i : ℕ)) * d :=
            Nat.add_le_add hqpow hppow
        _ = ((M - ∑ i : Fin d, (e i : ℕ)) + ∑ i : Fin d, (e i : ℕ)) * d := (Nat.add_mul _ _ _).symm
        _ = M * d := by rw [Nat.sub_add_cancel hsum_le]
        _ = d * M := mul_comm M d
    let evalComb : ((Fin d → Fin (N + 1)) → F) →ₗ[F] MvPolynomial (Fin r) F :=
      { toFun := fun c_vec => ∑ e : Fin d → Fin (N + 1), c_vec e • domPoly e
        map_add' := fun a b' => by simp [add_smul, Finset.sum_add_distrib]
        map_smul' := fun s a => by simp [Finset.smul_sum, smul_smul] }
    let Φ : ((Fin d → Fin (N + 1)) → F) →ₗ[F] ((Fin r → Fin (d * M + 1)) → F) :=
      { toFun := fun c_vec a =>
          (evalComb c_vec).coeff (Finsupp.equivFunOnFinite.symm fun j => (a j : ℕ))
        map_add' := fun a b' => by ext x; simp [map_add]
        map_smul' := fun s a => by ext x; simp [map_smul] }
    have hfinrank_lt :
        Module.finrank F ((Fin r → Fin (d * M + 1)) → F) <
        Module.finrank F ((Fin d → Fin (N + 1)) → F) := by
      rw [Module.finrank_pi, Module.finrank_pi, Fintype.card_fun, Fintype.card_fun,
          Fintype.card_fin, Fintype.card_fin, Fintype.card_fin, Fintype.card_fin]
      exact degree_ineq d r hd2 hlt
    have hker : Φ.ker ≠ ⊥ := LinearMap.ker_ne_bot_of_finrank_lt hfinrank_lt
    obtain ⟨c_vec, hc_mem, hc_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hker
    have hΦ0 : Φ c_vec = 0 := LinearMap.mem_ker.mp hc_mem
    have hG_deg : (evalComb c_vec).totalDegree ≤ d * M := by
      refine (MvPolynomial.totalDegree_finsetSum _ _).trans ?_
      rw [Finset.sup_le_iff]
      intro e _
      exact (MvPolynomial.totalDegree_smul_le _ _).trans (hdom_deg e)
    have hG_zero : evalComb c_vec = 0 := by
      ext m
      by_cases hm : m ∈ (evalComb c_vec).support
      · have hle : ∀ j : Fin r, m j < d * M + 1 := fun j => by
          have hj_le : m j ≤ m.sum fun _ e => e := by
            have h1 := Finsupp.single_le_sum (f := m) (g := fun _ (e : ℕ) => e)
              (fun _ _ => Nat.zero_le _) j
            simpa using h1
          have htot := MvPolynomial.le_totalDegree hm
          omega
        let a : Fin r → Fin (d * M + 1) := fun j => ⟨m j, hle j⟩
        have hm_eq : m = Finsupp.equivFunOnFinite.symm fun j => (a j : ℕ) := by
          ext j; simp [a, Finsupp.equivFunOnFinite]
        rw [hm_eq]
        exact congrFun hΦ0 a
      · rw [MvPolynomial.notMem_support_iff.mp hm, MvPolynomial.coeff_zero]
    let R : MvPolynomial (Fin d) F :=
      ∑ e : Fin d → Fin (N + 1),
        MvPolynomial.monomial (Finsupp.equivFunOnFinite.symm fun i => (e i : ℕ)) (c_vec e)
    have hR_ne : R ≠ 0 := by
      have hex : ∃ e₀ : Fin d → Fin (N + 1), c_vec e₀ ≠ 0 := by
        by_contra hall
        push Not at hall
        exact hc_ne (funext hall)
      obtain ⟨e₀, he₀⟩ := hex
      intro hR0
      have h1 := congrArg (MvPolynomial.coeff (Finsupp.equivFunOnFinite.symm fun i => (e₀ i : ℕ))) hR0
      rw [coeff_lin_comb_monomial, MvPolynomial.coeff_zero] at h1
      exact he₀ h1
    have hR_eval : ∀ k : Kˣ, R.eval (fun i => b.repr (k : K) i) = 0 := by
      intro k
      have hk_mem : (((k * σ k : Kˣ) : K), (σ k : K)) ∈ V := Submodule.subset_span ⟨k, rfl⟩
      let vk : V := ⟨(((k * σ k : Kˣ) : K), (σ k : K)), hk_mem⟩
      let c : Fin r → F := fun j => bV.repr vk j
      have hvk_sum : ∑ j : Fin r, c j • bV j = vk := bV.sum_repr vk
      have hW_sum : ∑ j : Fin r, c j • w j = (k : K) * (σ k : K) := by
        have h1 := congrArg (fun x : V => x.1.1) hvk_sum
        simp only [AddSubmonoidClass.coe_finsetSum, SetLike.val_smul, Prod.fst_sum,
                   Prod.smul_fst, vk] at h1
        exact h1
      have hL_sum : ∑ j : Fin r, c j • v j = (σ k : K) := by
        have h1 := congrArg (fun x : V => x.1.2) hvk_sum
        simp only [AddSubmonoidClass.coe_finsetSum, SetLike.val_smul, Prod.snd_sum,
                   Prod.smul_snd, vk] at h1
        exact h1
      let ev : MvPolynomial (Fin r) F →+* F := MvPolynomial.eval c
      have hM_ev : Mmat.map ev = LinearMap.toMatrix b b (LinearMap.mulLeft F (σ k : K)) := by
        ext i l
        simp only [Matrix.map_apply, Mmat, Matrix.of_apply, map_sum, map_mul, MvPolynomial.eval_C,
                   MvPolynomial.eval_X, ev, A]
        have hL_mul : LinearMap.mulLeft F (σ k : K) =
            ∑ j : Fin r, c j • LinearMap.mulLeft F (v j) := by
          ext x
          simp only [LinearMap.mulLeft_apply, LinearMap.coe_sum, LinearMap.coe_smul,
                     Finset.sum_apply, Pi.smul_apply]
          rw [← hL_sum, Finset.sum_mul]
          exact Finset.sum_congr rfl fun j _ => smul_mul_assoc (c j) (v j) x
        rw [hL_mul, map_sum]
        simp only [map_smul, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
        exact Finset.sum_congr rfl fun j _ => mul_comm _ _
      have hQ_ne : ev Q ≠ 0 := by
        have hdet : ev Q = (LinearMap.toMatrix b b (LinearMap.mulLeft F (σ k : K))).det := by
          rw [← hM_ev]; exact RingHom.map_det ev Mmat
        let Binv := LinearMap.toMatrix b b (LinearMap.mulLeft F (((σ k)⁻¹ : Kˣ) : K))
        have hmul : LinearMap.toMatrix b b (LinearMap.mulLeft F (σ k : K)) * Binv = 1 := by
          rw [← LinearMap.toMatrix_mul]
          have hid : LinearMap.mulLeft F (σ k : K) * LinearMap.mulLeft F (((σ k)⁻¹ : Kˣ) : K) = 1 := by
            ext x
            change (σ k : K) * ((((σ k)⁻¹ : Kˣ) : K) * x) = x
            rw [← mul_assoc, ← Units.val_mul, mul_inv_cancel, Units.val_one, one_mul]
          rw [hid, LinearMap.toMatrix_one]
        have hdet1 : ev Q * Binv.det = 1 := by
          rw [hdet, ← Matrix.det_mul, hmul, Matrix.det_one]
        intro hq0
        rw [hq0, zero_mul] at hdet1
        exact zero_ne_one hdet1
      have hW_ev : (fun i => ev (Wvec i)) = fun i => b.repr ((k : K) * (σ k : K)) i := by
        ext i
        simp only [Wvec, map_sum, map_mul, MvPolynomial.eval_C, MvPolynomial.eval_X, ev]
        rw [← hW_sum, map_sum]
        simp only [map_smul, Finsupp.coe_finsetSum, Finsupp.coe_smul, Finset.sum_apply,
                   Pi.smul_apply, smul_eq_mul]
        exact Finset.sum_congr rfl fun j _ => mul_comm _ _
      have hmul_rel : (Mmat.map ev).mulVec (fun i => b.repr (k : K) i) = fun i => ev (Wvec i) := by
        rw [hM_ev, hW_ev]
        ext i
        have := LinearMap.toMatrix_mulVec_repr b b (LinearMap.mulLeft F (σ k : K)) (k : K)
        have hcomm : (σ k : K) * (k : K) = (k : K) * (σ k : K) := mul_comm _ _
        simpa [LinearMap.mulLeft_apply, hcomm] using congrFun this i
      have hP_ev : ∀ i, ev (P i) = ev Q * b.repr (k : K) i := by
        intro i
        have h1 : ev (P i) = (Mmat.map ev).adjugate.mulVec (fun j => ev (Wvec j)) i := by
          simp only [P, RingHom.map_mulVec]
          rw [← RingHom.mapMatrix_apply, RingHom.map_adjugate, RingHom.mapMatrix_apply]
          rfl
        rw [h1, ← hmul_rel, Matrix.mulVec_mulVec, Matrix.adjugate_mul]
        have hdet : (Mmat.map ev).det = ev Q := (RingHom.map_det ev Mmat).symm
        rw [hdet, Matrix.smul_mulVec, Matrix.one_mulVec, Pi.smul_apply, smul_eq_mul]
      have h0 : ev (evalComb c_vec) = 0 := by rw [hG_zero, map_zero]
      have hpow_eval : ev (evalComb c_vec) =
          ev Q ^ M * R.eval (fun i => b.repr (k : K) i) := by
        have halg : ∀ a : F, ev (algebraMap F (MvPolynomial (Fin r) F) a) = a :=
          fun a => MvPolynomial.eval_C a
        simp only [evalComb, LinearMap.coe_mk, AddHom.coe_mk, map_sum, Algebra.smul_def, map_mul,
                   halg, domPoly, map_pow, map_prod, hP_ev, mul_pow, Finset.prod_mul_distrib,
                   Finset.prod_pow_eq_pow_sum]
        have hR_ev : R.eval (fun i => b.repr (k : K) i) =
            ∑ e : Fin d → Fin (N + 1), c_vec e * ∏ i : Fin d, (b.repr (k : K) i) ^ (e i : ℕ) := by
          simp only [R, map_sum, MvPolynomial.eval_monomial]
          refine Finset.sum_congr rfl fun e _ => ?_
          congr 1
          rw [Finsupp.prod_fintype _ _ (fun _ => pow_zero _)]
          rfl
        rw [hR_ev, Finset.mul_sum]
        refine Finset.sum_congr rfl fun e _ => ?_
        have hsum_le : ∑ i : Fin d, (e i : ℕ) ≤ M := by
          calc ∑ i : Fin d, (e i : ℕ) ≤ ∑ _i : Fin d, N := Finset.sum_le_sum fun i _ => by omega
            _ = d * N := by simp
        have hqpow : ev Q ^ (M - ∑ i : Fin d, (e i : ℕ)) * ev Q ^ (∑ i : Fin d, (e i : ℕ)) =
            ev Q ^ M := by
          rw [← pow_add, Nat.sub_add_cancel hsum_le]
        calc c_vec e * (ev Q ^ (M - ∑ i : Fin d, (e i : ℕ)) *
                (ev Q ^ (∑ i : Fin d, (e i : ℕ)) * ∏ i : Fin d, (b.repr (k : K) i) ^ (e i : ℕ)))
            = (ev Q ^ (M - ∑ i : Fin d, (e i : ℕ)) * ev Q ^ (∑ i : Fin d, (e i : ℕ))) *
                (c_vec e * ∏ i : Fin d, (b.repr (k : K) i) ^ (e i : ℕ)) := by ring
          _ = ev Q ^ M * (c_vec e * ∏ i : Fin d, (b.repr (k : K) i) ^ (e i : ℕ)) := by rw [hqpow]
      rw [hpow_eval, mul_eq_zero] at h0
      rcases h0 with hq0 | hR0
      · exact absurd hq0 (pow_ne_zero M hQ_ne)
      · exact hR0
    let idx0 : Fin d := ⟨0, by omega⟩
    let S : MvPolynomial (Fin d) F := MvPolynomial.X idx0 * R
    have hS_ne : S ≠ 0 := mul_ne_zero (MvPolynomial.X_ne_zero idx0) hR_ne
    have hS_zero_all : ∀ t : Fin d → F, S.eval t = 0 := fun t => by
      by_cases ht0 : t = 0
      · subst ht0; simp [S]
      · let x₀ : K := b.equivFun.symm t
        have hx₀_ne : x₀ ≠ 0 := by
          intro h0
          apply ht0
          have : b.equivFun x₀ = 0 := by rw [h0, map_zero]
          exact (b.equivFun.apply_symm_apply t).symm.trans this
        let k : Kˣ := Units.mk0 x₀ hx₀_ne
        have hk_repr : (fun i => b.repr (k : K) i) = t := by
          ext i
          have h1 : b.repr (k : K) i = b.equivFun x₀ i := rfl
          rw [h1]
          exact congrFun (b.equivFun.apply_symm_apply t) i
        have hR0 := hR_eval k
        rw [hk_repr] at hR0
        simp [S, hR0]
    have hS_eq0 : S = 0 := MvPolynomial.funext fun t => by simpa using hS_zero_all t
    exact hS_ne hS_eq0
