import OMAReductions.R_Erdos82_erdos_82_R1

-- Credit: @Oceanswave
/-! Dyadic-scale monotonicity and regular induced vertex-subset bridge (`Erdos82.erdos_82.R1.H1`). -/

open Filter SimpleGraph
open scoped Classical

theorem OMA.solution : OMA.R_Erdos82_erdos_82_R1.H1 := by
  intro h2
  rw [Filter.tendsto_atTop_atTop]
  intro A
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  let M : ℕ := ⌈max A 0 * (2 * Real.log 2)⌉₊ + 1
  obtain ⟨K0, hK0⟩ := eventually_atTop.mp (h2 M)
  let K : ℕ := max K0 1
  refine ⟨2 ^ K, fun n hn => ?_⟩
  let k : ℕ := Nat.log 2 n
  have hKk : K ≤ k := Nat.le_log_of_pow_le (by decide : 1 < 2) hn
  have hk1 : 1 ≤ k := le_trans (le_max_right K0 1) hKk
  have hkK0 : K0 ≤ k := le_trans (le_max_left K0 1) hKk
  have hn_pos : 0 < n := lt_of_lt_of_le (pow_pos (by decide : 0 < 2) K) hn
  have h2k_le : 2 ^ k ≤ n := Nat.pow_log_le_self 2 (by omega)
  have hn_lt : n < 2 ^ (k + 1) := Nat.lt_pow_succ_log_self (by decide : 1 < 2) n
  have hMk_le : M * k ≤ Erdos82.F n := by
    unfold Erdos82.F
    have hbdd : BddAbove {r : ℕ | ∀ G : SimpleGraph (Fin n),
        ∃ S : Subgraph G, Erdos82.IsRegularInduced S ∧ r ≤ S.verts.ncard} := by
      refine ⟨n, fun r hr => ?_⟩
      obtain ⟨S, _, hS⟩ := hr (⊥ : SimpleGraph (Fin n))
      have hle : S.verts.ncard ≤ n := by
        have h1 : S.verts.ncard ≤ (Set.univ : Set (Fin n)).ncard :=
          Set.ncard_le_ncard (Set.subset_univ _) Set.finite_univ
        simpa [Set.ncard_univ, Nat.card_fin] using h1
      exact hS.trans hle
    refine le_csSup hbdd ?_
    intro G
    let e : Fin (2 ^ k) → Fin n := Fin.castLE h2k_le
    have he_inj : Function.Injective e := Fin.castLE_injective h2k_le
    let G0 : SimpleGraph (Fin (2 ^ k)) :=
      { Adj := fun a b => G.Adj (e a) (e b)
        symm := ⟨fun _ _ h => G.adj_symm h⟩
        loopless := ⟨fun a h => G.loopless.irrefl (e a) h⟩ }
    obtain ⟨T0, hT0card, d, hT0reg⟩ := hK0 k hkK0 G0
    let T : Finset (Fin n) := T0.image e
    have hTcard : T.card = T0.card := Finset.card_image_of_injective T0 he_inj
    have hTreg : ∀ u ∈ T, (T.filter (fun v => G.Adj u v)).card = d := by
      intro u hu
      obtain ⟨a, haT0, rfl⟩ := Finset.mem_image.mp hu
      have himg : (T0.filter (fun b => G0.Adj a b)).image e =
          T.filter (fun v => G.Adj (e a) v) := by
        ext v
        simp only [T, Finset.mem_image, Finset.mem_filter]
        constructor
        · rintro ⟨b, ⟨hbT0, hab⟩, rfl⟩
          exact ⟨⟨b, hbT0, rfl⟩, hab⟩
        · rintro ⟨⟨b, hbT0, rfl⟩, hab⟩
          exact ⟨b, ⟨hbT0, hab⟩, rfl⟩
      rw [← himg, Finset.card_image_of_injective _ he_inj]
      exact hT0reg a haT0
    let S : Subgraph G := (⊤ : Subgraph G).induce (T : Set (Fin n))
    refine ⟨S, ?_, ?_⟩
    · refine ⟨?_, d, ?_⟩
      · intro u hu v hv hadj
        exact ⟨hu, hv, hadj⟩
      · intro u
        rw [← hTreg u.1 u.2, SimpleGraph.degree]
        refine Finset.card_bij (fun (v : S.verts) _ => v.1) ?_ ?_ ?_
        · intro v hv
          rw [SimpleGraph.mem_neighborFinset] at hv
          exact Finset.mem_filter.mpr ⟨v.2, hv.2.2⟩
        · intro v1 _ v2 _ hEq
          exact Subtype.ext hEq
        · intro w hw
          obtain ⟨hwT, hadj⟩ := Finset.mem_filter.mp hw
          refine ⟨⟨w, hwT⟩, ?_, rfl⟩
          rw [SimpleGraph.mem_neighborFinset]
          exact ⟨u.2, hwT, hadj⟩
    · have hverts : S.verts = (T : Set (Fin n)) := rfl
      rw [hverts, Set.ncard_coe_finset, hTcard]
      exact hT0card
  have hlogn_pos : 0 < Real.log (n : ℝ) := by
    have hn2 : (2 : ℝ) ≤ (n : ℝ) := by
      have : 2 ^ 1 ≤ n := le_trans (Nat.pow_le_pow_right (by decide) hk1) h2k_le
      exact_mod_cast this
    exact Real.log_pos (by linarith)
  have hlogn_le : Real.log (n : ℝ) ≤ 2 * (k : ℝ) * Real.log 2 := by
    have hnR : (n : ℝ) ≤ ((2 ^ (k + 1) : ℕ) : ℝ) := by exact_mod_cast hn_lt.le
    have h1 : Real.log (n : ℝ) ≤ Real.log ((2 ^ (k + 1) : ℕ) : ℝ) :=
      Real.log_le_log (Nat.cast_pos.mpr hn_pos) hnR
    have h2 : Real.log ((2 ^ (k + 1) : ℕ) : ℝ) = ((k : ℝ) + 1) * Real.log 2 := by
      push_cast
      rw [Real.log_pow]
      push_cast
      ring
    have hkR : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk1
    nlinarith
  have hM_ge : max A 0 * (2 * Real.log 2) ≤ (M : ℝ) := by
    have h1 : max A 0 * (2 * Real.log 2) ≤ (⌈max A 0 * (2 * Real.log 2)⌉₊ : ℝ) :=
      Nat.le_ceil _
    have h2 : (⌈max A 0 * (2 * Real.log 2)⌉₊ : ℝ) ≤ (M : ℝ) := by
      exact_mod_cast (show ⌈max A 0 * (2 * Real.log 2)⌉₊ ≤ M by omega)
    linarith
  rw [le_div_iff₀ hlogn_pos]
  have hFnR : (M : ℝ) * (k : ℝ) ≤ (Erdos82.F n : ℝ) := by exact_mod_cast hMk_le
  have hkposR : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (show 0 < k by omega)
  have hA_le : A ≤ max A 0 := le_max_left A 0
  have hmax_nonneg : 0 ≤ max A 0 := le_max_right A 0
  nlinarith
