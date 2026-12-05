import OMAStatements.S_mo_180229
import Mathlib

open Filter Set Function
open scoped Topology ENNReal

namespace OMAUncountableOperator

open OMA.S_mo_180229

private abbrev Index := ℕ → ℕ

private theorem uncountableIndex : Uncountable Index := by
  constructor
  intro h
  obtain ⟨f, hf⟩ := exists_surjective_nat Index
  obtain ⟨n, hn⟩ := hf (fun n => f n n + 1)
  have hc := congrFun hn n
  omega

private def decode (i : Index) (n k : ℕ) : ℕ := i (Nat.pair n k)

/-- Pairing natural numbers encodes any sequence of indices into one index. -/
private theorem decodeSurj : Surjective decode := by
  intro f
  refine ⟨fun i => f (Nat.unpair i).1 (Nat.unpair i).2, ?_⟩
  funext n k
  simp [decode, Nat.unpair_pair]

private noncomputable def ultraRead {𝕜 : Type*} [RCLike 𝕜]
    (x : B Index 𝕜) (f : ℕ → Index) : 𝕜 :=
  limUnder (Filter.hyperfilter ℕ : Filter ℕ) (fun n => x (f n))

/-- Every bounded sequence of scalars has a limit along the chosen ultrafilter. -/
private theorem readSpec {𝕜 : Type*} [RCLike 𝕜]
    (x : B Index 𝕜) (f : ℕ → Index) :
    Tendsto (fun n => x (f n)) (Filter.hyperfilter ℕ : Filter ℕ) (𝓝 (ultraRead x f)) ∧
      ‖ultraRead x f‖ ≤ ‖x‖ := by
  let U : Ultrafilter ℕ := Filter.hyperfilter ℕ
  let g : ℕ → 𝕜 := fun n => x (f n)
  let K := Metric.closedBall (0 : 𝕜) ‖x‖
  have hK : IsCompact K := isCompact_closedBall _ _
  have hU : K ∈ U.map g := by
    change g ⁻¹' K ∈ (U : Filter ℕ)
    apply Filter.Eventually.of_forall
    intro n
    simpa only [g, K, Metric.mem_closedBall, dist_zero_right] using
      lp.norm_apply_le_norm (p := ∞) ENNReal.top_ne_zero x (f n)
  obtain ⟨y, hy, hlim⟩ := hK.ultrafilter_le_nhds' (U.map g) hU
  change Tendsto g (U : Filter ℕ) (𝓝 y) at hlim
  have he : ultraRead x f = y := hlim.limUnder_eq
  rw [he]
  exact ⟨hlim, by simpa only [K, Metric.mem_closedBall, dist_zero_right] using hy⟩

/-- Each injective coordinate code reads an ultrafilter limit along its sequence. -/
private noncomputable def output {𝕜 : Type*} [RCLike 𝕜]
    (x : B Index 𝕜) (i : Index) : 𝕜 := by
  classical
  exact if Injective (decode i) then ultraRead x (decode i) else 0

private theorem outputBound {𝕜 : Type*} [RCLike 𝕜]
    (x : B Index 𝕜) (i : Index) : ‖output x i‖ ≤ ‖x‖ := by
  classical
  unfold output
  split_ifs
  · exact (readSpec x _).2
  · exact norm_zero.trans_le (norm_nonneg x)

private noncomputable def operator (𝕜 : Type*) [RCLike 𝕜] :
    B Index 𝕜 →L[𝕜] B Index 𝕜 := by
  classical
  let T : B Index 𝕜 →ₗ[𝕜] B Index 𝕜 :=
    { toFun := fun x => ⟨output x, memℓp_infty ⟨‖x‖, by
        rintro _ ⟨i, rfl⟩
        exact outputBound x i⟩⟩
      map_add' := by
        intro x y
        apply lp.ext
        funext i
        change output (x+y) i = output x i + output y i
        unfold output
        split_ifs with hi
        · exact tendsto_nhds_unique (readSpec (x+y) (decode i)).1
            ((readSpec x (decode i)).1.add (readSpec y (decode i)).1)
        · simp
      map_smul' := by
        intro c x
        apply lp.ext
        funext i
        change output (c • x) i = c • output x i
        unfold output
        split_ifs with hi
        · exact tendsto_nhds_unique (readSpec (c • x) (decode i)).1
            (tendsto_const_nhds.smul (readSpec x (decode i)).1)
        · simp }
  apply T.mkContinuous 1
  intro x
  rw [one_mul]
  apply lp.norm_le_of_forall_le (norm_nonneg x)
  exact outputBound x

private theorem operatorCoord {𝕜 : Type*} [RCLike 𝕜] (x : B Index 𝕜) (i : Index) :
    operator 𝕜 x i = output x i := rfl

end OMAUncountableOperator

open OMAUncountableOperator OMA.S_mo_180229

theorem OMA.solution : type_of% @OMA.S_mo_180229.main := by
  classical
  intro 𝕜 _
  refine ⟨Index, uncountableIndex, operator 𝕜, ?_, ?_⟩
  · intro x hx
    apply lp.ext
    funext i
    change operator 𝕜 x i = 0
    rw [operatorCoord]
    unfold output
    split_ifs with hi
    · have H := hx.comp
        (hi.tendsto_cofinite.mono_left (Filter.hyperfilter_le_cofinite (α := ℕ)))
      exact H.limUnder_eq
    · rfl
  · rintro ⟨M, hM, hzero⟩
    have hInf : M.Infinite := fun hf => hM hf.countable
    let g : ℕ ↪ M := hInf.natEmbedding M
    let f : ℕ → Index := fun n => (g n).val
    have hfi : Injective f := Subtype.val_injective.comp g.injective
    obtain ⟨i, hi⟩ := decodeSurj f
    have hdec : Injective (decode i) := hi.symm ▸ hfi
    let F : Index → 𝕜 := fun j => if j ∈ M then 1 else 0
    let x : B Index 𝕜 := ⟨F, memℓp_infty ⟨1, by
      rintro _ ⟨j, rfl⟩
      simp only [F]
      split_ifs <;> simp⟩⟩
    have hx : ∀ j ∉ M, x j = 0 := fun j hj => by
      change F j = 0
      simp [F, hj]
    have hread : ultraRead x f = 1 := by
      have hc : (fun n => x (f n)) = fun _ => (1 : 𝕜) := by
        funext n
        change F (f n) = 1
        exact if_pos (g n).property
      simpa only [ultraRead,hc] using
        (tendsto_const_nhds (x := (1 : 𝕜))
          (f := (Filter.hyperfilter ℕ : Filter ℕ))).limUnder_eq
    have hval : operator 𝕜 x i = 1 := by
      rw [operatorCoord]
      rw [output, if_pos hdec, hi, hread]
    have hz : operator 𝕜 x i = 0 := by
      rw [hzero x hx]
      rfl
    exact one_ne_zero (hval.symm.trans hz)

