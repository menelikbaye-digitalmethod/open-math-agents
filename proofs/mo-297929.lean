import OMAStatements.S_mo_297929
open Set Filter Topology
open OMA.S_mo_297929

private theorem digit_missing {x : ℝ} {n : ℕ} (h : n ∉ oneSet x) :
    ⌈(2 : ℝ) ^ (n+1) * x⌉ - 1 = 2 * (⌈(2 : ℝ)^n * x⌉ - 1) := by
  change ¬ ⌈(2 : ℝ) ^ (n+1) * x⌉ = 2 * ⌈(2 : ℝ)^n * x⌉ at h
  have h₁ : ⌈(2 : ℝ) ^ (n+1) * x⌉ ≤ 2 * ⌈(2 : ℝ)^n*x⌉ := by
    apply Int.ceil_le.mpr
    push_cast
    rw [pow_succ]
    linarith [Int.le_ceil ((2 : ℝ)^n*x)]
  have h₂ : 2 * ⌈(2 : ℝ)^n*x⌉ - 2 < ⌈(2 : ℝ) ^ (n+1) * x⌉ := by
    apply Int.lt_ceil.mpr
    push_cast
    rw [pow_succ]
    linarith [Int.ceil_lt_add_one ((2 : ℝ)^n*x)]
  omega

private theorem digits_infinite (x : ℝ) : (oneSet x).Infinite := by
  intro hfin
  obtain ⟨b,hb⟩ := hfin.bddAbove
  let N := b+1
  have hn (m : ℕ) : N+m ∉ oneSet x := by
    intro h
    have := hb h
    dsimp [N] at this
    omega
  have hpow (m : ℕ) :
      ⌈(2 : ℝ) ^ (N+m)*x⌉-1 = (2 : ℤ)^m * (⌈(2 : ℝ)^N*x⌉-1) := by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [show N + (m+1) = (N+m)+1 by omega, digit_missing (hn m), ih, pow_succ]
      ring
  let e := (2 : ℝ)^N*x - (⌈(2 : ℝ)^N*x⌉ - 1 : ℝ)
  have he : 0 < e := by dsimp [e]; linarith [Int.ceil_lt_add_one ((2 : ℝ)^N*x)]
  obtain ⟨m,hm⟩ := pow_unbounded_of_one_lt (1 / e) (by norm_num : (1:ℝ)<2)
  have hgt := (div_lt_iff₀ he).mp hm
  have hh := congrArg (fun z : ℤ => (z : ℝ)) (hpow m)
  push_cast at hh
  have hle := Int.le_ceil ((2:ℝ)^(N+m)*x)
  rw [pow_add] at hle hh
  dsimp [e] at hgt
  nlinarith only [hh, hle, hgt]

private theorem digits_shift {x : ℝ} (hx : x ∈ Ioc (0:ℝ) 1) :
    oneSet (x/2) = Nat.succ '' oneSet x := by
  have c : ⌈x⌉ = 1 := Int.ceil_eq_iff.mpr (by push_cast; constructor <;> linarith [hx.1,hx.2])
  have d : ⌈x/2⌉ = 1 := Int.ceil_eq_iff.mpr (by push_cast; constructor <;> linarith [hx.1,hx.2])
  ext n
  cases n with
  | zero => norm_num [oneSet, show 2 * (x/2) = x by ring, c, d]
  | succ n =>
    have h (m : ℕ) : (2:ℝ)^(m+1)*(x/2) = 2^m*x := by rw [pow_succ]; ring
    simp [oneSet, h, Nat.succ_eq_add_one]

private theorem nth_shift {x : ℝ} (hx : x ∈ Ioc (0:ℝ) 1) :
    Nat.nth (fun n => n ∈ oneSet (x/2)) = Nat.succ ∘ Nat.nth (fun n => n ∈ oneSet x) := by
  have hi (z : ℝ) : (Set.ofPred (fun n => n ∈ oneSet z)).Infinite := digits_infinite z
  apply ((Nat.nth_strictMono (hi _)).range_inj (strictMono_nat_of_lt_succ (fun n => by
    change Nat.succ _ < Nat.succ _
    exact Nat.succ_lt_succ (Nat.nth_strictMono (hi x) (Nat.lt_succ_self n))))).mp
  rw [Set.range_comp, Nat.range_nth_of_infinite (hi _), Nat.range_nth_of_infinite (hi _)]
  exact digits_shift hx
private theorem conv_iff (u : Ultrafilter ℕ) (U : Set ℕ) (g : ℕ → ℕ) :
    Tendsto (fun k => Uᶜ.indicator (fun _ => (1:ℝ)) (g k)) (u : Filter ℕ) (𝓝 0) ↔
      {k | g k ∈ U} ∈ u := by
  classical
  constructor
  · intro h
    have h' := h.eventually (p := fun z => z < 1) (Iio_mem_nhds (by norm_num))
    filter_upwards [h'] with k hk
    by_contra hm
    have hc : g k ∈ Uᶜ := hm
    simp [Set.indicator_of_mem hc] at hk
  · intro h
    apply tendsto_const_nhds.congr'
    filter_upwards [show {k | g k ∈ U} ∈ (u : Filter ℕ) from h] with k hk
    change g k ∈ U at hk
    simp [Set.indicator_of_notMem (show g k ∉ Uᶜ from fun h => h hk)]

theorem OMA.solution : type_of% @OMA.S_mo_297929.main := by
  classical
  let U : Set ℕ := {n | Even n}
  have hi : U.Infinite := Set.infinite_of_forall_exists_gt fun n =>
    ⟨2*(n+1), ⟨n+1, by omega⟩, by omega⟩
  have hic : Uᶜ.Infinite := Set.infinite_of_forall_exists_gt fun n => by
    refine ⟨2*n+1, ?_, by omega⟩
    change ¬Even (2*n+1)
    rintro ⟨k,hk⟩
    omega
  let F := (cofinite : Filter ℕ) ⊓ principal U
  have : F.NeBot := frequently_mem_iff_neBot.mp (Set.infinite_iff_frequently_cofinite.mp hi)
  let u := Ultrafilter.of F
  have hu : (u : Filter ℕ) ≤ F := Ultrafilter.of_le F
  refine ⟨u,U,hu.trans inf_le_left,le_principal_iff.mp (hu.trans inf_le_right),hic,?_⟩
  let g (x : ℝ) := Nat.nth (fun n => n ∈ oneSet x)
  let S : Set ℝ := {x | x ∈ Ioc 0 1 ∧
    Tendsto (fun k => Uᶜ.indicator (fun _ => (1:ℝ)) (g x k)) (u : Filter ℕ) (𝓝 0)}
  change ¬IsMeagre S
  intro hS
  have hhalf : IsOpenMap (fun x : ℝ => x/2) := by
    let e : ℝ ≃ₜ ℝ := {
      toFun := fun x => x/2
      invFun := fun x => 2*x
      left_inv := fun x => by ring
      right_inv := fun x => by ring
      continuous_toFun := continuous_id.div_const _
      continuous_invFun := continuous_const.mul continuous_id }
    exact e.isOpenMap
  have hpre := IsMeagre.preimage_of_isOpenMap (f := fun x : ℝ => x/2)
    (continuous_id.div_const _) hhalf hS
  have hcov : Ioo (0:ℝ) 1 ⊆ S ∪ (fun x : ℝ => x/2) ⁻¹' S := by
    intro x hx
    have hx' : x ∈ Ioc (0:ℝ) 1 := ⟨hx.1,hx.2.le⟩
    by_cases h : {k | g x k ∈ U} ∈ u
    · exact Or.inl ⟨hx', (conv_iff u U _).mpr h⟩
    · right
      refine ⟨⟨by linarith [hx.1], by linarith [hx.2]⟩,(conv_iff u U _).mpr ?_⟩
      have heq : {k | g (x/2) k ∈ U} = {k | g x k ∈ U}ᶜ := by
        ext k
        change Even (Nat.nth _ k) ↔ ¬Even (g x k)
        rw [nth_shift hx']
        exact Nat.even_add_one
      rw [heq, Ultrafilter.compl_mem_iff_notMem]
      exact h
  exact not_isMeagre_of_isOpen isOpen_Ioo (Set.nonempty_Ioo.mpr (by norm_num : (0:ℝ)<1))
    (IsMeagre.mono hcov (hS.union hpre))
