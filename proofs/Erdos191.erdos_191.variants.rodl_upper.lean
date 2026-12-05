import FormalConjectures.ErdosProblems.«191»

/-! Rödl's weighted Ramsey upper bound via double-exponential blocks. -/

open Finset Filter

namespace OMA.Rodl

private def Mono {V : Type*} [DecidableEq V] (c : Finset V → Bool) (S : Finset V) (b : Bool) : Prop :=
  ∀ x ∈ S, ∀ y ∈ S, x ≠ y → c {x, y} = b

private lemma ramsey_coloring (V : Type*) [Fintype V] [DecidableEq V] (L : ℕ)
    (hV : Fintype.card V ≤ 2 ^ L) :
    ∃ c : Finset V → Bool, ∀ S b, Mono c S b → S.card < 2 * L + 3 := by
  classical
  let k := 2 * L + 3
  let config := (univ : Finset V).powersetCard k
  let N := Fintype.card (Finset V)
  by_contra! h
  have hex (c : Finset V → Bool) : ∃ (Y : config) (b : Bool), Mono c Y.1 b := by
    obtain ⟨X, b, hm, hX⟩ := h c
    obtain ⟨Y, hYX, hY⟩ := exists_subset_card_eq hX
    exact ⟨⟨Y, mem_powersetCard.2 ⟨subset_univ _, hY⟩⟩, b, fun x hx y hy hxy => hm x (hYX hx) y (hYX hy) hxy⟩
  let sel (c : Finset V → Bool) : config := (hex c).choose
  let bit (c : Finset V → Bool) : Bool := (hex c).choose_spec.choose
  let Free (Y : config) := ↥((Y.1.powersetCard 2)ᶜ : Finset (Finset V))
  let code (c : Finset V → Bool) : (Σ Y : config, Bool × (Free Y → Bool)) := ⟨sel c, bit c, fun e => c e.1⟩
  have hcode : Function.Injective code := fun c d hcd => by
    have hY : sel c = sel d := congrArg Sigma.fst hcd
    have hb : bit c = bit d := congrArg (fun s => s.2.1) hcd
    funext e
    by_cases he : e ∈ (sel c).1.powersetCard 2
    · obtain ⟨hsub, hcard⟩ := mem_powersetCard.1 he
      obtain ⟨x, y, hxy, rfl⟩ := card_eq_two.1 hcard
      have hf : ({x, y} : Finset V) ∈ (sel d).1.powersetCard 2 := by rwa [← hY]
      obtain ⟨hsub', _⟩ := mem_powersetCard.1 hf
      exact ((hex c).choose_spec.choose_spec x (hsub (by simp)) y (hsub (by simp)) hxy).trans
        (hb.trans ((hex d).choose_spec.choose_spec x (hsub' (by simp)) y (hsub' (by simp)) hxy).symm)
    · have he' : e ∈ ((sel c).1.powersetCard 2)ᶜ := mem_compl.2 he
      have hf' : e ∈ ((sel d).1.powersetCard 2)ᶜ := by rwa [← hY]
      simpa [code, he', hf'] using congrArg (fun s : (Σ Y : config, Bool × (Free Y → Bool)) =>
        if h : e ∈ (s.1.1.powersetCard 2)ᶜ then s.2.2 ⟨e, h⟩ else false) hcd
  have hCF (Y : config) : Fintype.card (Free Y) = N - k.choose 2 := by
    simp only [Free, Fintype.card_coe, card_compl, card_powersetCard, (mem_powersetCard.1 Y.2).2, N]
  have hSize := Fintype.card_le_of_injective code hcode
  simp only [Fintype.card_fun, Fintype.card_bool, Fintype.card_sigma, Fintype.card_prod,
    hCF, sum_const, card_univ, nsmul_eq_mul] at hSize
  have hConfig : Fintype.card config ≤ 2 ^ (L * k) :=
    (by simp [config] : Fintype.card config = (Fintype.card V).choose k).trans_le <|
      (Nat.choose_le_pow _ _).trans ((Nat.pow_le_pow_left hV _).trans (pow_mul _ _ _).symm.le)
  have hkN : k.choose 2 ≤ N := by
    let Y := sel fun _ => false
    simpa [card_powersetCard, (mem_powersetCard.1 Y.2).2, N] using card_le_univ (Y.1.powersetCard 2)
  have hPairs : k.choose 2 = k * (L + 1) := by
    rw [Nat.choose_two_right, show k - 1 = (L + 1) * 2 by dsimp [k]; omega, ← Nat.mul_assoc]; simp
  have hExp : L * k + 1 + (N - k.choose 2) < N := by
    have : k * (L + 1) = L * k + k := by ring
    dsimp [k] at *; omega
  have hlt : Fintype.card config * (2 * 2 ^ (N - k.choose 2)) < 2 ^ N := calc
    _ ≤ 2 ^ (L * k) * (2 * 2 ^ (N - k.choose 2)) := Nat.mul_le_mul_right _ hConfig
    _ = 2 ^ (L * k + 1 + (N - k.choose 2)) := by rw [pow_add, pow_succ]; ring
    _ < _ := Nat.pow_lt_pow_right (by norm_num) hExp
  exact hlt.not_ge hSize

private def cutoff (j : ℕ) : ℕ := 2 ^ (2 ^ j)
private def block (x : ℕ) : ℕ := Nat.log 2 (Nat.log 2 x)

private lemma log2_bound {n : ℕ} (hn : 0 < n) : (Nat.log 2 n : ℝ) ≤ 2 * Real.log (n : ℝ) := by
  have h := Real.log_le_log (by positivity) (show ((2 : ℕ) ^ Nat.log 2 n : ℝ) ≤ n by
    exact_mod_cast Nat.pow_log_le_self 2 hn.ne')
  simp only [Nat.cast_ofNat, Real.log_pow] at h
  have hh : (1 / 2 : ℝ) ≤ Real.log 2 := by
    have := Real.one_sub_inv_le_log_of_pos (by norm_num : (0 : ℝ) < 2); norm_num at this ⊢; linarith
  nlinarith [mul_le_mul_of_nonneg_left hh (Nat.cast_nonneg (α := ℝ) (Nat.log 2 n))]

set_option maxHeartbeats 600000 in
private lemma weighted_ramsey (n : ℕ) (hn : 2 ≤ n) (h₂ : 2 ≤ Real.log (Real.log (n : ℝ)))
    (h₃ : 1 ≤ Real.log (Real.log (Real.log (n : ℝ)))) :
    ∃ G : SimpleGraph (↥(Icc 2 n)), ∀ X : Finset (↥(Icc 2 n)),
      G.IsClique X ∨ G.IsIndepSet X →
      (∑ x ∈ X, 1 / Real.log (x : ℕ)) ≤ (7 / Real.log 2 * 17) * Real.log (Real.log (Real.log (n : ℝ))) := by
  classical
  let A := ↥(Icc 2 n)
  let J := Fin (block n + 1)
  let j (x : A) : J := ⟨block (x : ℕ), Nat.lt_succ_of_le (Nat.log_mono_right (Nat.log_mono_right (mem_Icc.1 x.2).2))⟩
  have hx (x : A) : cutoff (j x).1 ≤ (x : ℕ) ∧ (x : ℕ) < cutoff ((j x).1 + 1) := by
    have hx2 : 2 ≤ (x : ℕ) := (mem_Icc.1 x.2).1
    have hlog : 0 < Nat.log 2 (x : ℕ) := Nat.log_pos (by decide) hx2
    exact ⟨(Nat.pow_le_pow_right (by decide) (Nat.pow_log_le_self 2 hlog.ne')).trans
             (Nat.pow_log_le_self 2 (by omega)),
           (Nat.lt_pow_succ_log_self (by decide) (x : ℕ)).trans_le
             (Nat.pow_le_pow_right (by decide) (Nat.lt_pow_succ_log_self (by decide) (Nat.log 2 (x : ℕ))))⟩
  let L := Nat.log 2 (block n + 1) + 1
  obtain ⟨outer, hOuter⟩ := ramsey_coloring J L (by
    rw [Fintype.card_fin]; exact (Nat.lt_pow_succ_log_self (by decide) (block n + 1)).le)
  let V (i : J) := Fin (cutoff (i.1 + 1))
  have inner_ex (i : J) := ramsey_coloring (V i) (2 ^ (i.1 + 1)) (by
    change Fintype.card (Fin (cutoff (i.1 + 1))) ≤ _; rw [Fintype.card_fin, cutoff])
  let inner (i : J) := (inner_ex i).choose
  let idx (i : J) (x : A) : V i := ⟨(x : ℕ) % cutoff (i.1 + 1), Nat.mod_lt _ (by unfold cutoff; positivity)⟩
  have hIdx (i : J) (x : A) (h : j x = i) : (idx i x).1 = (x : ℕ) :=
    Nat.mod_eq_of_lt (h ▸ (hx x).2)
  let color (x y : A) : Bool :=
    if j x = j y then inner (j x) {idx (j x) x, idx (j x) y} else outer {j x, j y}
  have hSym (x y : A) : color x y = color y x := by
    by_cases h : j x = j y
    · simp only [color, if_pos h, if_pos h.symm]; rw [h, pair_comm]
    · simp [color, h, Ne.symm h, pair_comm]
  let G : SimpleGraph A :=
    { Adj := fun x y => x ≠ y ∧ color x y = true
      symm := ⟨fun x y h => ⟨h.1.symm, (hSym y x).trans h.2⟩⟩
      loopless := ⟨fun _ h => h.1 rfl⟩ }
  refine ⟨G, fun X hX => ?_⟩
  obtain ⟨b, hb⟩ : ∃ b : Bool, ∀ x ∈ X, ∀ y ∈ X, x ≠ y → color x y = b :=
    hX.elim (fun hc => ⟨true, fun x hx y hy hxy => (hc hx hy hxy).2⟩)
      (fun hi => ⟨false, fun x hx y hy hxy => by
        cases h : color x y
        · rfl
        · exact (hi hx hy hxy ⟨hxy, h⟩).elim⟩)
  let Y := X.image j
  have hOutMono : Mono outer Y b := fun p hp q hq hpq => by
    obtain ⟨x, hx, rfl⟩ := mem_image.1 hp; obtain ⟨y, hy, rfl⟩ := mem_image.1 hq
    simpa [color, hpq] using hb x hx y hy fun he => hpq (congrArg j he)
  have hY : Y.card < 2 * L + 3 := hOuter Y b hOutMono
  let S (i : J) := X.filter fun x => j x = i
  let wt (x : A) := 1 / Real.log (x : ℕ)
  have hS (i : J) : (∑ x ∈ S i, wt x) ≤ 7 / Real.log 2 := by
    have hmono : Mono (inner i) ((S i).image (idx i)) b := fun p hp q hq hpq => by
      obtain ⟨x, hx, rfl⟩ := mem_image.1 hp; obtain ⟨y, hy, rfl⟩ := mem_image.1 hq
      obtain ⟨hxX, hxj⟩ := mem_filter.1 hx; obtain ⟨hyX, hyj⟩ := mem_filter.1 hy
      have h := hb x hxX y hyX fun he => hpq (congrArg (idx i) he)
      unfold color at h; rw [if_pos (hxj.trans hyj.symm), hxj] at h; exact h
    have hinj : Set.InjOn (idx i) (S i : Set A) := fun x hx y hy he =>
      Subtype.ext (by simpa [hIdx i x (mem_filter.1 hx).2, hIdx i y (mem_filter.1 hy).2] using congrArg Fin.val he)
    have hc := (inner_ex i).choose_spec ((S i).image (idx i)) b hmono
    rw [card_image_of_injOn hinj, pow_succ] at hc
    have h1 : 1 ≤ 2 ^ i.1 := Nat.one_le_pow _ _ (by decide)
    have hr : ((S i).card : ℝ) ≤ 7 * (2 : ℝ) ^ i.1 := by exact_mod_cast (show (S i).card ≤ 7 * 2 ^ i.1 by omega)
    calc ∑ x ∈ S i, wt x ≤ ∑ _ ∈ S i, 1 / ((2 : ℝ) ^ i.1 * Real.log 2) := sum_le_sum fun a ha => by
          have hh := Real.log_le_log (by unfold cutoff; positivity : (0 : ℝ) < cutoff i.1)
            (show (cutoff i.1 : ℝ) ≤ ((a : ℕ) : ℝ) by
              exact_mod_cast (show cutoff i.1 ≤ (a : ℕ) by rw [← (mem_filter.1 ha).2]; exact (hx a).1))
          simp only [cutoff, Nat.cast_pow, Nat.cast_ofNat, Real.log_pow] at hh
          exact one_div_le_one_div_of_le (mul_pos (by positivity) (Real.log_pos (by norm_num))) hh
      _ = ((S i).card : ℝ) * (1 / ((2 : ℝ) ^ i.1 * Real.log 2)) := by simp [nsmul_eq_mul]
      _ ≤ (7 * (2 : ℝ) ^ i.1) * (1 / ((2 : ℝ) ^ i.1 * Real.log 2)) := mul_le_mul_of_nonneg_right hr (by positivity)
      _ = _ := by field_simp [pow_ne_zero _ (by norm_num : (2 : ℝ) ≠ 0), (Real.log_pos (by norm_num : (1 : ℝ) < 2)).ne']
  have hYreal : (Y.card : ℝ) ≤ 17 * Real.log (Real.log (Real.log (n : ℝ))) := by
    have hnlog : 0 < Nat.log 2 n := Nat.log_pos (by decide) hn
    have hlog2 : Real.log 2 ≤ 1 := by linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]
    have hlogn : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
    have hll := Real.log_le_log (by exact_mod_cast hnlog) (log2_bound (by omega : 0 < n))
    rw [Real.log_mul (by norm_num) hlogn.ne'] at hll
    have hbl : (block n : ℝ) ≤ 2 * Real.log (Nat.log 2 n : ℝ) := log2_bound hnlog
    have hnum : ((block n + 1 : ℕ) : ℝ) ≤ 4 * Real.log (Real.log (n : ℝ)) := by push_cast; linarith
    have hlb := Real.log_le_log (by positivity) hnum
    rw [Real.log_mul (by norm_num) (by linarith)] at hlb
    have hl4 : Real.log 4 ≤ 2 := by rw [show (4 : ℝ) = 2 ^ (2 : ℕ) by norm_num, Real.log_pow]; norm_num; linarith
    have hlast := log2_bound (by omega : 0 < block n + 1)
    have haux : (Y.card : ℝ) ≤ 2 * (L : ℝ) + 3 := by exact_mod_cast hY.le
    dsimp [L] at haux; push_cast at haux; linarith
  calc _ = ∑ i ∈ Y, ∑ x ∈ S i, wt x := (sum_fiberwise_of_maps_to (fun x hx => mem_image_of_mem j hx) wt).symm
    _ ≤ ∑ _ ∈ Y, 7 / Real.log 2 := sum_le_sum fun i _ => hS i
    _ = (Y.card : ℝ) * (7 / Real.log 2) := by simp [nsmul_eq_mul]
    _ ≤ (17 * Real.log (Real.log (Real.log (n : ℝ)))) * (7 / Real.log 2) := mul_le_mul_of_nonneg_right hYreal (by positivity)
    _ = _ := by ring

end OMA.Rodl

open OMA.Rodl in
theorem OMA.solution : type_of% @Erdos191.erdos_191.variants.rodl_upper := by
  refine ⟨7 / Real.log 2 * 17, ?_⟩
  have h₂ := Real.tendsto_log_atTop.comp (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
  filter_upwards [eventually_ge_atTop (2 : ℕ), h₂ (eventually_ge_atTop (2 : ℝ)),
    (Real.tendsto_log_atTop.comp h₂) (eventually_ge_atTop (1 : ℝ))] with n hn h₂n h₃n
  exact weighted_ramsey n hn h₂n h₃n
