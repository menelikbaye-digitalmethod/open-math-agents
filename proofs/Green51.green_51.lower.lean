import FormalConjectures.GreensOpenProblems.«51»
import Mathlib.LinearAlgebra.Dual.Lemmas

open scoped BigOperators Pointwise Classical
open Finset Module Filter

noncomputable section
namespace DS51
abbrev K := ZMod 2
variable {V : Type*} [AddCommGroup V] [Module K V]

private lemma add2 (x : V) : x + x = 0 := by rw [← two_smul K x, show (2 : K) = 0 by decide, zero_smul]
private def sg (χ : Dual K V) (v : V) : ℝ := if χ v = 0 then 1 else -1
private lemma z01 : ∀ a : K, a = 0 ∨ a = 1 := by decide
private lemma sg_add (χ : Dual K V) (v w : V) : sg χ (v + w) = sg χ v * sg χ w := by
  unfold sg; rw [map_add]; generalize χ v = a; generalize χ w = b
  rcases z01 a with rfl | rfl <;> rcases z01 b with rfl | rfl <;> simp [show (1 : K) + 1 = 0 by decide]
private lemma sg_add' (χ ψ : Dual K V) (v : V) : sg (χ + ψ) v = sg χ v * sg ψ v := by
  unfold sg; rw [LinearMap.add_apply]; generalize χ v = a; generalize ψ v = b
  rcases z01 a with rfl | rfl <;> rcases z01 b with rfl | rfl <;> simp [show (1 : K) + 1 = 0 by decide]

variable [Fintype V]
private local instance : Finite (Dual K V) := Finite.of_injective (fun f : Dual K V => (f : V → K)) DFunLike.coe_injective
private local instance : Fintype (Dual K V) := Fintype.ofFinite _

private lemma sg_sum (v : V) : ∑ χ : Dual K V, sg χ v = if v = 0 then (Fintype.card V : ℝ) else 0 := by
  by_cases hv : v = 0
  · have hd : Fintype.card (Dual K V) = Fintype.card V := by
      rw [card_eq_pow_finrank (K := K) (V := Dual K V), card_eq_pow_finrank (K := K) (V := V), Subspace.dual_finrank_eq]
    simp [hv, sg, hd]
  · obtain ⟨χ, hχ⟩ := Projective.exists_dual_eq_one K hv
    have hs : sg χ v = -1 := by simp [sg, hχ]
    have hneg : ∑ ψ : Dual K V, sg ψ v = -(∑ ψ : Dual K V, sg ψ v) := by
      calc _ = ∑ ψ : Dual K V, sg (χ + ψ) v := (Fintype.sum_equiv (Equiv.addLeft χ) _ _ fun _ => rfl).symm
        _ = _ := by simp_rw [sg_add', hs, neg_one_mul]; rw [sum_neg_distrib]
    simp only [if_neg hv]; linarith

variable {G : Type*} [AddCommGroup G] [Module K G] [Fintype G]
private local instance (W : Submodule K G) : Fintype W := Fintype.ofFinite _

private def coeff (C : V → ℝ) (χ : Dual K V) : ℝ := ∑ v : V, C v * sg χ v
private def corr (ι : V →ₗ[K] G) (I : G → ℝ) (v : V) : ℝ := ∑ x : G, I x * I (x + ι v)
private def ind (A : Finset G) (x : G) : ℝ := if x ∈ A then 1 else 0
private def miss (A : Finset G) (W : Submodule K G) : Finset W := univ.filter fun v => (v : G) ∉ A + A
private lemma mem_miss {A : Finset G} {W : Submodule K G} {v : W} : v ∈ miss A W ↔ (v : G) ∉ A + A := by simp [miss]

private lemma coeff_sq (ι : V →ₗ[K] G) (I : G → ℝ) (χ : Dual K V) :
    (Fintype.card V : ℝ) * coeff (corr ι I) χ = ∑ x : G, (∑ v : V, I (x + ι v) * sg χ v) ^ 2 := by
  have hrow (x : G) (u : V) : ∑ v : V, (I (x + ι u) * sg χ u) * (I (x + ι v) * sg χ v) =
      ∑ w : V, I (x + ι u) * I (x + ι u + ι w) * sg χ w :=
    (Fintype.sum_equiv (Equiv.addLeft u) _ _ fun w => by
      change I (x + ι u) * I (x + ι u + ι w) * sg χ w =
        I (x + ι u) * sg χ u * (I (x + ι (u + w)) * sg χ (u + w))
      rw [map_add, ← add_assoc, sg_add]
      have hsq : sg χ u * sg χ u = 1 := by rw [← sg_add, add2]; simp [sg]
      calc _ = I (x + ι u) * I (x + ι u + ι w) * (sg χ u * sg χ u) * sg χ w := by rw [hsq, mul_one]
        _ = _ := by ring).symm
  symm; simp_rw [pow_two, sum_mul, mul_sum, hrow]; rw [sum_comm]
  calc _ = ∑ u : V, coeff (corr ι I) χ := sum_congr rfl fun u _ => by
        calc _ = ∑ x : G, ∑ w : V, I x * I (x + ι w) * sg χ w :=
              Fintype.sum_equiv (Equiv.addRight (ι u)) _ _ fun _ => rfl
          _ = _ := by rw [sum_comm (s := (univ : Finset G)) (t := (univ : Finset V))]; simp [coeff, corr, sum_mul]
    _ = _ := by simp [nsmul_eq_mul]

private lemma find_cut (ι : V →ₗ[K] G) (A : Finset G) (S : Finset V) (α : ℝ)
    (ha : 0 < α) (hA : α * (Fintype.card G : ℝ) ≤ A.card) (hS : S.Nonempty) (hbad : ∀ v ∈ S, ι v ∉ A + A) :
    ∃ χ : Dual K V, χ ≠ 0 ∧ ((S.filter fun v => χ v = 0).card : ℝ) ≤ ((1 - α / 2) / 2) * S.card := by
  let c := coeff (corr ι (ind A))
  let t (χ : Dual K V) := ∑ w ∈ S, sg χ w
  let M := (Fintype.card V : ℝ) * A.card
  have hM : 0 < M := mul_pos (by positivity) ((mul_pos ha (by positivity : (0 : ℝ) < Fintype.card G)).trans_le hA)
  have hcard : 0 < (S.card : ℝ) := by exact_mod_cast hS.card_pos
  have hcn (χ : Dual K V) : 0 ≤ c χ := nonneg_of_mul_nonneg_right (by rw [coeff_sq]; exact sum_nonneg fun _ _ => sq_nonneg _) (by positivity : (0 : ℝ) < Fintype.card V)
  have hc0 : α * M ≤ c 0 := by
    let T (x : G) := ∑ v : V, ind A (x + ι v)
    have hsum : ∑ x : G, T x = M := by
      change ∑ x : G, ∑ v : V, ind A (x + ι v) = _; rw [sum_comm]
      have h (v : V) : ∑ x : G, ind A (x + ι v) = A.card :=
        (Fintype.sum_equiv (Equiv.addRight (ι v)) _ _ fun _ => rfl).trans (by simp [ind])
      simp [h, M, nsmul_eq_mul]
    have hsq := sq_sum_le_card_mul_sum_sq (s := (univ : Finset G)) (f := T)
    simp only [hsum, card_univ] at hsq
    have hcf := coeff_sq ι (ind A) (0 : Dual K V); simp only [sg, LinearMap.zero_apply, ↓reduceIte, mul_one] at hcf
    change (Fintype.card V : ℝ) * c 0 = ∑ x : G, T x ^ 2 at hcf; rw [← hcf] at hsq
    have hp := mul_le_mul_of_nonneg_left hA (by positivity : 0 ≤ (Fintype.card V : ℝ) ^ 2 * A.card)
    apply le_of_mul_le_mul_left _ (mul_pos (by positivity : (0 : ℝ) < Fintype.card G) (by positivity : (0 : ℝ) < Fintype.card V))
    dsimp only [M] at hsq ⊢; nlinarith only [hsq, hp]
  have hsc : ∑ χ : Dual K V, c χ = M := by
    have h0 : corr ι (ind A) 0 = A.card := by
      unfold corr; simp_rw [map_zero, add_zero]
      convert (show ∑ x : G, ind A x = A.card by simp [ind]) using 1
      exact sum_congr rfl fun x _ => by by_cases h : x ∈ A <;> simp [ind, h]
    calc ∑ χ : Dual K V, c χ = (Fintype.card V : ℝ) * corr ι (ind A) 0 := by
          simp_rw [c, coeff]; rw [sum_comm]; simp [← mul_sum, sg_sum, mul_comm]
      _ = M := by rw [h0]
  have hst : ∑ χ : Dual K V, c χ * t χ = 0 := by
    have hvan {v : V} (hv : ι v ∉ A + A) : corr ι (ind A) v = 0 := sum_eq_zero fun x _ => by
      by_cases ha : x ∈ A
      · have hb : x + ι v ∉ A := fun h => hv <| by rw [← zero_add (ι v), ← add2 x, add_assoc]; exact mem_add.mpr ⟨x, ha, x + ι v, h, rfl⟩
        simp [ind, hb]
      · simp [ind, ha]
    have hp : ∑ χ : Dual K V, c χ * t χ = (Fintype.card V : ℝ) * ∑ w ∈ S, corr ι (ind A) w := by
      calc _ = ∑ χ : Dual K V, ∑ w ∈ S, ∑ v : V, corr ι (ind A) v * (sg χ v * sg χ w) := by
            simp_rw [t, mul_sum, c, coeff, sum_mul, mul_assoc]
        _ = ∑ w ∈ S, ∑ v : V, corr ι (ind A) v * ∑ χ : Dual K V, sg χ v * sg χ w := by
            rw [sum_comm]; exact sum_congr rfl fun _ _ => by rw [sum_comm]; simp_rw [mul_sum]
        _ = _ := by
            have hort (v w : V) : ∑ χ : Dual K V, sg χ v * sg χ w = if v = w then (Fintype.card V : ℝ) else 0 := by
              simp_rw [← sg_add, sg_sum]; congr 1; exact propext ⟨fun h => by rw [← add_zero v, ← add2 w, ← add_assoc, h, zero_add], fun h => h ▸ add2 v⟩
            simp_rw [hort, mul_ite, mul_zero]; simp [mul_comm, mul_sum]
    rw [hp, sum_eq_zero fun v hv => hvan (hbad v hv), mul_zero]
  have ht0 : t 0 = S.card := by simp [t, sg]
  suffices ∃ χ : Dual K V, χ ≠ 0 ∧ t χ ≤ -(α / 2) * S.card by
    obtain ⟨χ, hχ, ht⟩ := this
    refine ⟨χ, hχ, ?_⟩
    have hsp := sum_filter_add_sum_filter_not S (fun v => χ v = 0) (sg χ)
    have hz : ∑ v ∈ S with χ v = 0, sg χ v = ((S.filter fun v => χ v = 0).card : ℝ) :=
      (sum_congr rfl fun v hv => show sg χ v = 1 by simp [sg, (mem_filter.mp hv).2]).trans (by simp)
    have h1 : ∑ v ∈ S with ¬χ v = 0, sg χ v = -((S.filter fun v => ¬χ v = 0).card : ℝ) :=
      (sum_congr rfl fun v hv => show sg χ v = -1 by simp [sg, (mem_filter.mp hv).2]).trans (by simp [nsmul_eq_mul])
    have hcR : ((S.filter fun v => χ v = 0).card : ℝ) + ((S.filter fun v => ¬χ v = 0).card : ℝ) = S.card := by
      exact_mod_cast card_filter_add_card_filter_not (s := S) (p := fun v => χ v = 0)
    change ∑ w ∈ S, sg χ w ≤ _ at ht; linarith
  by_contra! h
  let f (χ : Dual K V) := c χ * (t χ + (α / 2) * S.card)
  have hfn (χ : Dual K V) : 0 ≤ f χ := mul_nonneg (hcn χ) <| by
    by_cases hχ : χ = 0; · rw [hχ, ht0]; positivity
    · linarith [h χ hχ]
  have hsing : f 0 ≤ M * ((α / 2) * S.card) := by
    have := single_le_sum (f := f) (fun χ _ => hfn χ) (mem_univ (0 : Dual K V))
    simpa only [f, mul_add, sum_add_distrib, ← sum_mul, hsc, hst, zero_add] using this
  have hle : α * M * S.card ≤ f 0 :=
    (mul_le_mul_of_nonneg_right hc0 hcard.le).trans <| by
      change c 0 * S.card ≤ c 0 * (t 0 + (α / 2) * S.card)
      rw [ht0]; exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (by positivity)) (hcn 0)
  have hpos : 0 < (α / 2) * (M * S.card) := mul_pos (by positivity) (mul_pos hM hcard)
  linarith only [hsing, hpos, hle]

private lemma iter_rest (A : Finset G) (α : ℝ) (ha : 0 < α) (ha' : α ≤ 1)
    (hA : α * (Fintype.card G : ℝ) ≤ A.card) (i : ℕ) :
    ∃ W : Submodule K G, finrank K G - i ≤ finrank K W ∧
      ((miss A W).card : ℝ) ≤ Fintype.card G * ((1 - α / 2) / 2) ^ i := by
  have hr : 0 ≤ (1 - α / 2) / 2 := by linarith
  induction i with
  | zero =>
    refine ⟨⊤, by simp, ?_⟩
    simpa using (show ((miss A (⊤ : Submodule K G)).card : ℝ) ≤ Fintype.card G by
      exact_mod_cast (card_le_univ (s := miss A (⊤ : Submodule K G))).trans_eq
        (Fintype.card_congr (Submodule.topEquiv : (⊤ : Submodule K G) ≃ₗ[K] G).toEquiv))
  | succ i ih =>
    obtain ⟨W, hd, hs⟩ := ih
    by_cases h : (miss A W).Nonempty
    · obtain ⟨χ, hχ, hc⟩ := find_cut W.subtype A (miss A W) α ha hA h fun _ hv => (mem_filter.mp hv).2
      let W' : Submodule K G := (LinearMap.ker χ).map W.subtype
      have hrm : (miss A W').card = ((miss A W).filter fun v => χ v = 0).card := by
        have hle : W' ≤ W := fun _ hv => let ⟨w, _, e⟩ := Submodule.mem_map.mp hv; e ▸ w.2
        let e : W' ↪ W := ⟨fun v => ⟨v, hle v.2⟩, fun _ _ h => Subtype.ext (congrArg (fun w : W => (w : G)) h)⟩
        suffices (miss A W').map e = (miss A W).filter fun v => χ v = 0 by simpa only [card_map] using congrArg card this
        ext v; refine ⟨fun hv => ?_, fun hv => ?_⟩
        · obtain ⟨w, hw, rfl⟩ := mem_map.mp hv
          obtain ⟨u, hu, hwu⟩ := Submodule.mem_map.mp w.2
          exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hw).2⟩, (show e w = u from Subtype.ext hwu.symm) ▸ LinearMap.mem_ker.mp hu⟩
        · obtain ⟨hv, hχv⟩ := mem_filter.mp hv
          exact mem_map.mpr ⟨⟨v, Submodule.mem_map.mpr ⟨v, LinearMap.mem_ker.mpr hχv, rfl⟩⟩,
            mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hv).2⟩, Subtype.ext rfl⟩
      have hrk : finrank K W' + 1 = finrank K W := by
        obtain ⟨x, hx⟩ : ∃ x : W, χ x = 1 := by by_contra! h0; exact hχ (LinearMap.ext fun x => (z01 (χ x)).resolve_right (h0 x))
        have hsurj : Function.Surjective χ := fun y => (z01 y).elim (fun e => ⟨0, e ▸ map_zero χ⟩) (fun e => ⟨x, e ▸ hx⟩)
        have hdim := LinearMap.finrank_range_add_finrank_ker χ
        rw [LinearMap.range_eq_top.mpr hsurj, finrank_top, finrank_self] at hdim
        rwa [← (Submodule.equivMapOfInjective W.subtype Subtype.val_injective _).finrank_eq, add_comm]
      refine ⟨W', by omega, ?_⟩
      calc ((miss A W').card : ℝ) ≤ (1 - α / 2) / 2 * (miss A W).card := by rw [hrm]; exact hc
        _ ≤ (1 - α / 2) / 2 * (Fintype.card G * ((1 - α / 2) / 2) ^ i) := mul_le_mul_of_nonneg_left hs hr
        _ = _ := by rw [pow_succ]; ring
    · refine ⟨W, by omega, ?_⟩; rw [not_nonempty_iff_eq_empty.mp h, card_empty, Nat.cast_zero]; positivity

end DS51

open DS51

theorem OMA.solution : type_of% @Green51.green_51.lower := by
  intro α ha ha'
  obtain ⟨t, ht⟩ := exists_pow_lt_of_lt_one (by norm_num : (0 : ℝ) < 1 / 2) (show 1 - α / 2 < 1 by linarith)
  let B := t + 1
  have hB : 1 ≤ B := Nat.succ_pos _
  refine ⟨1 / (2 * (B : ℝ)), by positivity, ?_⟩
  filter_upwards [eventually_ge_atTop (2 * B)] with n hn
  have hNe : {maxCosetDim K (𝔽₂ n) ↑(A + A) | (A : Finset (𝔽₂ n)) (_h : A.dens ≥ α)}.Nonempty :=
    ⟨_, ⟨univ, by simpa using ha', rfl⟩⟩
  have hlow : n / B ≤ Green51.guaranteedMaxCosetDim n α := le_csInf hNe <| by
    rintro _ ⟨A, hA, rfl⟩
    let d := n / B
    have hd : 0 < d := Nat.div_pos (by omega : B ≤ n) (by omega)
    have hdle : d ≤ n := Nat.div_le_self n B
    have hBd : d * B ≤ n := Nat.div_mul_le_self n B
    have hExp : (B - 1) * d ≤ n - d := by
      have : (B - 1) * d + d = d * B := by rw [← Nat.add_one_mul, Nat.sub_add_cancel hB, mul_comm]
      omega
    have hU : α * (Fintype.card (𝔽₂ n) : ℝ) ≤ A.card :=
      (mul_le_mul_of_nonneg_right hA (by positivity)).trans_eq (nnratCast_dens_mul_natCast_card A)
    obtain ⟨W, hdim, hcard⟩ := iter_rest A α ha ha' hU (n - d)
    rw [finrank_pi, Fintype.card_fin] at hdim
    rw [show Fintype.card (𝔽₂ n) = 2 ^ n by simp [𝔽₂, 𝔽, ZMod.card], Nat.cast_pow, Nat.cast_ofNat] at hcard
    have hc : ((miss A W).card : ℝ) < 1 := calc
      _ ≤ (2 : ℝ) ^ n * ((1 - α / 2) / 2) ^ (n - d) := hcard
      _ = 2 ^ d * (1 - α / 2) ^ (n - d) := by
          rw [div_pow, show (2 : ℝ) ^ n = 2 ^ d * 2 ^ (n - d) by rw [← pow_add, Nat.add_sub_of_le hdle]]; field_simp
      _ ≤ 2 ^ d * (1 - α / 2) ^ ((B - 1) * d) := mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one (by linarith) (by linarith) hExp) (by positivity)
      _ = (2 * (1 - α / 2) ^ (B - 1)) ^ d := by rw [pow_mul, mul_pow]
      _ < 1 := by
          have hlt : 2 * (1 - α / 2) ^ (B - 1) < (1 : ℝ) := by simpa [B] using show 2 * (1 - α / 2) ^ t < 1 by linarith
          simpa using pow_lt_pow_left₀ hlt (mul_nonneg (by norm_num) (pow_nonneg (by linarith) _)) (Nat.ne_of_gt hd)
    have he : miss A W = ∅ := card_eq_zero.mp (by
      have : (miss A W).card < 1 := by exact_mod_cast hc
      omega)
    have hw : (W.toAffineSubspace : Set (𝔽₂ n)) ⊆ ↑(A + A) := fun x hx => not_not.mp fun hx' => by
      have hm : (⟨x, hx⟩ : W) ∈ miss A W := mem_miss.mpr fun hsum => hx' <| by
        obtain ⟨a, ha, b, hb, hab⟩ := (@mem_add (𝔽₂ n) (Classical.decEq _) _ A A x).mp hsum
        exact mem_add.mpr ⟨a, ha, b, hb, hab⟩
      simp [he] at hm
    have hmono := maxCosetDim_mono K (𝔽₂ n) hw
    rw [maxCosetDim_affineSubspace, Submodule.toAffineSubspace_direction] at hmono
    exact (by omega : d ≤ finrank K W).trans hmono
  have hdpos : 0 < n / B := Nat.div_pos (by omega : B ≤ n) (by omega)
  have hsmallN : n ≤ 2 * (B * (n / B)) := by
    have := Nat.mod_lt n (by omega : 0 < B)
    have := Nat.mod_add_div n B
    have : B ≤ B * (n / B) := by simpa using Nat.mul_le_mul_left B hdpos
    omega
  have hsmall : (n : ℝ) ≤ 2 * ((B : ℝ) * ((n / B : ℕ) : ℝ)) := by exact_mod_cast hsmallN
  refine le_trans (b := ((n / B : ℕ) : ℝ)) ?_ (by exact_mod_cast hlow)
  rw [one_div, inv_mul_eq_div, div_le_iff₀ (by positivity : 0 < 2 * (B : ℝ))]; linarith
end
