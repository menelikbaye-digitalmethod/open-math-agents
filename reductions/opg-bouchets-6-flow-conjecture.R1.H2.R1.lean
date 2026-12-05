import OMAReductions.R_opg_bouchets_6_flow_conjecture_R1
import Mathlib

/-!
Bouchet's `6`-flow conjecture for non-orientable bidirected multigraphs: `|V| = 2` and twin-edge bundles.

-- Credit: @lzvxck

Proves `OMA.R_opg_bouchets_6_flow_conjecture_R1.H2` unconditionally for all `2`-vertex bidirected
multigraphs (`Fintype.card V = 2`, via a `6`-branch zero/nonzero sign-preserving compression into a
nowhere-zero `4`-flow) and for all bidirected multigraphs on arbitrary `|V|` where every edge has an
identical-signature twin, splitting `3 ≤ |V|` with a twin-free edge into `|V| = 3` (`H1`) and `4 ≤ |V|` (`H2`).
-/

namespace OMA.R_opg_bouchets_6_flow_conjecture_R1_H2_R1

open OMA.S_opg_bouchets_6_flow_conjecture

-- Credit: @lzvxck
lemma conservation_eq (V E : Type) [Fintype E] [DecidableEq V]
    (src tgt : E → V) (inSrc inTgt : E → Bool) (φ : E → ℤ) (v : V) :
    (∑ e ∈ Finset.univ.filter (fun e => src e = v), sgn (inSrc e) * φ e) +
      (∑ e ∈ Finset.univ.filter (fun e => tgt e = v), sgn (inTgt e) * φ e) =
    ∑ e : E, ((if src e = v then sgn (inSrc e) else 0) +
      (if tgt e = v then sgn (inTgt e) else 0)) * φ e := by
  have hsrc : (∑ e ∈ Finset.univ.filter (fun e => src e = v), sgn (inSrc e) * φ e) =
      ∑ e : E, (if src e = v then sgn (inSrc e) else 0) * φ e := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun e _ => ?_
    split_ifs <;> ring
  have htgt : (∑ e ∈ Finset.univ.filter (fun e => tgt e = v), sgn (inTgt e) * φ e) =
      ∑ e : E, (if tgt e = v then sgn (inTgt e) else 0) * φ e := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun e _ => ?_
    split_ifs <;> ring
  rw [hsrc, htgt, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun e _ => ?_
  ring

lemma sum_pair_alt (m : ℕ) (u₀ u₁ : ℤ) :
    (∑ i : Fin (2 * m + 2),
      if i.val = 0 then u₀
      else if i.val = 1 then u₁
      else if Even i.val then (1 : ℤ) else -1) = u₀ + u₁ := by
  let f : ℕ → ℤ := fun q =>
    if q = 0 then u₀ else if q = 1 then u₁ else if Even q then 1 else -1
  change (∑ i : Fin (2 * m + 2), f i.val) = u₀ + u₁
  induction m with
  | zero =>
    rw [Fin.sum_univ_two]
    simp [f]
  | succ m ih =>
    rw [show 2 * (m + 1) + 2 = (2 * m + 2 + 1) + 1 by omega,
      Fin.sum_univ_castSucc, Fin.sum_univ_castSucc]
    simp only [Fin.val_castSucc, Fin.val_last]
    rw [ih]
    have hf1 : f (2 * m + 2) = 1 := by
      have h1 : 2 * m + 2 ≠ 1 := by omega
      have hev : Even (2 * m + 2) := ⟨m + 1, by omega⟩
      simp [f, h1, hev]
    have hf2 : f (2 * m + 2 + 1) = -1 := by
      have hnev : ¬ Even (2 * m + 2 + 1) := by
        rw [Nat.not_even_iff_odd]
        exact ⟨m + 1, by omega⟩
      simp [f, hnev]
    rw [hf1, hf2]
    ring

lemma sum_triple_alt (m : ℕ) (u₀ u₁ u₂ : ℤ) :
    (∑ i : Fin (2 * m + 3),
      if i.val = 0 then u₀
      else if i.val = 1 then u₁
      else if i.val = 2 then u₂
      else if Odd i.val then (1 : ℤ) else -1) = u₀ + u₁ + u₂ := by
  let f : ℕ → ℤ := fun q =>
    if q = 0 then u₀ else if q = 1 then u₁ else if q = 2 then u₂
    else if Odd q then 1 else -1
  change (∑ i : Fin (2 * m + 3), f i.val) = u₀ + u₁ + u₂
  induction m with
  | zero =>
    rw [Fin.sum_univ_three]
    simp [f]
  | succ m ih =>
    rw [show 2 * (m + 1) + 3 = (2 * m + 3 + 1) + 1 by omega,
      Fin.sum_univ_castSucc, Fin.sum_univ_castSucc]
    simp only [Fin.val_castSucc, Fin.val_last]
    rw [ih]
    have hf1 : f (2 * m + 3) = 1 := by
      have h1 : 2 * m + 3 ≠ 1 := by omega
      have h2 : 2 * m + 3 ≠ 2 := by omega
      have hodd : Odd (2 * m + 3) := ⟨m + 1, by omega⟩
      simp [f, h1, h2, hodd]
    have hf2 : f (2 * m + 3 + 1) = -1 := by
      have h2 : 2 * m + 3 + 1 ≠ 2 := by omega
      have hnodd : ¬ Odd (2 * m + 3 + 1) := by
        rw [Nat.not_odd_iff_even]
        exact ⟨m + 2, by omega⟩
      simp [f, h2, hnodd]
    rw [hf1, hf2]
    ring

lemma realize_sum_fin (b : ℕ) (t : ℤ)
    (ht : -3 ≤ t ∧ t ≤ 3) (hb0 : b = 0 → t = 0) (hb1 : b = 1 → t ≠ 0) :
    ∃ w : Fin b → ℤ, (∀ i : Fin b, w i ≠ 0 ∧ |w i| < (6 : ℕ)) ∧ (∑ i : Fin b, w i) = t := by
  rcases (show b = 0 ∨ b = 1 ∨ 2 ≤ b by omega) with rfl | rfl | hb2
  · refine ⟨Fin.elim0, fun i => Fin.elim0 i, ?_⟩
    simp [hb0 rfl]
  · have htnz : t ≠ 0 := hb1 rfl
    refine ⟨fun _ => t, fun _ => ⟨htnz, ?_⟩, by simp⟩
    change |t| < (6 : ℤ)
    rw [abs_lt]
    omega
  · by_cases hev : Even b
    · obtain ⟨k, hk⟩ := hev
      obtain ⟨m, rfl⟩ : ∃ m : ℕ, k = m + 1 := ⟨k - 1, by omega⟩
      have hb_eq : b = 2 * m + 2 := by omega
      have hpair : ∃ u₀ u₁ : ℤ,
          (u₀ ≠ 0 ∧ |u₀| < (6 : ℕ)) ∧ (u₁ ≠ 0 ∧ |u₁| < (6 : ℕ)) ∧ u₀ + u₁ = t := by
        rcases (show t = -3 ∨ t = -2 ∨ t = -1 ∨ t = 0 ∨ t = 1 ∨ t = 2 ∨ t = 3 by omega) with
          rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · exact ⟨-2, -1, by decide⟩
        · exact ⟨-1, -1, by decide⟩
        · exact ⟨-2, 1, by decide⟩
        · exact ⟨1, -1, by decide⟩
        · exact ⟨2, -1, by decide⟩
        · exact ⟨1, 1, by decide⟩
        · exact ⟨2, 1, by decide⟩
      rcases hpair with ⟨u₀, u₁, hu₀, hu₁, hsum⟩
      let g : Fin (2 * m + 2) → ℤ := fun i =>
        if i.val = 0 then u₀
        else if i.val = 1 then u₁
        else if Even i.val then 1 else -1
      let w : Fin b → ℤ := fun i => g (finCongr hb_eq i)
      refine ⟨w, fun i => ?_, ?_⟩
      · dsimp only [w, g]
        split_ifs
        · exact hu₀
        · exact hu₁
        · exact ⟨by decide, by decide⟩
        · exact ⟨by decide, by decide⟩
      · have hfin : (∑ i : Fin b, w i) = ∑ j : Fin (2 * m + 2), g j :=
          Fintype.sum_equiv (finCongr hb_eq) w g (fun _ => rfl)
        rw [hfin]
        exact (sum_pair_alt m u₀ u₁).trans hsum
    · obtain ⟨k, hk⟩ := Nat.not_even_iff_odd.mp hev
      obtain ⟨m, rfl⟩ : ∃ m : ℕ, k = m + 1 := ⟨k - 1, by omega⟩
      have hb_eq : b = 2 * m + 3 := by omega
      have htriple : ∃ u₀ u₁ u₂ : ℤ,
          (u₀ ≠ 0 ∧ |u₀| < (6 : ℕ)) ∧ (u₁ ≠ 0 ∧ |u₁| < (6 : ℕ)) ∧
          (u₂ ≠ 0 ∧ |u₂| < (6 : ℕ)) ∧ u₀ + u₁ + u₂ = t := by
        rcases (show t = -3 ∨ t = -2 ∨ t = -1 ∨ t = 0 ∨ t = 1 ∨ t = 2 ∨ t = 3 by omega) with
          rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · exact ⟨-1, -1, -1, by decide⟩
        · exact ⟨-2, -1, 1, by decide⟩
        · exact ⟨-1, -1, 1, by decide⟩
        · exact ⟨1, 1, -2, by decide⟩
        · exact ⟨1, 1, -1, by decide⟩
        · exact ⟨2, 1, -1, by decide⟩
        · exact ⟨1, 1, 1, by decide⟩
      rcases htriple with ⟨u₀, u₁, u₂, hu₀, hu₁, hu₂, hsum⟩
      let g : Fin (2 * m + 3) → ℤ := fun i =>
        if i.val = 0 then u₀
        else if i.val = 1 then u₁
        else if i.val = 2 then u₂
        else if Odd i.val then 1 else -1
      let w : Fin b → ℤ := fun i => g (finCongr hb_eq i)
      refine ⟨w, fun i => ?_, ?_⟩
      · dsimp only [w, g]
        split_ifs
        · exact hu₀
        · exact hu₁
        · exact hu₂
        · exact ⟨by decide, by decide⟩
        · exact ⟨by decide, by decide⟩
      · have hfin : (∑ i : Fin b, w i) = ∑ j : Fin (2 * m + 3), g j :=
          Fintype.sum_equiv (finCongr hb_eq) w g (fun _ => rfl)
        rw [hfin]
        exact (sum_triple_alt m u₀ u₁ u₂).trans hsum

lemma realize_signed_finset (E : Type) [Fintype E]
    (S : Finset E) (σ : E → ℤ) (t : ℤ)
    (hσ : ∀ e ∈ S, σ e = 1 ∨ σ e = -1)
    (ht : -3 ≤ t ∧ t ≤ 3) (h0 : S.card = 0 → t = 0) (h1 : S.card = 1 → t ≠ 0) :
    ∃ ψ : E → ℤ,
      (∀ e ∈ S, ψ e ≠ 0 ∧ |ψ e| < (6 : ℕ)) ∧
      (∀ e ∉ S, ψ e = 0) ∧
      (∑ e ∈ S, σ e * ψ e) = t := by
  classical
  obtain ⟨w, hw_ok, hw_sum⟩ := realize_sum_fin S.card t ht h0 h1
  let eFin : S ≃ Fin S.card := (Fintype.equivFin S).trans (finCongr (Fintype.card_coe S))
  let ψ : E → ℤ := fun e => if h : e ∈ S then σ e * w (eFin ⟨e, h⟩) else 0
  refine ⟨ψ, fun e he => ?_, fun e he => dif_neg he, ?_⟩
  · dsimp only [ψ]
    rw [dif_pos he]
    rcases hσ e he with hs1 | hs_1
    · rw [hs1, one_mul]
      exact hw_ok _
    · rw [hs_1]
      refine ⟨mul_ne_zero (by decide) (hw_ok _).1, ?_⟩
      rw [abs_mul, show |(-1 : ℤ)| = 1 by decide, one_mul]
      exact (hw_ok _).2
  · rw [← Finset.sum_attach S]
    have hterm : ∀ x : S, σ x.1 * ψ x.1 = w (eFin x) := by
      intro x
      dsimp only [ψ]
      rw [dif_pos x.2, ← mul_assoc]
      rcases hσ x.1 x.2 with hs1 | hs_1
      · rw [hs1]; ring
      · rw [hs_1]; ring
    simp_rw [hterm]
    exact (Fintype.sum_equiv eFin _ w (fun _ => rfl)).trans hw_sum

lemma twin_bundle_six_flow (V E : Type) [Fintype V] [DecidableEq V] [Fintype E]
    (src tgt : E → V) (inSrc inTgt : E → Bool)
    (htwin : ¬ ∃ e : E, ∀ e' : E, e' ≠ e →
      ¬ (src e' = src e ∧ tgt e' = tgt e ∧ inSrc e' = inSrc e ∧ inTgt e' = inTgt e)) :
    ∃ ψ : E → ℤ, IsNowhereZeroFlow src tgt inSrc inTgt 6 ψ := by
  classical
  let sig : E → V × V × Bool × Bool := fun e => (src e, tgt e, inSrc e, inTgt e)
  let I : Finset (V × V × Bool × Bool) := Finset.univ.image sig
  let B : V × V × Bool × Bool → Finset E := fun s => Finset.univ.filter (fun e => sig e = s)
  have hB_ne1 : ∀ s : V × V × Bool × Bool, (B s).card ≠ 1 := by
    intro s hs1
    obtain ⟨e₀, he₀⟩ := Finset.card_eq_one.mp hs1
    have he₀_mem : e₀ ∈ B s := he₀ ▸ Finset.mem_singleton_self e₀
    have he₀_sig : sig e₀ = s := (Finset.mem_filter.mp he₀_mem).2
    have hex : ∃ e' : E, e' ≠ e₀ ∧ sig e' = sig e₀ := by
      by_contra hno
      apply htwin
      refine ⟨e₀, fun e' hne htuple => hno ⟨e', hne, ?_⟩⟩
      exact Prod.ext htuple.1 (Prod.ext htuple.2.1 (Prod.ext htuple.2.2.1 htuple.2.2.2))
    obtain ⟨e', hne', hsig'⟩ := hex
    have he'_mem : e' ∈ B s := Finset.mem_filter.mpr ⟨Finset.mem_univ e', hsig'.trans he₀_sig⟩
    exact hne' (Finset.mem_singleton.mp (he₀ ▸ he'_mem))
  have hexF : ∀ s : V × V × Bool × Bool,
      ∃ ψs : E → ℤ,
        (∀ e ∈ B s, ψs e ≠ 0 ∧ |ψs e| < (6 : ℕ)) ∧
        (∀ e ∉ B s, ψs e = 0) ∧
        (∑ e ∈ B s, (1 : ℤ) * ψs e) = 0 :=
    fun s => realize_signed_finset E (B s) (fun _ => 1) 0
      (fun _ _ => Or.inl rfl) ⟨by decide, by decide⟩ (fun _ => rfl) (fun h1 => absurd h1 (hB_ne1 s))
  let ψF : V × V × Bool × Bool → E → ℤ := fun s => Classical.choose (hexF s)
  have hψF : ∀ s : V × V × Bool × Bool,
      (∀ e ∈ B s, ψF s e ≠ 0 ∧ |ψF s e| < (6 : ℕ)) ∧
      (∀ e ∉ B s, ψF s e = 0) ∧
      (∑ e ∈ B s, (1 : ℤ) * ψF s e) = 0 :=
    fun s => Classical.choose_spec (hexF s)
  let ψ : E → ℤ := fun e => ∑ s ∈ I, ψF s e
  have hψ_eval : ∀ e : E, ψ e = ψF (sig e) e := by
    intro e
    refine Finset.sum_eq_single (sig e) (fun s _ hs => ?_) (fun hnot => ?_)
    · refine (hψF s).2.1 e (fun hm => hs ?_)
      exact (Finset.mem_filter.mp hm).2.symm
    · exact absurd (Finset.mem_image_of_mem sig (Finset.mem_univ e)) hnot
  refine ⟨ψ, fun e => ?_, fun v => ?_⟩
  · rw [hψ_eval e]
    exact (hψF (sig e)).1 e (Finset.mem_filter.mpr ⟨Finset.mem_univ e, rfl⟩)
  · rw [conservation_eq]
    have hexpand : (∑ e : E,
          ((if src e = v then sgn (inSrc e) else 0) +
            (if tgt e = v then sgn (inTgt e) else 0)) * ψ e) =
        ∑ s ∈ I, ∑ e : E,
          ((if src e = v then sgn (inSrc e) else 0) +
            (if tgt e = v then sgn (inTgt e) else 0)) * ψF s e := by
      simp_rw [ψ, Finset.mul_sum]
      exact Finset.sum_comm
    rw [hexpand]
    refine Finset.sum_eq_zero fun s _ => ?_
    have hsub : (∑ e : E,
          ((if src e = v then sgn (inSrc e) else 0) +
            (if tgt e = v then sgn (inTgt e) else 0)) * ψF s e) =
        ∑ e ∈ B s,
          ((if src e = v then sgn (inSrc e) else 0) +
            (if tgt e = v then sgn (inTgt e) else 0)) * ψF s e :=
      (Finset.sum_subset (Finset.subset_univ (B s))
        (fun e _ he => by rw [(hψF s).2.1 e he, mul_zero])).symm
    rw [hsub]
    let cs : ℤ := (if s.1 = v then sgn s.2.2.1 else 0) + (if s.2.1 = v then sgn s.2.2.2 else 0)
    have hconst : ∀ e ∈ B s,
        ((if src e = v then sgn (inSrc e) else 0) +
          (if tgt e = v then sgn (inTgt e) else 0)) * ψF s e = cs * ((1 : ℤ) * ψF s e) := by
      intro e he
      have hsig_eq : sig e = s := (Finset.mem_filter.mp he).2
      have h1 : src e = s.1 := congrArg Prod.fst hsig_eq
      have h2 : tgt e = s.2.1 := congrArg (fun x => x.2.1) hsig_eq
      have h3 : inSrc e = s.2.2.1 := congrArg (fun x => x.2.2.1) hsig_eq
      have h4 : inTgt e = s.2.2.2 := congrArg (fun x => x.2.2.2) hsig_eq
      dsimp only [cs]
      rw [h1, h2, h3, h4, one_mul]
    rw [Finset.sum_congr rfl hconst, ← Finset.mul_sum, (hψF s).2.2, mul_zero]

lemma fin2_six_flow (E : Type) [Fintype E]
    (src tgt : E → Fin 2) (inSrc inTgt : E → Bool)
    (k : ℕ) (φ : E → ℤ) (hflow : IsNowhereZeroFlow src tgt inSrc inTgt k φ) :
    ∃ ψ : E → ℤ, IsNowhereZeroFlow src tgt inSrc inTgt 6 ψ := by
  let kind4 : Fin 2 → Fin 2 → Bool → Bool → Fin 5 := fun s t bs bt =>
    let a : ℤ := (if s = 0 then sgn bs else 0) + (if t = 0 then sgn bt else 0)
    let b : ℤ := (if s = 1 then sgn bs else 0) + (if t = 1 then sgn bt else 0)
    if a = 0 ∧ b = 0 then 4
    else if b = 0 then 0
    else if a = 0 then 1
    else if b = -a then 2
    else 3
  let orient4 : Fin 2 → Fin 2 → Bool → Bool → ℤ := fun s t bs bt =>
    let a : ℤ := (if s = 0 then sgn bs else 0) + (if t = 0 then sgn bt else 0)
    let b : ℤ := (if s = 1 then sgn bs else 0) + (if t = 1 then sgn bt else 0)
    if a = 0 ∧ b = 0 then 1
    else if b = 0 then (if 0 < a then 1 else -1)
    else if a = 0 then (if 0 < b then 1 else -1)
    else a
  let coef2 : Fin 5 → Fin 2 → ℤ := fun j v =>
    if j = 0 then (if v = 0 then 2 else 0)
    else if j = 1 then (if v = 0 then 0 else 2)
    else if j = 2 then (if v = 0 then 1 else -1)
    else if j = 3 then 1
    else 0
  have horient_pm : ∀ (s t : Fin 2) (bs bt : Bool),
      orient4 s t bs bt = 1 ∨ orient4 s t bs bt = -1 := by decide
  have hcoef_eq : ∀ (s t : Fin 2) (bs bt : Bool) (v : Fin 2),
      (if s = v then sgn bs else 0) + (if t = v then sgn bt else 0) =
        coef2 (kind4 s t bs bt) v * orient4 s t bs bt := by decide
  let kindE : E → Fin 5 := fun e => kind4 (src e) (tgt e) (inSrc e) (inTgt e)
  let σ : E → ℤ := fun e => orient4 (src e) (tgt e) (inSrc e) (inTgt e)
  have hσ_pm : ∀ e : E, σ e = 1 ∨ σ e = -1 :=
    fun e => horient_pm (src e) (tgt e) (inSrc e) (inTgt e)
  let B : Fin 5 → Finset E := fun j => Finset.univ.filter (fun e => kindE e = j)
  have hdecomp : ∀ (ψ : E → ℤ) (v : Fin 2),
      (∑ e : E,
        ((if src e = v then sgn (inSrc e) else 0) +
          (if tgt e = v then sgn (inTgt e) else 0)) * ψ e) =
        ∑ j : Fin 5, coef2 j v * (∑ e ∈ B j, σ e * ψ e) := by
    intro ψ v
    have hrhs : (∑ j : Fin 5, coef2 j v * (∑ e ∈ B j, σ e * ψ e)) =
        ∑ e : E, ∑ j : Fin 5, if kindE e = j then coef2 j v * (σ e * ψ e) else 0 := by
      have hstep : ∀ j : Fin 5,
          coef2 j v * (∑ e ∈ B j, σ e * ψ e) =
            ∑ e : E, if kindE e = j then coef2 j v * (σ e * ψ e) else 0 := by
        intro j
        rw [Finset.mul_sum, Finset.sum_filter]
      simp_rw [hstep]
      exact Finset.sum_comm
    rw [hrhs]
    refine Finset.sum_congr rfl fun e _ => ?_
    rw [Finset.sum_ite_eq Finset.univ (kindE e) (fun j => coef2 j v * (σ e * ψ e)),
      if_pos (Finset.mem_univ _), ← mul_assoc, ← hcoef_eq (src e) (tgt e) (inSrc e) (inTgt e) v]
  let X₀ : ℤ := ∑ e ∈ B 0, σ e * φ e
  let X₁ : ℤ := ∑ e ∈ B 1, σ e * φ e
  let Y_D : ℤ := ∑ e ∈ B 2, σ e * φ e
  let Y_S : ℤ := ∑ e ∈ B 3, σ e * φ e
  have hcons0 : 2 * X₀ + Y_D + Y_S = 0 := by
    have h0 := hflow.2 0
    rw [conservation_eq, hdecomp φ 0, Fin.sum_univ_five] at h0
    dsimp only [coef2] at h0
    norm_num at h0
    omega
  have hcons1 : 2 * X₁ - Y_D + Y_S = 0 := by
    have h1 := hflow.2 1
    rw [conservation_eq, hdecomp φ 1, Fin.sum_univ_five] at h1
    dsimp only [coef2] at h1
    norm_num at h1
    omega
  have hYD : Y_D = X₁ - X₀ := by omega
  have hYS : Y_S = -(X₀ + X₁) := by omega
  have hB_zero : ∀ j : Fin 5, (B j).card = 0 → (∑ e ∈ B j, σ e * φ e) = 0 := by
    intro j hj0
    rw [Finset.card_eq_zero.mp hj0]
    simp
  have hB_one : ∀ j : Fin 5, (B j).card = 1 → (∑ e ∈ B j, σ e * φ e) ≠ 0 := by
    intro j hj1
    obtain ⟨e₀, he₀⟩ := Finset.card_eq_one.mp hj1
    rw [he₀, Finset.sum_singleton]
    rcases hσ_pm e₀ with hs1 | hs_1
    · rw [hs1, one_mul]
      exact (hflow.1 e₀).1
    · rw [hs_1]
      exact mul_ne_zero (by decide) (hflow.1 e₀).1
  let pair : ℤ × ℤ :=
    if X₀ = 0 ∧ X₁ = 0 then (0, 0)
    else if X₀ = 0 then (0, 1)
    else if X₁ = 0 then (1, 0)
    else if X₁ = X₀ then (1, 1)
    else if X₁ = -X₀ then (1, -1)
    else (2, 1)
  let x₀ : ℤ := pair.1
  let x₁ : ℤ := pair.2
  let yD : ℤ := x₁ - x₀
  let yS : ℤ := -(x₀ + x₁)
  have hx₀_iff : x₀ = 0 ↔ X₀ = 0 := by
    dsimp only [x₀, pair]; split_ifs <;> omega
  have hx₁_iff : x₁ = 0 ↔ X₁ = 0 := by
    dsimp only [x₁, pair]; split_ifs <;> omega
  have hyD_iff : yD = 0 ↔ Y_D = 0 := by
    rw [hYD]; dsimp only [yD, x₀, x₁, pair]; split_ifs <;> omega
  have hyS_iff : yS = 0 ↔ Y_S = 0 := by
    rw [hYS]; dsimp only [yS, x₀, x₁, pair]; split_ifs <;> omega
  have hx₀_bdd : -3 ≤ x₀ ∧ x₀ ≤ 3 := by dsimp only [x₀, pair]; split_ifs <;> omega
  have hx₁_bdd : -3 ≤ x₁ ∧ x₁ ≤ 3 := by dsimp only [x₁, pair]; split_ifs <;> omega
  have hyD_bdd : -3 ≤ yD ∧ yD ≤ 3 := by dsimp only [yD, x₀, x₁, pair]; split_ifs <;> omega
  have hyS_bdd : -3 ≤ yS ∧ yS ≤ 3 := by dsimp only [yS, x₀, x₁, pair]; split_ifs <;> omega
  obtain ⟨ψ₀, hψ₀_ok, hψ₀_out, hψ₀_sum⟩ := realize_signed_finset E (B 0) σ x₀
    (fun e _ => hσ_pm e) hx₀_bdd
    (fun hc0 => hx₀_iff.mpr (hB_zero 0 hc0))
    (fun hc1 h0 => hB_one 0 hc1 (hx₀_iff.mp h0))
  obtain ⟨ψ₁, hψ₁_ok, hψ₁_out, hψ₁_sum⟩ := realize_signed_finset E (B 1) σ x₁
    (fun e _ => hσ_pm e) hx₁_bdd
    (fun hc0 => hx₁_iff.mpr (hB_zero 1 hc0))
    (fun hc1 h0 => hB_one 1 hc1 (hx₁_iff.mp h0))
  obtain ⟨ψ₂, hψ₂_ok, hψ₂_out, hψ₂_sum⟩ := realize_signed_finset E (B 2) σ yD
    (fun e _ => hσ_pm e) hyD_bdd
    (fun hc0 => hyD_iff.mpr (hB_zero 2 hc0))
    (fun hc1 h0 => hB_one 2 hc1 (hyD_iff.mp h0))
  obtain ⟨ψ₃, hψ₃_ok, hψ₃_out, hψ₃_sum⟩ := realize_signed_finset E (B 3) σ yS
    (fun e _ => hσ_pm e) hyS_bdd
    (fun hc0 => hyS_iff.mpr (hB_zero 3 hc0))
    (fun hc1 h0 => hB_one 3 hc1 (hyS_iff.mp h0))
  let ψ₄ : E → ℤ := fun e => if kindE e = 4 then 1 else 0
  let ψ : E → ℤ := fun e => ψ₀ e + ψ₁ e + ψ₂ e + ψ₃ e + ψ₄ e
  have hmem_B : ∀ (e : E) (j : Fin 5), e ∈ B j ↔ kindE e = j := by
    intro e j
    simp [B]
  have hfin5 : ∀ j : Fin 5, j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 := by decide
  refine ⟨ψ, fun e => ?_, fun v => ?_⟩
  · rcases hfin5 (kindE e) with hk0 | hk1 | hk2 | hk3 | hk4
    · have hm0 : e ∈ B 0 := (hmem_B e 0).mpr hk0
      have hn1 : e ∉ B 1 := by rw [hmem_B, hk0]; decide
      have hn2 : e ∉ B 2 := by rw [hmem_B, hk0]; decide
      have hn3 : e ∉ B 3 := by rw [hmem_B, hk0]; decide
      have hn4 : kindE e ≠ 4 := by rw [hk0]; decide
      have heq : ψ e = ψ₀ e := by
        dsimp only [ψ, ψ₄]
        rw [hψ₁_out e hn1, hψ₂_out e hn2, hψ₃_out e hn3, if_neg hn4]
        ring
      rw [heq]
      exact hψ₀_ok e hm0
    · have hm1 : e ∈ B 1 := (hmem_B e 1).mpr hk1
      have hn0 : e ∉ B 0 := by rw [hmem_B, hk1]; decide
      have hn2 : e ∉ B 2 := by rw [hmem_B, hk1]; decide
      have hn3 : e ∉ B 3 := by rw [hmem_B, hk1]; decide
      have hn4 : kindE e ≠ 4 := by rw [hk1]; decide
      have heq : ψ e = ψ₁ e := by
        dsimp only [ψ, ψ₄]
        rw [hψ₀_out e hn0, hψ₂_out e hn2, hψ₃_out e hn3, if_neg hn4]
        ring
      rw [heq]
      exact hψ₁_ok e hm1
    · have hm2 : e ∈ B 2 := (hmem_B e 2).mpr hk2
      have hn0 : e ∉ B 0 := by rw [hmem_B, hk2]; decide
      have hn1 : e ∉ B 1 := by rw [hmem_B, hk2]; decide
      have hn3 : e ∉ B 3 := by rw [hmem_B, hk2]; decide
      have hn4 : kindE e ≠ 4 := by rw [hk2]; decide
      have heq : ψ e = ψ₂ e := by
        dsimp only [ψ, ψ₄]
        rw [hψ₀_out e hn0, hψ₁_out e hn1, hψ₃_out e hn3, if_neg hn4]
        ring
      rw [heq]
      exact hψ₂_ok e hm2
    · have hm3 : e ∈ B 3 := (hmem_B e 3).mpr hk3
      have hn0 : e ∉ B 0 := by rw [hmem_B, hk3]; decide
      have hn1 : e ∉ B 1 := by rw [hmem_B, hk3]; decide
      have hn2 : e ∉ B 2 := by rw [hmem_B, hk3]; decide
      have hn4 : kindE e ≠ 4 := by rw [hk3]; decide
      have heq : ψ e = ψ₃ e := by
        dsimp only [ψ, ψ₄]
        rw [hψ₀_out e hn0, hψ₁_out e hn1, hψ₂_out e hn2, if_neg hn4]
        ring
      rw [heq]
      exact hψ₃_ok e hm3
    · have hn0 : e ∉ B 0 := by rw [hmem_B, hk4]; decide
      have hn1 : e ∉ B 1 := by rw [hmem_B, hk4]; decide
      have hn2 : e ∉ B 2 := by rw [hmem_B, hk4]; decide
      have hn3 : e ∉ B 3 := by rw [hmem_B, hk4]; decide
      have heq : ψ e = 1 := by
        dsimp only [ψ, ψ₄]
        rw [hψ₀_out e hn0, hψ₁_out e hn1, hψ₂_out e hn2, hψ₃_out e hn3, if_pos hk4]
        ring
      rw [heq]
      exact ⟨by decide, by decide⟩
  · have hsum0 : (∑ e ∈ B 0, σ e * ψ e) = x₀ := by
      have hcongr : ∀ e ∈ B 0, σ e * ψ e = σ e * ψ₀ e := by
        intro e he
        have hk0 : kindE e = 0 := (hmem_B e 0).mp he
        have hn1 : e ∉ B 1 := by rw [hmem_B, hk0]; decide
        have hn2 : e ∉ B 2 := by rw [hmem_B, hk0]; decide
        have hn3 : e ∉ B 3 := by rw [hmem_B, hk0]; decide
        have hn4 : kindE e ≠ 4 := by rw [hk0]; decide
        dsimp only [ψ, ψ₄]
        rw [hψ₁_out e hn1, hψ₂_out e hn2, hψ₃_out e hn3, if_neg hn4]
        ring
      rw [Finset.sum_congr rfl hcongr, hψ₀_sum]
    have hsum1 : (∑ e ∈ B 1, σ e * ψ e) = x₁ := by
      have hcongr : ∀ e ∈ B 1, σ e * ψ e = σ e * ψ₁ e := by
        intro e he
        have hk1 : kindE e = 1 := (hmem_B e 1).mp he
        have hn0 : e ∉ B 0 := by rw [hmem_B, hk1]; decide
        have hn2 : e ∉ B 2 := by rw [hmem_B, hk1]; decide
        have hn3 : e ∉ B 3 := by rw [hmem_B, hk1]; decide
        have hn4 : kindE e ≠ 4 := by rw [hk1]; decide
        dsimp only [ψ, ψ₄]
        rw [hψ₀_out e hn0, hψ₂_out e hn2, hψ₃_out e hn3, if_neg hn4]
        ring
      rw [Finset.sum_congr rfl hcongr, hψ₁_sum]
    have hsum2 : (∑ e ∈ B 2, σ e * ψ e) = yD := by
      have hcongr : ∀ e ∈ B 2, σ e * ψ e = σ e * ψ₂ e := by
        intro e he
        have hk2 : kindE e = 2 := (hmem_B e 2).mp he
        have hn0 : e ∉ B 0 := by rw [hmem_B, hk2]; decide
        have hn1 : e ∉ B 1 := by rw [hmem_B, hk2]; decide
        have hn3 : e ∉ B 3 := by rw [hmem_B, hk2]; decide
        have hn4 : kindE e ≠ 4 := by rw [hk2]; decide
        dsimp only [ψ, ψ₄]
        rw [hψ₀_out e hn0, hψ₁_out e hn1, hψ₃_out e hn3, if_neg hn4]
        ring
      rw [Finset.sum_congr rfl hcongr, hψ₂_sum]
    have hsum3 : (∑ e ∈ B 3, σ e * ψ e) = yS := by
      have hcongr : ∀ e ∈ B 3, σ e * ψ e = σ e * ψ₃ e := by
        intro e he
        have hk3 : kindE e = 3 := (hmem_B e 3).mp he
        have hn0 : e ∉ B 0 := by rw [hmem_B, hk3]; decide
        have hn1 : e ∉ B 1 := by rw [hmem_B, hk3]; decide
        have hn2 : e ∉ B 2 := by rw [hmem_B, hk3]; decide
        have hn4 : kindE e ≠ 4 := by rw [hk3]; decide
        dsimp only [ψ, ψ₄]
        rw [hψ₀_out e hn0, hψ₁_out e hn1, hψ₂_out e hn2, if_neg hn4]
        ring
      rw [Finset.sum_congr rfl hcongr, hψ₃_sum]
    have hc0 : coef2 0 0 = 2 ∧ coef2 1 0 = 0 ∧ coef2 2 0 = 1 ∧ coef2 3 0 = 1 ∧ coef2 4 0 = 0 := by
      decide
    have hc1 : coef2 0 1 = 0 ∧ coef2 1 1 = 2 ∧ coef2 2 1 = -1 ∧ coef2 3 1 = 1 ∧ coef2 4 1 = 0 := by
      decide
    rw [conservation_eq, hdecomp ψ v, Fin.sum_univ_five, hsum0, hsum1, hsum2, hsum3]
    have hv01 : v = 0 ∨ v = 1 := by fin_cases v <;> simp
    rcases hv01 with rfl | rfl
    · rw [hc0.1, hc0.2.1, hc0.2.2.1, hc0.2.2.2.1, hc0.2.2.2.2]
      dsimp only [yD, yS]
      ring
    · rw [hc1.1, hc1.2.1, hc1.2.2.1, hc1.2.2.2.1, hc1.2.2.2.2]
      dsimp only [yD, yS]
      ring

lemma card_two_six_flow (V E : Type) [Fintype V] [DecidableEq V] [Fintype E]
    (src tgt : E → V) (inSrc inTgt : E → Bool)
    (hcard2 : Fintype.card V = 2)
    (k : ℕ) (φ : E → ℤ) (hflow : IsNowhereZeroFlow src tgt inSrc inTgt k φ) :
    ∃ ψ : E → ℤ, IsNowhereZeroFlow src tgt inSrc inTgt 6 ψ := by
  let eV : V ≃ Fin 2 := Fintype.equivFinOfCardEq hcard2
  let src' : E → Fin 2 := fun e => eV (src e)
  let tgt' : E → Fin 2 := fun e => eV (tgt e)
  have hflow' : IsNowhereZeroFlow src' tgt' inSrc inTgt k φ := by
    refine ⟨hflow.1, fun u => ?_⟩
    have hsrc_eq : Finset.univ.filter (fun e => src' e = u) =
        Finset.univ.filter (fun e => src e = eV.symm u) := by
      ext e
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, src']
      exact (eV.eq_symm_apply).symm
    have htgt_eq : Finset.univ.filter (fun e => tgt' e = u) =
        Finset.univ.filter (fun e => tgt e = eV.symm u) := by
      ext e
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, tgt']
      exact (eV.eq_symm_apply).symm
    rw [hsrc_eq, htgt_eq]
    exact hflow.2 (eV.symm u)
  obtain ⟨ψ, hψ'⟩ := fin2_six_flow E src' tgt' inSrc inTgt k φ hflow'
  refine ⟨ψ, hψ'.1, fun v => ?_⟩
  have hsrc_eq : Finset.univ.filter (fun e => src e = v) =
      Finset.univ.filter (fun e => src' e = eV v) := by
    ext e
    simp [src']
  have htgt_eq : Finset.univ.filter (fun e => tgt e = v) =
      Finset.univ.filter (fun e => tgt' e = eV v) := by
    ext e
    simp [tgt']
  rw [hsrc_eq, htgt_eq]
  exact hψ'.2 (eV v)

/-- Flow-admissible bidirected multigraphs on `3` vertices with a twin-free edge admit a nowhere-zero `6`-flow. -/
def H1 : Prop :=
  ∀ (V E : Type) [Fintype V] [DecidableEq V] [Fintype E] (src tgt : E → V)
    (inSrc inTgt : E → Bool),
    Fintype.card V = 3 → (∃ e, inSrc e = inTgt e) →
    (∃ e : E, ∀ e' : E, e' ≠ e →
      ¬ (src e' = src e ∧ tgt e' = tgt e ∧ inSrc e' = inSrc e ∧ inTgt e' = inTgt e)) →
    (∃ (k : ℕ) (φ : E → ℤ), 7 ≤ k ∧ IsNowhereZeroFlow src tgt inSrc inTgt k φ) →
      ∃ φ : E → ℤ, IsNowhereZeroFlow src tgt inSrc inTgt 6 φ

/-- Bouchet's `6`-flow conjecture on `4 ≤ |V|` vertices with a twin-free edge (open). -/
def H2 : Prop :=
  ∀ (V E : Type) [Fintype V] [DecidableEq V] [Fintype E] (src tgt : E → V)
    (inSrc inTgt : E → Bool),
    4 ≤ Fintype.card V → (∃ e, inSrc e = inTgt e) →
    (∃ e : E, ∀ e' : E, e' ≠ e →
      ¬ (src e' = src e ∧ tgt e' = tgt e ∧ inSrc e' = inSrc e ∧ inTgt e' = inTgt e)) →
    (∃ (k : ℕ) (φ : E → ℤ), 7 ≤ k ∧ IsNowhereZeroFlow src tgt inSrc inTgt k φ) →
      ∃ φ : E → ℤ, IsNowhereZeroFlow src tgt inSrc inTgt 6 φ

theorem main : H1 → H2 → OMA.R_opg_bouchets_6_flow_conjecture_R1.H2 := by
  intro h1 h2 V E _ _ _ src tgt inSrc inTgt hV2 hnonorient hex
  by_cases htwin : ∃ e : E, ∀ e' : E, e' ≠ e →
      ¬ (src e' = src e ∧ tgt e' = tgt e ∧ inSrc e' = inSrc e ∧ inTgt e' = inTgt e)
  · by_cases hcard2 : Fintype.card V = 2
    · rcases hex with ⟨k, φ, _hk7, hflow⟩
      exact card_two_six_flow V E src tgt inSrc inTgt hcard2 k φ hflow
    · by_cases hcard3 : Fintype.card V = 3
      · exact h1 V E src tgt inSrc inTgt hcard3 hnonorient htwin hex
      · have hcard4 : 4 ≤ Fintype.card V := by omega
        exact h2 V E src tgt inSrc inTgt hcard4 hnonorient htwin hex
  · exact twin_bundle_six_flow V E src tgt inSrc inTgt htwin

end OMA.R_opg_bouchets_6_flow_conjecture_R1_H2_R1
