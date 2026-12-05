import OMAStatements.S_oeis_a216971
import Mathlib

-- Credit: @Carson1903

namespace ShortA216971
open Function Finset

private lemma mem_periodicPts_iff {α : Type*} {f : α → α} {x : α} :
    x ∈ periodicPts f ↔ ∃ k > 0, f^[k] x = x := Iff.rfl

private lemma periodicPts_nonempty {α : Type*} [Finite α] [Nonempty α] (f : α → α) :
    (periodicPts f).Nonempty := by
  inhabit α
  obtain ⟨i, j, hne, heq⟩ := Finite.exists_ne_map_eq_of_infinite (fun k => f^[k] default)
  wlog hlt : i < j generalizing i j
  · exact this j i hne.symm heq.symm (by omega)
  refine ⟨f^[i] default, j - i, by omega, ?_⟩
  change f^[j - i] (f^[i] default) = f^[i] default
  rw [← iterate_add_apply, Nat.sub_add_cancel hlt.le, heq]

private lemma periodicPts_mapsTo {α : Type*} (f : α → α) :
    Set.MapsTo f (periodicPts f) (periodicPts f) := by
  rintro x ⟨k, hk, hx⟩
  exact ⟨k, hk, by change f^[k] (f x) = f x; rw [← iterate_succ_apply, iterate_succ_apply', hx.eq]⟩

private lemma periodicPts_injOn {α : Type*} (f : α → α) :
    Set.InjOn f (periodicPts f) := by
  rintro x ⟨a, ha, hax⟩ y ⟨b, hb, hby⟩ hxy
  have hpow : ∀ m, (f^[a * m] x = x) := fun m => by
    induction m with
    | zero => simp
    | succ m ih => rw [Nat.mul_succ, iterate_add_apply, hax.eq, ih]
  have hpow' : ∀ m, (f^[b * m] y = y) := fun m => by
    induction m with
    | zero => simp
    | succ m ih => rw [Nat.mul_succ, iterate_add_apply, hby.eq, ih]
  have hab : 0 < a * b := Nat.mul_pos ha hb
  have hx : f^[a * b] x = x := hpow b
  have hy : f^[a * b] y = y := by rw [mul_comm]; exact hpow' a
  rw [← hx, ← hy, ← Nat.sub_add_cancel hab, iterate_succ_apply, iterate_succ_apply, hxy]

private def conj {α : Type*} (σ : Equiv.Perm α) (f : α → α) : α → α :=
  fun x => σ (f (σ.symm x))

private lemma conj_iterate {α : Type*} (σ : Equiv.Perm α) (f : α → α) (m : ℕ) (x : α) :
    (conj σ f)^[m] (σ x) = σ (f^[m] x) := by
  induction m with
  | zero => rfl
  | succ m ih => simp [iterate_succ_apply', ih, conj]

private lemma periodicPts_conj {α : Type*} (σ : Equiv.Perm α) (f : α → α) :
    periodicPts (conj σ f) = σ '' periodicPts f := by
  ext y
  constructor
  · rintro ⟨k, hk, hy⟩
    refine ⟨σ.symm y, ⟨k, hk, ?_⟩, σ.apply_symm_apply y⟩
    have h := conj_iterate σ f k (σ.symm y)
    rw [σ.apply_symm_apply, hy] at h
    exact σ.injective (by simpa using h.symm)
  · rintro ⟨x, ⟨k, hk, hx⟩, rfl⟩
    exact ⟨k, hk, by change (conj σ f)^[k] (σ x) = σ x; rw [conj_iterate, hx.eq]⟩

private def glue {n : ℕ} (P : Finset (Fin n)) (π : Equiv.Perm {x // x ∈ P})
    (g : {x // x ∉ P} → Fin n) : Fin n → Fin n :=
  fun x => if hx : x ∈ P then (π ⟨x, hx⟩).1 else g ⟨x, hx⟩

private lemma glue_iterate_mem {n : ℕ} (P : Finset (Fin n)) (π : Equiv.Perm {x // x ∈ P})
    (g : {x // x ∉ P} → Fin n) (m : ℕ) (x : Fin n) (hx : x ∈ P) :
    (glue P π g)^[m] x = (π^[m] ⟨x, hx⟩).1 := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [iterate_succ_apply', iterate_succ_apply', ih]
    simp [glue, (π^[m] ⟨x, hx⟩).2]

private lemma mem_periodicPts_glue_of_mem {n : ℕ} (P : Finset (Fin n))
    (π : Equiv.Perm {x // x ∈ P}) (g : {x // x ∉ P} → Fin n) {x : Fin n} (hx : x ∈ P) :
    x ∈ periodicPts (glue P π g) := by
  refine ⟨orderOf π, orderOf_pos π, ?_⟩
  change (glue P π g)^[orderOf π] x = x
  rw [glue_iterate_mem P π g _ x hx]
  have h : (π ^ orderOf π) ⟨x, hx⟩ = ⟨x, hx⟩ := by rw [pow_orderOf_eq_one]; rfl
  rw [← Equiv.Perm.coe_pow]; exact congrArg Subtype.val h

private lemma glue_iterate_not_mem {n : ℕ} (P : Finset (Fin n)) (π₁ π₂ : Equiv.Perm {x // x ∈ P})
    (g : {x // x ∉ P} → Fin n) {x : Fin n} (h : ∀ j, (glue P π₁ g)^[j] x ∉ P) (m : ℕ) :
    (glue P π₁ g)^[m] x = (glue P π₂ g)^[m] x := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [iterate_succ_apply', iterate_succ_apply', ← ih]
    simp [glue, h m]

private lemma periodicPts_glue_eq {n : ℕ} (P : Finset (Fin n)) (π : Equiv.Perm {x // x ∈ P})
    (g : {x // x ∉ P} → Fin n) :
    periodicPts (glue P π g) = periodicPts (glue P 1 g) := by
  ext x
  by_cases hx : x ∈ P
  · exact iff_of_true (mem_periodicPts_glue_of_mem P π g hx) (mem_periodicPts_glue_of_mem P 1 g hx)
  · have haux : ∀ (π₁ π₂ : Equiv.Perm {x // x ∈ P}),
        x ∈ periodicPts (glue P π₁ g) → x ∈ periodicPts (glue P π₂ g) := by
      rintro π₁ π₂ ⟨k, hk, hkx⟩
      have hnot : ∀ j, (glue P π₁ g)^[j] x ∉ P := fun j hj => by
        have hm : ∀ r, (glue P π₁ g)^[j + r] x ∈ P := fun r => by
          rw [add_comm, iterate_add_apply, glue_iterate_mem P π₁ g r _ hj]
          exact (π₁^[r] ⟨_, hj⟩).2
        have hper : ∀ m, (glue P π₁ g)^[k * m] x = x := fun m => by
          induction m with
          | zero => simp
          | succ m ih => rw [Nat.mul_succ, iterate_add_apply, hkx.eq, ih]
        have hlt : j ≤ k * (j + 1) := by nlinarith
        have := hm (k * (j + 1) - j)
        rw [Nat.add_sub_cancel' hlt, hper (j + 1)] at this
        exact hx this
      exact ⟨k, hk, by change (glue P π₂ g)^[k] x = x; rw [← glue_iterate_not_mem P π₁ π₂ g hnot k, hkx.eq]⟩
    exact ⟨haux π 1, haux 1 π⟩

private lemma good_glue_iff {n k : ℕ} (P : Finset (Fin n)) (π : Equiv.Perm {x // x ∈ P})
    (g : {x // x ∉ P} → Fin n) :
    (periodicPts (glue P π g) = (P : Set (Fin n)) ∧
      {x : Fin n | x ∉ periodicPts (glue P π g) ∧ glue P π g x ∈ periodicPts (glue P π g)}.ncard = k) ↔
    (periodicPts (glue P 1 g) = (P : Set (Fin n)) ∧
      {x : Fin n | x ∉ periodicPts (glue P 1 g) ∧ glue P 1 g x ∈ periodicPts (glue P 1 g)}.ncard = k) := by
  rw [periodicPts_glue_eq P π g]
  constructor <;> rintro ⟨hp, hc⟩ <;> refine ⟨hp, ?_⟩
  · convert hc using 2; ext x; simp only [Set.mem_setOf_eq, hp, SetLike.mem_coe]
    by_cases hx : x ∈ P <;> simp [hx, glue]
  · convert hc using 2; ext x; simp only [Set.mem_setOf_eq, hp, SetLike.mem_coe]
    by_cases hx : x ∈ P <;> simp [hx, glue]

private lemma card_fiber_eq {n k : ℕ} (P : Finset (Fin n)) :
    ∃ C : ℕ,
      ({f : Fin n → Fin n | periodicPts f = (P : Set (Fin n)) ∧
        {x : Fin n | x ∉ periodicPts f ∧ f x ∈ periodicPts f}.ncard = k}).ncard =
        P.card.factorial * C := by
  classical
  let G := {g : {x // x ∉ P} → Fin n //
    periodicPts (glue P 1 g) = (P : Set (Fin n)) ∧
    {x : Fin n | x ∉ periodicPts (glue P 1 g) ∧ glue P 1 g x ∈ periodicPts (glue P 1 g)}.ncard = k}
  let F := {f : Fin n → Fin n // periodicPts f = (P : Set (Fin n)) ∧
    {x : Fin n | x ∉ periodicPts f ∧ f x ∈ periodicPts f}.ncard = k}
  have e : Equiv.Perm {x // x ∈ P} × G ≃ F :=
    { toFun := fun ⟨π, g⟩ => ⟨glue P π g.1, (good_glue_iff P π g.1).mpr g.2⟩
      invFun := fun ⟨f, hf⟩ =>
        let fP : {x // x ∈ P} → {x // x ∈ P} := fun x =>
          ⟨f x.1, by
            have := periodicPts_mapsTo f (hf.1.symm ▸ (show x.1 ∈ (P : Set (Fin n)) from x.2))
            rwa [hf.1] at this⟩
        have hinj : Injective fP := fun x y hxy => Subtype.ext <|
          periodicPts_injOn f (hf.1.symm ▸ x.2) (hf.1.symm ▸ y.2) (congrArg Subtype.val hxy)
        let π := Equiv.ofBijective fP (Finite.injective_iff_bijective.mp hinj)
        let g : {x // x ∉ P} → Fin n := fun x => f x.1
        have hfg : glue P π g = f := by
          funext x; by_cases hx : x ∈ P <;> simp [glue, hx, π, fP, g]
        ⟨π, ⟨g, (good_glue_iff P π g).mp (hfg.symm ▸ hf)⟩⟩
      left_inv := fun ⟨π, ⟨g, hg⟩⟩ => by
        ext x
        · simp [glue, x.2]
        · simp [glue, x.2]
      right_inv := fun ⟨f, hf⟩ => by
        ext x; by_cases hx : x ∈ P <;> simp [glue, hx] }
  refine ⟨Nat.card G, ?_⟩
  rw [← Nat.card_coe_set_eq]
  change Nat.card F = _
  rw [← Nat.card_congr e, Nat.card_prod, Nat.card_eq_fintype_card,
    Fintype.card_perm, Fintype.card_coe]

private lemma card_fiber_congr {n k : ℕ} {P Q : Finset (Fin n)} (hPQ : P.card = Q.card) :
    ({f : Fin n → Fin n | periodicPts f = (P : Set (Fin n)) ∧
      {x : Fin n | x ∉ periodicPts f ∧ f x ∈ periodicPts f}.ncard = k}).ncard =
    ({f : Fin n → Fin n | periodicPts f = (Q : Set (Fin n)) ∧
      {x : Fin n | x ∉ periodicPts f ∧ f x ∈ periodicPts f}.ncard = k}).ncard := by
  classical
  let e1 : {x // x ∈ P} ≃ {x // x ∈ Q} := Fintype.equivOfCardEq (by simp [hPQ])
  let e2 : {x // x ∉ P} ≃ {x // x ∉ Q} := Fintype.equivOfCardEq (by simp [hPQ])
  let σ : Equiv.Perm (Fin n) :=
    (Equiv.sumCompl (· ∈ P)).symm.trans ((Equiv.sumCongr e1 e2).trans (Equiv.sumCompl (· ∈ Q)))
  have hσ_mem (x : Fin n) (hx : x ∈ P) : σ x = (e1 ⟨x, hx⟩).1 := by
    simp [σ, Equiv.sumCompl_symm_apply_of_pos hx]
  have hσP : σ '' (P : Set (Fin n)) = (Q : Set (Fin n)) := by
    ext y; constructor
    · rintro ⟨x, hx, rfl⟩; rw [hσ_mem x hx]; exact (e1 ⟨x, hx⟩).2
    · intro hy; refine ⟨(e1.symm ⟨y, hy⟩).1, (e1.symm ⟨y, hy⟩).2, ?_⟩
      rw [hσ_mem _ (e1.symm ⟨y, hy⟩).2]; simp
  have hgood (f : Fin n → Fin n) :
      (periodicPts (conj σ f) = (Q : Set (Fin n)) ∧
        {x : Fin n | x ∉ periodicPts (conj σ f) ∧ conj σ f x ∈ periodicPts (conj σ f)}.ncard = k) ↔
      (periodicPts f = (P : Set (Fin n)) ∧
        {x : Fin n | x ∉ periodicPts f ∧ f x ∈ periodicPts f}.ncard = k) := by
    have hset : {x : Fin n | x ∉ periodicPts (conj σ f) ∧ conj σ f x ∈ periodicPts (conj σ f)} =
        σ '' {x : Fin n | x ∉ periodicPts f ∧ f x ∈ periodicPts f} := by
      ext y; rw [periodicPts_conj]; constructor
      · rintro ⟨h1, h2⟩
        refine ⟨σ.symm y, ⟨fun h => h1 ⟨σ.symm y, h, σ.apply_symm_apply y⟩, ?_⟩, σ.apply_symm_apply y⟩
        rcases h2 with ⟨z, hz, hzy⟩
        have : f (σ.symm y) = z := σ.injective (by simpa [conj] using hzy.symm)
        rwa [this]
      · rintro ⟨x, ⟨h1, h2⟩, rfl⟩
        refine ⟨fun ⟨z, hz, hzx⟩ => h1 (σ.injective hzx ▸ hz), ?_⟩
        exact ⟨f x, h2, by simp [conj]⟩
    rw [hset, periodicPts_conj, Set.ncard_image_of_injective _ σ.injective]
    constructor <;> rintro ⟨hp, hc⟩ <;> refine ⟨?_, hc⟩
    · rw [← hσP] at hp; exact Set.image_injective.mpr σ.injective hp
    · rw [hp, hσP]
  let φ : (Fin n → Fin n) ≃ (Fin n → Fin n) :=
    { toFun := conj σ
      invFun := conj σ.symm
      left_inv := fun f => by funext x; simp [conj]
      right_inv := fun f => by funext x; simp [conj] }
  have himg : φ '' {f : Fin n → Fin n | periodicPts f = (P : Set (Fin n)) ∧
      {x : Fin n | x ∉ periodicPts f ∧ f x ∈ periodicPts f}.ncard = k} =
      {f : Fin n → Fin n | periodicPts f = (Q : Set (Fin n)) ∧
      {x : Fin n | x ∉ periodicPts f ∧ f x ∈ periodicPts f}.ncard = k} := by
    ext g; constructor
    · rintro ⟨f, hf, rfl⟩; exact (hgood f).mpr hf
    · intro hg
      have hφ : conj σ (φ.symm g) = g := φ.apply_symm_apply g
      exact ⟨φ.symm g, (hgood (φ.symm g)).mp (hφ.symm ▸ hg), hφ⟩
  rw [← himg, Set.ncard_image_of_injective _ φ.injective]

end ShortA216971

theorem OMA.solution : type_of% @OMA.S_oeis_a216971.main := by
  classical
  intro n k hn _
  haveI : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  let S : Finset (Fin n → Fin n) := Finset.univ.filter fun f =>
    {x : Fin n | x ∉ Function.periodicPts f ∧ f x ∈ Function.periodicPts f}.ncard = k
  have hS : {f : Fin n → Fin n |
      {x : Fin n | x ∉ Function.periodicPts f ∧ f x ∈ Function.periodicPts f}.ncard = k}.ncard = S.card := by
    rw [← Set.ncard_coe_finset S]; congr 1; ext f; simp [S]
  rw [hS]
  let fiber (P : Finset (Fin n)) : Finset (Fin n → Fin n) :=
    S.filter fun f => Function.periodicPts f = (P : Set (Fin n))
  have hpart : S.card = ∑ p ∈ Finset.Icc 1 n, ∑ P ∈ (Finset.univ : Finset (Fin n)).powersetCard p, (fiber P).card := by
    have hdisj : S = (Finset.Icc 1 n).biUnion fun p =>
        ((Finset.univ : Finset (Fin n)).powersetCard p).biUnion fiber := by
      ext f; simp only [Finset.mem_biUnion, Finset.mem_Icc, Finset.mem_powersetCard,
        Finset.subset_univ, true_and, fiber, Finset.mem_filter]
      constructor
      · intro hf
        let P := (Function.periodicPts f).toFinset
        have hPne : P.Nonempty := Set.toFinset_nonempty.mpr (ShortA216971.periodicPts_nonempty f)
        refine ⟨P.card, ⟨hPne.card_pos, by simpa using P.card_le_univ⟩, P, rfl, hf, ?_⟩
        simp [P]
      · rintro ⟨_, _, _, _, hf, _⟩; exact hf
    rw [hdisj, Finset.card_biUnion]
    · refine Finset.sum_congr rfl fun p _ => Finset.card_biUnion ?_
      intro P _ Q _ hne
      exact Finset.disjoint_left.mpr fun f hfP hfQ => by
        simp only [fiber, Finset.mem_filter] at hfP hfQ
        exact hne (Finset.coe_injective (hfP.2.symm.trans hfQ.2))
    · intro p _ q _ hpq
      exact Finset.disjoint_left.mpr fun f hfp hfq => by
        simp only [Finset.mem_biUnion, Finset.mem_powersetCard, fiber, Finset.mem_filter] at hfp hfq
        obtain ⟨P, ⟨_, hPp⟩, _, hP⟩ := hfp
        obtain ⟨Q, ⟨_, hQq⟩, _, hQ⟩ := hfq
        exact hpq (hPp.symm.trans ((congrArg Finset.card (Finset.coe_injective (hP.symm.trans hQ))).trans hQq))
  rw [hpart]
  refine Finset.dvd_sum fun p hp => ?_
  obtain ⟨hp1, hpn⟩ := Finset.mem_Icc.mp hp
  have hne : ((Finset.univ : Finset (Fin n)).powersetCard p).Nonempty := by
    rw [Finset.powersetCard_nonempty]; simpa using hpn
  obtain ⟨P0, hP0⟩ := hne
  have hP0card : P0.card = p := (Finset.mem_powersetCard.mp hP0).2
  have hconst : ∀ P ∈ (Finset.univ : Finset (Fin n)).powersetCard p, (fiber P).card = (fiber P0).card := by
    intro P hP
    have hPcard : P.card = P0.card := (Finset.mem_powersetCard.mp hP).2.trans hP0card.symm
    have heq : ∀ Q : Finset (Fin n), ((fiber Q).card : ℕ) =
        ({f : Fin n → Fin n | Function.periodicPts f = (Q : Set (Fin n)) ∧
          {x : Fin n | x ∉ Function.periodicPts f ∧ f x ∈ Function.periodicPts f}.ncard = k}).ncard := fun Q => by
      rw [← Set.ncard_coe_finset (fiber Q)]; congr 1; ext f; simp [fiber, S, and_comm]
    rw [heq P, heq P0, ShortA216971.card_fiber_congr hPcard]
  rw [Finset.sum_congr rfl hconst, Finset.sum_const, Finset.card_powersetCard,
    Finset.card_univ, Fintype.card_fin, smul_eq_mul]
  obtain ⟨C, hC⟩ := ShortA216971.card_fiber_eq (k := k) P0
  have hfib0 : (fiber P0).card = p.factorial * C := by
    have heq : (fiber P0).card =
        ({f : Fin n → Fin n | Function.periodicPts f = (P0 : Set (Fin n)) ∧
          {x : Fin n | x ∉ Function.periodicPts f ∧ f x ∈ Function.periodicPts f}.ncard = k}).ncard := by
      rw [← Set.ncard_coe_finset (fiber P0)]; congr 1; ext f; simp [fiber, S, and_comm]
    rw [heq, hC, hP0card]
  rw [hfib0, ← mul_assoc]
  refine dvd_mul_of_dvd_left ?_ C
  have hfac : n.choose p * p.factorial = n * ((n - 1).choose (p - 1) * (p - 1).factorial) := by
    have h1 := Nat.choose_mul_factorial_mul_factorial hpn
    have h2 := Nat.choose_mul_factorial_mul_factorial (show p - 1 ≤ n - 1 by omega)
    have hsub : (n - 1) - (p - 1) = n - p := by omega
    rw [hsub] at h2
    have hnf : n * (n - 1).factorial = n.factorial := by
      conv_rhs => rw [show n = (n - 1) + 1 by omega, Nat.factorial_succ, show (n - 1) + 1 = n by omega]
    have hmul : n.choose p * p.factorial * (n - p).factorial =
        n * ((n - 1).choose (p - 1) * (p - 1).factorial) * (n - p).factorial := by
      rw [h1, ← hnf, ← h2]; ring
    exact Nat.mul_right_cancel (Nat.factorial_pos (n - p)) hmul
  rw [hfac]
  exact dvd_mul_right n _
