import OMAStatements.S_arxiv_1809_05569
import Mathlib

namespace OMA.Proof_arxiv_1809_05569

open OMA.S_arxiv_1809_05569
open scoped BigOperators
open Finset

/-- If `g ^ p = 1` with `p` prime and `g x ≠ x`, then `i ↦ (g ^ i.val) x` is injective on `Fin p`. -/
private lemma prime_orbit_inj {α : Type*} {p : ℕ} (hp : p.Prime)
    {g : Equiv.Perm α} (hg : g ^ p = 1) {x : α} (hne : g x ≠ x) :
    Function.Injective (fun i : Fin p => (g ^ i.val) x) := by
  intro i j hij
  by_contra hne_ij
  wlog hlt : i.val < j.val generalizing i j
  · exact this hij.symm (Ne.symm hne_ij) (by omega)
  let d := j.val - i.val
  have hd_pos : 0 < d := by omega
  have hd_lt : d < p := by omega
  have hfix_d : (g ^ d) x = x := by
    have h1 : (g ^ i.val) ((g ^ d) x) = (g ^ i.val) x := by
      rw [← Equiv.Perm.mul_apply, ← pow_add, show i.val + d = j.val by omega]
      exact hij.symm
    exact (g ^ i.val).injective h1
  have hcop : Nat.Coprime d p :=
    ((hp.coprime_iff_not_dvd).mpr (Nat.not_dvd_of_pos_of_lt hd_pos hd_lt)).symm
  have hinv : ∃ k : ℕ, k * d % p = 1 := by
    refine ⟨(Nat.gcdA d p % (p : ℤ)).toNat, ?_⟩
    have hbez : (Nat.gcd d p : ℤ) = (d : ℤ) * Nat.gcdA d p + (p : ℤ) * Nat.gcdB d p :=
      Nat.gcd_eq_gcd_ab d p
    rw [hcop.gcd_eq_one, Nat.cast_one] at hbez
    have hp_pos : (0 : ℤ) < (p : ℤ) := by exact_mod_cast hp.pos
    have hnn : 0 ≤ Nat.gcdA d p % (p : ℤ) := Int.emod_nonneg _ (ne_of_gt hp_pos)
    have hcast : (((Nat.gcdA d p % (p : ℤ)).toNat : ℕ) : ℤ) = Nat.gcdA d p % (p : ℤ) :=
      Int.toNat_of_nonneg hnn
    have hmod : (((Nat.gcdA d p % (p : ℤ)).toNat * d : ℕ) : ℤ) % (p : ℤ) = 1 % (p : ℤ) := by
      push_cast
      rw [hcast, Int.mul_emod, Int.emod_emod, ← Int.mul_emod]
      have hmul : Nat.gcdA d p * (d : ℤ) = 1 + (p : ℤ) * (-Nat.gcdB d p) := by linarith only [hbez]
      rw [hmul, Int.add_mul_emod_self_left]
    have h1lt : 1 < p := hp.one_lt
    have hmod' : ((((Nat.gcdA d p % (p : ℤ)).toNat * d) % p : ℕ) : ℤ) = (1 : ℤ) := by
      rw [Int.natCast_emod, hmod, Int.emod_eq_of_lt (by omega) (by omega)]
    exact_mod_cast hmod'
  obtain ⟨k, hk⟩ := hinv
  have hfix_mul : ∀ m : ℕ, (g ^ (m * d)) x = x := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Nat.succ_mul, pow_add, Equiv.Perm.mul_apply, hfix_d, ih]
  have hkd : k * d = p * (k * d / p) + 1 := by
    have h := Nat.div_add_mod (k * d) p
    rw [hk] at h
    exact h.symm
  have hfix1 : g x = x := by
    have h1 := hfix_mul k
    rw [hkd, pow_add, pow_mul, hg, one_pow, one_mul, pow_one] at h1
    exact h1
  exact hne hfix1

private lemma fixed_of_prime_pow_card_lt {α : Type*} [DecidableEq α] {p : ℕ} (hp : p.Prime)
    {g : Equiv.Perm α} (hg : g ^ p = 1) {S : Finset α}
    (hS : ∀ x ∈ S, g x ∈ S) (hcard : S.card < p) :
    ∀ x ∈ S, g x = x := by
  intro x hx
  by_contra hne
  have hmem_pow : ∀ k : ℕ, (g ^ k) x ∈ S := by
    intro k
    induction k with
    | zero => simpa using hx
    | succ k ih => rw [pow_succ']; exact hS _ ih
  have hinj := prime_orbit_inj hp hg hne
  have hsub : (univ.image (fun i : Fin p => (g ^ i.val) x)) ⊆ S := by
    intro y hy
    rcases mem_image.mp hy with ⟨i, _, rfl⟩
    exact hmem_pow i.val
  have hci : (univ.image (fun i : Fin p => (g ^ i.val) x)).card = p := by
    rw [card_image_of_injective _ hinj, card_univ, Fintype.card_fin]
  have hle : p ≤ S.card := hci ▸ card_le_card hsub
  omega

private lemma prime_dvd_card_not_fixed {α : Type*} [Fintype α] [DecidableEq α] {p : ℕ}
    (hp : p.Prime) {g : Equiv.Perm α} (hg : g ^ p = 1) :
    p ∣ (univ.filter (fun x : α => g x ≠ x)).card := by
  let S := univ.filter (fun x : α => g x ≠ x)
  have hmem_pow : ∀ x ∈ S, ∀ k : ℕ, (g ^ k) x ∈ S := by
    intro x hx k
    have hne : g x ≠ x := (mem_filter.mp hx).2
    refine mem_filter.mpr ⟨mem_univ _, ?_⟩
    intro hfix
    have h1 : (g ^ k) (g x) = (g ^ k) x := by
      rw [← Equiv.Perm.mul_apply, ← pow_succ, pow_succ', Equiv.Perm.mul_apply, hfix]
    exact hne ((g ^ k).injective h1)
  let orb (x : α) : Finset α := univ.image (fun i : Fin p => (g ^ i.val) x)
  have horb_card : ∀ x ∈ S, (orb x).card = p := by
    intro x hx
    have hne : g x ≠ x := (mem_filter.mp hx).2
    rw [card_image_of_injective _ (prime_orbit_inj hp hg hne),
      card_univ, Fintype.card_fin]
  have horb_mem_self : ∀ x, x ∈ orb x := fun x =>
    mem_image.mpr ⟨⟨0, hp.pos⟩, mem_univ _, by simp⟩
  have hpow_mod : ∀ a : ℕ, g ^ a = g ^ (a % p) := by
    intro a
    conv_lhs => rw [← Nat.div_add_mod a p]
    rw [pow_add, pow_mul, hg, one_pow, one_mul]
  have horb_eq_or_disj : ∀ x y : α, orb x = orb y ∨ Disjoint (orb x) (orb y) := by
    intro x y
    by_cases hne : (orb x ∩ orb y).Nonempty
    · left
      rcases hne with ⟨z, hz⟩
      rw [mem_inter] at hz
      rcases mem_image.mp hz.1 with ⟨i, _, rfl⟩
      rcases mem_image.mp hz.2 with ⟨j, _, hj⟩
      ext w
      simp only [orb, mem_image, mem_univ, true_and]
      constructor
      · rintro ⟨k, rfl⟩
        refine ⟨⟨(k.val + p - i.val + j.val) % p, Nat.mod_lt _ hp.pos⟩, ?_⟩
        rw [← hpow_mod]
        have hstep : (g ^ i.val) ((g ^ (k.val + p - i.val + j.val)) y) =
            (g ^ i.val) ((g ^ k.val) x) := by
          rw [← Equiv.Perm.mul_apply, ← pow_add,
            show i.val + (k.val + p - i.val + j.val) = (k.val + p) + j.val by omega,
            pow_add, Equiv.Perm.mul_apply, hj, ← Equiv.Perm.mul_apply, ← pow_add,
            show k.val + p + i.val = (i.val + k.val) + p by omega,
            pow_add, hg, mul_one, pow_add, Equiv.Perm.mul_apply]
        exact (g ^ i.val).injective hstep
      · rintro ⟨k, rfl⟩
        refine ⟨⟨(k.val + p - j.val + i.val) % p, Nat.mod_lt _ hp.pos⟩, ?_⟩
        rw [← hpow_mod]
        have hstep : (g ^ j.val) ((g ^ (k.val + p - j.val + i.val)) x) =
            (g ^ j.val) ((g ^ k.val) y) := by
          rw [← Equiv.Perm.mul_apply, ← pow_add,
            show j.val + (k.val + p - j.val + i.val) = (k.val + p) + i.val by omega,
            pow_add, Equiv.Perm.mul_apply, ← hj, ← Equiv.Perm.mul_apply, ← pow_add,
            show k.val + p + j.val = (j.val + k.val) + p by omega,
            pow_add, hg, mul_one, pow_add, Equiv.Perm.mul_apply]
        exact (g ^ j.val).injective hstep
    · right
      exact disjoint_iff_inter_eq_empty.mpr (not_nonempty_iff_eq_empty.mp hne)
  let Orbs : Finset (Finset α) := S.image orb
  have hS_eq : S = Orbs.biUnion id := by
    ext x
    simp only [Orbs, mem_biUnion, mem_image, id_eq]
    constructor
    · intro hx; exact ⟨orb x, ⟨x, hx, rfl⟩, horb_mem_self x⟩
    · rintro ⟨O, ⟨y, hy, rfl⟩, hxO⟩
      rcases mem_image.mp hxO with ⟨i, _, rfl⟩
      exact hmem_pow y hy i.val
  have hdisj : (Orbs : Set (Finset α)).PairwiseDisjoint id := by
    intro O₁ hO₁ O₂ hO₂ hne
    rcases mem_image.mp hO₁ with ⟨x, _, rfl⟩
    rcases mem_image.mp hO₂ with ⟨y, _, rfl⟩
    exact (horb_eq_or_disj x y).resolve_left hne
  change p ∣ S.card
  rw [hS_eq, card_biUnion hdisj]
  have hall : ∀ O ∈ Orbs, O.card = p := by
    intro O hO
    rcases mem_image.mp hO with ⟨x, hx, rfl⟩
    exact horb_card x hx
  simp only [id_eq]
  rw [sum_congr rfl hall, sum_const, smul_eq_mul]
  exact dvd_mul_left p Orbs.card

section GQ

variable {s t : ℕ} {P L : Type} {I : P → L → Prop}

private lemma card_pts_on_line [Fintype P] [DecidableRel I] (hGQ : IsGQ s t I) (l : L) :
    (univ.filter (fun p : P => I p l)).card = s + 1 := by
  have h := hGQ.1 l
  rw [← Set.ncard_coe_finset]
  convert h using 2
  ext p; simp

private lemma card_lines_through_pt [Fintype L] [DecidableRel I] (hGQ : IsGQ s t I) (p : P) :
    (univ.filter (fun l : L => I p l)).card = t + 1 := by
  have h := hGQ.2.1 p
  rw [← Set.ncard_coe_finset]
  convert h using 2
  ext l; simp

private lemma line_eq_of_two_pts (hGQ : IsGQ s t I) {p q : P} (hpq : p ≠ q)
    {l m : L} (hpl : I p l) (hql : I q l) (hpm : I p m) (hqm : I q m) : l = m :=
  hGQ.2.2.1 p q hpq l m hpl hql hpm hqm

private lemma existsUnique_proj (hGQ : IsGQ s t I) {p : P} {l : L} (hnl : ¬ I p l) :
    ∃! q : P, I q l ∧ ∃ m : L, I p m ∧ I q m :=
  hGQ.2.2.2 p l hnl

private lemma card_P_of_nonempty_L [Fintype P] [Fintype L] [DecidableEq P] [DecidableEq L]
    [DecidableRel I] (hGQ : IsGQ s t I) (l₀ : L) :
    Fintype.card P = (s + 1) * (s * t + 1) := by
  let OnL : Finset P := univ.filter (fun p => I p l₀)
  let OffL : Finset P := univ.filter (fun p => ¬ I p l₀)
  have hdisj : Disjoint OnL OffL := by
    rw [disjoint_left]
    intro p hp1 hp2
    exact (mem_filter.mp hp2).2 (mem_filter.mp hp1).2
  have hunion : OnL ∪ OffL = univ := by ext p; simp [OnL, OffL, em]
  have hcardP : Fintype.card P = OnL.card + OffL.card := by
    rw [← card_univ, ← hunion, card_union_of_disjoint hdisj]
  have hOnL : OnL.card = s + 1 := card_pts_on_line hGQ l₀
  let Fibers : Finset (P × L × P) :=
    OnL.biUnion fun q =>
      (univ.filter (fun m => I q m ∧ m ≠ l₀)).biUnion fun m =>
        (univ.filter (fun p => I p m ∧ p ≠ q)).image (fun p => (q, m, p))
  have hcard_fib : Fibers.card = (s + 1) * t * s := by
    rw [card_biUnion]
    · have hinner : ∀ q ∈ OnL,
          ((univ.filter (fun m => I q m ∧ m ≠ l₀)).biUnion fun m =>
            (univ.filter (fun p => I p m ∧ p ≠ q)).image (fun p => (q, m, p))).card =
          t * s := by
        intro q hq
        have hql₀ : I q l₀ := (mem_filter.mp hq).2
        rw [card_biUnion]
        · have hleaf : ∀ m ∈ univ.filter (fun m => I q m ∧ m ≠ l₀),
              ((univ.filter (fun p => I p m ∧ p ≠ q)).image (fun p => (q, m, p))).card = s := by
            intro m hm
            have hqm : I q m := (mem_filter.mp hm).2.1
            rw [card_image_of_injective _ (fun _ _ h => by simpa using h)]
            have hfilt : univ.filter (fun p => I p m ∧ p ≠ q) =
                (univ.filter (fun p => I p m)).erase q := by ext p; simp [and_comm]
            have hqmem : q ∈ univ.filter (fun p => I p m) :=
              mem_filter.mpr ⟨mem_univ _, hqm⟩
            rw [hfilt, card_erase_of_mem hqmem, card_pts_on_line hGQ m]
            omega
          rw [sum_congr rfl hleaf, sum_const, smul_eq_mul]
          have hmf : univ.filter (fun m => I q m ∧ m ≠ l₀) =
              (univ.filter (fun m => I q m)).erase l₀ := by ext m; simp [and_comm]
          have hl₀mem : l₀ ∈ univ.filter (fun m => I q m) :=
            mem_filter.mpr ⟨mem_univ _, hql₀⟩
          rw [hmf, card_erase_of_mem hl₀mem, card_lines_through_pt hGQ q]
          simp
        · intro m₁ _ m₂ _ hne
          change Disjoint _ _
          rw [disjoint_left]
          intro x hx1 hx2
          rcases mem_image.mp hx1 with ⟨_, _, rfl⟩
          rcases mem_image.mp hx2 with ⟨_, _, hEq⟩
          exact hne (congrArg (fun z => z.2.1) hEq.symm)
      rw [sum_congr rfl hinner, sum_const, smul_eq_mul, hOnL]
      ring
    · intro q₁ _ q₂ _ hne
      change Disjoint _ _
      rw [disjoint_left]
      intro x hx1 hx2
      rcases mem_biUnion.mp hx1 with ⟨_, _, h1⟩
      rcases mem_image.mp h1 with ⟨_, _, rfl⟩
      rcases mem_biUnion.mp hx2 with ⟨_, _, h2⟩
      rcases mem_image.mp h2 with ⟨_, _, hEq⟩
      exact hne (congrArg Prod.fst hEq.symm)
  have hOffL_eq : OffL.card = Fibers.card := by
    refine card_bij (fun p hp =>
      let hnl : ¬ I p l₀ := (mem_filter.mp hp).2
      let q := (existsUnique_proj hGQ hnl).choose
      let m := (existsUnique_proj hGQ hnl).choose_spec.1.2.choose
      (q, m, p)) ?_ ?_ ?_
    · intro p hp
      have hnl : ¬ I p l₀ := (mem_filter.mp hp).2
      have hspec := (existsUnique_proj hGQ hnl).choose_spec
      let q := (existsUnique_proj hGQ hnl).choose
      have hql₀ : I q l₀ := hspec.1.1
      let m := hspec.1.2.choose
      have hm_spec := hspec.1.2.choose_spec
      have hpq : p ≠ q := fun h => hnl (h ▸ hql₀)
      have hml₀ : m ≠ l₀ := fun h => hnl (h ▸ hm_spec.1)
      simp only [Fibers, mem_biUnion, mem_image, OnL,
        mem_filter, mem_univ, true_and]
      exact ⟨q, hql₀, m, ⟨hm_spec.2, hml₀⟩, p, ⟨hm_spec.1, hpq⟩, rfl⟩
    · intro p₁ _ p₂ _ hEq
      exact congrArg (fun z => z.2.2) hEq
    · rintro ⟨q, m, p⟩ hmem
      simp only [Fibers, mem_biUnion, mem_image, OnL,
        mem_filter, mem_univ, true_and] at hmem
      rcases hmem with ⟨q', hq'l₀, m', ⟨hq'm', hm'l₀⟩, p', ⟨hp'm', hp'q'⟩, hEq⟩
      have hqeq : q' = q := congrArg Prod.fst hEq
      have hmeq : m' = m := congrArg (fun z => z.2.1) hEq
      have hpeq : p' = p := congrArg (fun z => z.2.2) hEq
      subst hqeq; subst hmeq; subst hpeq
      have hnl : ¬ I p' l₀ := fun hpl₀ =>
        hm'l₀ (line_eq_of_two_pts hGQ hp'q' hp'm' hq'm' hpl₀ hq'l₀)
      refine ⟨p', mem_filter.mpr ⟨mem_univ _, hnl⟩, ?_⟩
      have hspec := (existsUnique_proj hGQ hnl).choose_spec
      have hq_eq : (existsUnique_proj hGQ hnl).choose = q' :=
        (hspec.2 q' ⟨hq'l₀, m', hp'm', hq'm'⟩).symm
      have hm_spec := hspec.1.2.choose_spec
      have hm_eq : hspec.1.2.choose = m' :=
        line_eq_of_two_pts hGQ hp'q' hm_spec.1 (hq_eq ▸ hm_spec.2) hp'm' hq'm'
      exact Prod.ext hq_eq (Prod.ext hm_eq rfl)
  rw [hcardP, hOnL, hOffL_eq, hcard_fib]
  ring

private lemma card_L_of_nonempty_L [Fintype P] [Fintype L] [DecidableEq P] [DecidableEq L]
    [DecidableRel I] (hGQ : IsGQ s t I) (l₀ : L) :
    Fintype.card L = (t + 1) * (s * t + 1) := by
  have h1 : (∑ p : P, (univ.filter (fun l : L => I p l)).card) =
      (∑ l : L, (univ.filter (fun p : P => I p l)).card) := by
    simp_rw [card_filter]
    exact sum_comm
  simp_rw [card_lines_through_pt hGQ, card_pts_on_line hGQ, sum_const,
    card_univ, smul_eq_mul] at h1
  rw [card_P_of_nonempty_L hGQ l₀] at h1
  have hs1 : 0 < s + 1 := by omega
  exact Nat.eq_of_mul_eq_mul_right hs1 (by linarith only [h1])

private lemma no_fixed_points [Fintype P] [Fintype L] [DecidableEq P] [DecidableEq L]
    [DecidableRel I] (hts : t < s) (ht2 : 2 ≤ t) (hp : (s + 1).Prime)
    (hGQ : IsGQ s t I) (σ : Equiv.Perm P) (τ : Equiv.Perm L)
    (hauto : ∀ p l, I (σ p) (τ l) ↔ I p l) (hord : orderOf (σ, τ) = s + 1) :
    ∀ x : P, σ x ≠ x := by
  have hpow : (σ, τ) ^ (s + 1) = 1 := hord ▸ pow_orderOf_eq_one (σ, τ)
  have hσpow : σ ^ (s + 1) = 1 := by
    have := congrArg Prod.fst hpow; simpa [Prod.pow_fst] using this
  have hτpow : τ ^ (s + 1) = 1 := by
    have := congrArg Prod.snd hpow; simpa [Prod.pow_snd] using this
  have hfix_collinear : ∀ x : P, σ x = x → ∀ y : P, (∃ l : L, I x l ∧ I y l) → σ y = y := by
    intro x hx y ⟨l, hxl, hyl⟩
    let Lx := univ.filter (fun m : L => I x m)
    have hLx_pres : ∀ m ∈ Lx, τ m ∈ Lx := by
      intro m hm
      have hxm : I x m := (mem_filter.mp hm).2
      refine mem_filter.mpr ⟨mem_univ _, ?_⟩
      rw [← hx]; exact (hauto x m).mpr hxm
    have hτl : τ l = l :=
      fixed_of_prime_pow_card_lt hp hτpow hLx_pres
        (by rw [card_lines_through_pt hGQ x]; omega) l
        (mem_filter.mpr ⟨mem_univ _, hxl⟩)
    by_cases hxy : y = x
    · exact hxy ▸ hx
    · let Pl := (univ.filter (fun z : P => I z l)).erase x
      have hPl_pres : ∀ z ∈ Pl, σ z ∈ Pl := by
        intro z hz
        rw [mem_erase, mem_filter] at hz ⊢
        refine ⟨fun hzx => hz.1 (σ.injective (hzx.trans hx.symm)), mem_univ _, ?_⟩
        rw [← hτl]; exact (hauto z l).mpr hz.2.2
      have hPl_card : Pl.card < s + 1 := by
        have hxmem : x ∈ univ.filter (fun z : P => I z l) :=
          mem_filter.mpr ⟨mem_univ _, hxl⟩
        rw [card_erase_of_mem hxmem, card_pts_on_line hGQ l]
        omega
      exact fixed_of_prime_pow_card_lt hp hσpow hPl_pres hPl_card y
        (mem_erase.mpr ⟨hxy, mem_filter.mpr ⟨mem_univ _, hyl⟩⟩)
  intro x hx
  have hσ_id : σ = 1 := by
    ext y
    simp only [Equiv.Perm.coe_one, id_eq]
    have hLx_nonempty : (univ.filter (fun l : L => I x l)).Nonempty := by
      rw [← card_pos, card_lines_through_pt hGQ x]; omega
    obtain ⟨l, hl⟩ := hLx_nonempty
    have hxl : I x l := (mem_filter.mp hl).2
    by_cases hyl : I y l
    · exact hfix_collinear x hx y ⟨l, hxl, hyl⟩
    · obtain ⟨q, ⟨hql, m, hym, hqm⟩, _⟩ := existsUnique_proj hGQ hyl
      have hqfix : σ q = q := hfix_collinear x hx q ⟨l, hxl, hql⟩
      exact hfix_collinear q hqfix y ⟨m, hqm, hym⟩
  have hτ_id : τ = 1 := by
    ext l
    simp only [Equiv.Perm.coe_one, id_eq]
    have hPl_card : (univ.filter (fun p : P => I p l)).card = s + 1 :=
      card_pts_on_line hGQ l
    have htwo : 1 < (univ.filter (fun p : P => I p l)).card := by omega
    obtain ⟨p₁, hp₁, p₂, hp₂, hne⟩ := one_lt_card.mp htwo
    have hp₁l : I p₁ l := (mem_filter.mp hp₁).2
    have hp₂l : I p₂ l := (mem_filter.mp hp₂).2
    have hp₁τ : I p₁ (τ l) := by have := (hauto p₁ l).mpr hp₁l; simpa [hσ_id] using this
    have hp₂τ : I p₂ (τ l) := by have := (hauto p₂ l).mpr hp₂l; simpa [hσ_id] using this
    exact line_eq_of_two_pts hGQ hne hp₁τ hp₂τ hp₁l hp₂l
  have h1 : (σ, τ) = 1 := Prod.ext hσ_id hτ_id
  rw [h1, orderOf_one] at hord
  omega

/-- Main Cauchy–Schwarz bound on an `(s+1) × d` grid in a thick GQ(s, t). -/
private lemma grid_bound [Fintype P] [Fintype L] [DecidableEq P] [DecidableEq L]
    [DecidableRel I] {A B : Finset L} {d : ℕ}
    (hts : t < s) (ht2 : 2 ≤ t) (hGQ : IsGQ s t I)
    (hA_card : A.card = d) (hd1 : 1 ≤ d) (hB_card : B.card = s + 1)
    (hA_disj : ∀ l₁ ∈ A, ∀ l₂ ∈ A, l₁ ≠ l₂ → ∀ p : P, ¬ (I p l₁ ∧ I p l₂))
    (hB_disj : ∀ m₁ ∈ B, ∀ m₂ ∈ B, m₁ ≠ m₂ → ∀ p : P, ¬ (I p m₁ ∧ I p m₂))
    (hAB_meet : ∀ l ∈ A, ∀ m ∈ B, ∃ p : P, I p l ∧ I p m) :
    s * (d - 1) ≤ t ^ 2 := by
  have hA_nonempty : A.Nonempty := card_pos.mp (by omega)
  obtain ⟨l₀, hl₀⟩ := hA_nonempty
  have hcardP : Fintype.card P = (s + 1) * (s * t + 1) := card_P_of_nonempty_L hGQ l₀
  have hcardL : Fintype.card L = (t + 1) * (s * t + 1) := card_L_of_nonempty_L hGQ l₀
  have hAB_disj : Disjoint A B := by
    rw [disjoint_left]
    intro l hlA hlB
    have hB_gt : 1 < B.card := by omega
    obtain ⟨m₁, hm₁, m₂, hm₂, hne⟩ := one_lt_card.mp hB_gt
    by_cases hlm₁ : l = m₁
    · subst hlm₁
      obtain ⟨p, hpl, hpm₂⟩ := hAB_meet l hlA m₂ hm₂
      exact hB_disj l hlB m₂ hm₂ hne p ⟨hpl, hpm₂⟩
    · obtain ⟨p, hpl, hpm₁⟩ := hAB_meet l hlA m₁ hm₁
      exact hB_disj l hlB m₁ hm₁ hlm₁ p ⟨hpl, hpm₁⟩
  let G : Finset P := A.biUnion (fun l => univ.filter (fun p => I p l))
  let UB : Finset P := B.biUnion (fun m => univ.filter (fun p => I p m))
  have hmemG : ∀ p : P, p ∈ G ↔ ∃ l ∈ A, I p l := fun p => by simp [G]
  have hmemUB : ∀ p : P, p ∈ UB ↔ ∃ m ∈ B, I p m := fun p => by simp [UB]
  have hG_sub_UB : G ⊆ UB := by
    intro p hp
    rcases (hmemG p).mp hp with ⟨l, hlA, hpl⟩
    let Pl := univ.filter (fun x : P => I x l)
    let f : L → P := fun m => if hm : m ∈ B then (hAB_meet l hlA m hm).choose else p
    have hf_inj : Set.InjOn f (B : Set L) := by
      intro m₁ hm₁ m₂ hm₂ hEq
      have hm₁' : m₁ ∈ B := mem_coe.mp hm₁
      have hm₂' : m₂ ∈ B := mem_coe.mp hm₂
      by_contra hne
      have h1 : I (f m₁) m₁ := by
        simpa only [f, dif_pos hm₁'] using (hAB_meet l hlA m₁ hm₁').choose_spec.2
      have h2 : I (f m₂) m₂ := by
        simpa only [f, dif_pos hm₂'] using (hAB_meet l hlA m₂ hm₂').choose_spec.2
      exact hB_disj m₁ hm₁' m₂ hm₂' hne (f m₁) ⟨h1, hEq ▸ h2⟩
    have hsub : B.image f ⊆ Pl := by
      intro x hx
      rcases mem_image.mp hx with ⟨m, hm, rfl⟩
      refine mem_filter.mpr ⟨mem_univ _, ?_⟩
      simpa only [f, dif_pos hm] using (hAB_meet l hlA m hm).choose_spec.1
    have hcard_eq : (B.image f).card = Pl.card := by
      rw [card_image_of_injOn hf_inj, hB_card, card_pts_on_line hGQ l]
    have heq_img : B.image f = Pl := eq_of_subset_of_card_le hsub (le_of_eq hcard_eq.symm)
    have hp_img : p ∈ B.image f := heq_img ▸ (mem_filter.mpr ⟨mem_univ _, hpl⟩)
    rcases mem_image.mp hp_img with ⟨m, hmB, hfm⟩
    have hpm : I p m := by
      rw [← hfm]
      simpa only [f, dif_pos hmB] using (hAB_meet l hlA m hmB).choose_spec.2
    exact (hmemUB p).mpr ⟨m, hmB, hpm⟩
  have hG_card : G.card = d * (s + 1) := by
    rw [card_biUnion]
    · simp_rw [card_pts_on_line hGQ, sum_const, smul_eq_mul, hA_card]
    · intro l₁ hl₁ l₂ hl₂ hne
      change Disjoint _ _
      rw [disjoint_left]
      intro p hp₁ hp₂
      exact hA_disj l₁ hl₁ l₂ hl₂ hne p
        ⟨(mem_filter.mp hp₁).2, (mem_filter.mp hp₂).2⟩
  have hUB_card : UB.card = (s + 1) * (s + 1) := by
    rw [card_biUnion]
    · simp_rw [card_pts_on_line hGQ, sum_const, smul_eq_mul, hB_card]
    · intro m₁ hm₁ m₂ hm₂ hne
      change Disjoint _ _
      rw [disjoint_left]
      intro p hp₁ hp₂
      exact hB_disj m₁ hm₁ m₂ hm₂ hne p
        ⟨(mem_filter.mp hp₁).2, (mem_filter.mp hp₂).2⟩
  have hline_at_most_one_G : ∀ L' : L, L' ∉ A → L' ∉ B →
      ∀ p₁ ∈ G, ∀ p₂ ∈ G, I p₁ L' → I p₂ L' → p₁ = p₂ := by
    intro L' hLA hLB p₁ hp₁ p₂ hp₂ h1L h2L
    by_contra hne
    rcases (hmemG p₁).mp hp₁ with ⟨l₁, hl₁A, hp₁l₁⟩
    rcases (hmemG p₂).mp hp₂ with ⟨l₂, hl₂A, hp₂l₂⟩
    rcases (hmemUB p₁).mp (hG_sub_UB hp₁) with ⟨m₁, hm₁B, hp₁m₁⟩
    rcases (hmemUB p₂).mp (hG_sub_UB hp₂) with ⟨m₂, hm₂B, hp₂m₂⟩
    have hl_ne : l₁ ≠ l₂ := by
      rintro rfl
      exact hLA (line_eq_of_two_pts hGQ hne h1L h2L hp₁l₁ hp₂l₂ ▸ hl₁A)
    have hm_ne : m₁ ≠ m₂ := by
      rintro rfl
      exact hLB (line_eq_of_two_pts hGQ hne h1L h2L hp₁m₁ hp₂m₂ ▸ hm₁B)
    have hp₂_not_l₁ : ¬ I p₂ l₁ := fun h => hA_disj l₁ hl₁A l₂ hl₂A hl_ne p₂ ⟨h, hp₂l₂⟩
    obtain ⟨p₃, hp₃l₁, hp₃m₂⟩ := hAB_meet l₁ hl₁A m₂ hm₂B
    have hp₁_ne_p₃ : p₁ ≠ p₃ := by
      rintro rfl
      exact hB_disj m₁ hm₁B m₂ hm₂B hm_ne p₁ ⟨hp₁m₁, hp₃m₂⟩
    exact hp₁_ne_p₃ ((existsUnique_proj hGQ hp₂_not_l₁).unique ⟨hp₁l₁, L', h2L, h1L⟩ ⟨hp₃l₁, m₂, hp₂m₂, hp₃m₂⟩)
  have hd_lt : d < s + 1 := by
    have hG_le_UB : d * (s + 1) ≤ (s + 1) * (s + 1) := by
      rw [← hG_card, ← hUB_card]; exact card_le_card hG_sub_UB
    have hd_le : d ≤ s + 1 := Nat.le_of_mul_le_mul_right hG_le_UB (by omega)
    by_contra hnot
    have hd_eq : d = s + 1 := by omega
    have hUB_lt_P : UB.card < Fintype.card P := by
      rw [hUB_card, hcardP]
      have : s + 1 < s * t + 1 := by nlinarith only [hts, ht2]
      exact Nat.mul_lt_mul_of_pos_left this (by omega)
    have hcompl_card : (univ \ UB).card + UB.card = Fintype.card P := by
      have h := card_sdiff_add_card_eq_card (subset_univ UB)
      simpa [card_univ] using h
    have hcompl_nonempty : (univ \ UB).Nonempty := card_pos.mp (by omega)
    obtain ⟨z, hz⟩ := hcompl_nonempty
    have hz_not_UB : z ∉ UB := (mem_sdiff.mp hz).2
    have hz_not_G : z ∉ G := fun h => hz_not_UB (hG_sub_UB h)
    have hz_not_l : ∀ l ∈ A, ¬ I z l := fun l hl h => hz_not_G ((hmemG z).mpr ⟨l, hl, h⟩)
    let projL : L → L := fun l =>
      if hl : l ∈ A then (existsUnique_proj hGQ (hz_not_l l hl)).choose_spec.1.2.choose else l
    have hproj_mem : ∀ l ∈ A, I z (projL l) := by
      intro l hl
      simpa only [projL, dif_pos hl] using
        (existsUnique_proj hGQ (hz_not_l l hl)).choose_spec.1.2.choose_spec.1
    have hproj_inj : Set.InjOn projL (A : Set L) := by
      intro l₁ hl₁ l₂ hl₂ hEq
      have hl₁' : l₁ ∈ A := mem_coe.mp hl₁
      have hl₂' : l₂ ∈ A := mem_coe.mp hl₂
      by_contra hne
      let q₁ := (existsUnique_proj hGQ (hz_not_l l₁ hl₁')).choose
      let q₂ := (existsUnique_proj hGQ (hz_not_l l₂ hl₂')).choose
      have hq₁l₁ : I q₁ l₁ := (existsUnique_proj hGQ (hz_not_l l₁ hl₁')).choose_spec.1.1
      have hq₂l₂ : I q₂ l₂ := (existsUnique_proj hGQ (hz_not_l l₂ hl₂')).choose_spec.1.1
      have hq₁L : I q₁ (projL l₁) := by
        simpa only [projL, dif_pos hl₁'] using
          (existsUnique_proj hGQ (hz_not_l l₁ hl₁')).choose_spec.1.2.choose_spec.2
      have hq₂L : I q₂ (projL l₁) := by
        rw [hEq]
        simpa only [projL, dif_pos hl₂'] using
          (existsUnique_proj hGQ (hz_not_l l₂ hl₂')).choose_spec.1.2.choose_spec.2
      have hLA : projL l₁ ∉ A := fun h => hz_not_G ((hmemG z).mpr ⟨projL l₁, h, hproj_mem l₁ hl₁'⟩)
      have hLB : projL l₁ ∉ B := fun h => hz_not_UB ((hmemUB z).mpr ⟨projL l₁, h, hproj_mem l₁ hl₁'⟩)
      have hq_eq : q₁ = q₂ :=
        hline_at_most_one_G (projL l₁) hLA hLB q₁ ((hmemG q₁).mpr ⟨l₁, hl₁', hq₁l₁⟩)
          q₂ ((hmemG q₂).mpr ⟨l₂, hl₂', hq₂l₂⟩) hq₁L hq₂L
      exact hA_disj l₁ hl₁' l₂ hl₂' hne q₁ ⟨hq₁l₁, hq_eq ▸ hq₂l₂⟩
    have hle_t1 : A.card ≤ (univ.filter (fun l : L => I z l)).card := by
      rw [← card_image_of_injOn hproj_inj]
      refine card_le_card fun m hm => ?_
      rcases mem_image.mp hm with ⟨l, hl, rfl⟩
      exact mem_filter.mpr ⟨mem_univ _, hproj_mem l hl⟩
    rw [hA_card, card_lines_through_pt hGQ z] at hle_t1
    omega
  let S : Finset P := UB \ G
  have hS_add : S.card + G.card = UB.card := card_sdiff_add_card_eq_card hG_sub_UB
  have hS_card : S.card = (s + 1) * (s + 1 - d) := by
    rw [hG_card, hUB_card] at hS_add
    have hmul : (s + 1) * (s + 1 - d) + d * (s + 1) = (s + 1) * (s + 1) := by
      have : (s + 1 - d) * (s + 1) + d * (s + 1) = (s + 1) * (s + 1) := by
        rw [← add_mul, Nat.sub_add_cancel (by omega)]
      linarith only [this]
    omega
  have hS_pos : 0 < S.card := by rw [hS_card]; exact Nat.mul_pos (by omega) (by omega)
  let GMeet : Finset L := G.biUnion (fun p => (univ.filter (fun l : L => I p l)) \ (A ∪ B))
  let R : Finset L := univ \ ((A ∪ B) ∪ GMeet)
  have hGMeet_card : GMeet.card = d * (s + 1) * (t - 1) := by
    rw [card_biUnion]
    · have hinner : ∀ p ∈ G,
          ((univ.filter (fun l : L => I p l)) \ (A ∪ B)).card = t - 1 := by
        intro p hp
        rcases (hmemG p).mp hp with ⟨lA, hlA, hplA⟩
        rcases (hmemUB p).mp (hG_sub_UB hp) with ⟨mB, hmB, hpmB⟩
        have hne_AB : lA ≠ mB := fun h => disjoint_left.mp hAB_disj hlA (h ▸ hmB)
        have hinter : (univ.filter (fun l : L => I p l)) ∩ (A ∪ B) = {lA, mB} := by
          ext l
          simp only [mem_inter, mem_filter, mem_univ, true_and,
            mem_union, mem_insert, mem_singleton]
          constructor
          · rintro ⟨hpl, hlA' | hlB'⟩
            · left; by_contra hne; exact hA_disj l hlA' lA hlA hne p ⟨hpl, hplA⟩
            · right; by_contra hne; exact hB_disj l hlB' mB hmB hne p ⟨hpl, hpmB⟩
          · rintro (rfl | rfl)
            · exact ⟨hplA, Or.inl hlA⟩
            · exact ⟨hpmB, Or.inr hmB⟩
        have hsub : (univ.filter (fun l : L => I p l)) \ (A ∪ B) =
            (univ.filter (fun l : L => I p l)) \ {lA, mB} := by
          rw [← hinter, sdiff_inter_self_left]
        have hpair_sub : ({lA, mB} : Finset L) ⊆ univ.filter (fun l : L => I p l) := by
          intro l hl
          simp only [mem_insert, mem_singleton] at hl
          rcases hl with rfl | rfl <;> exact mem_filter.mpr ⟨mem_univ _, ‹_›⟩
        have hadd := card_sdiff_add_card_eq_card hpair_sub
        rw [card_lines_through_pt hGQ p, card_pair hne_AB] at hadd
        rw [hsub]
        omega
      rw [sum_congr rfl hinner, sum_const, smul_eq_mul, hG_card]
    · intro p₁ hp₁ p₂ hp₂ hne
      change Disjoint _ _
      rw [disjoint_left]
      intro l hl₁ hl₂
      rw [mem_sdiff, mem_filter, mem_union] at hl₁ hl₂
      push_neg at hl₁ hl₂
      exact hne (hline_at_most_one_G l hl₁.2.1 hl₁.2.2 p₁ hp₁ p₂ hp₂ hl₁.1.2 hl₂.1.2)
  have hdisj_AB_GMeet : Disjoint (A ∪ B) GMeet := by
    rw [disjoint_left]
    intro l hl1 hl2
    rcases mem_biUnion.mp hl2 with ⟨p, _, hp⟩
    exact (mem_sdiff.mp hp).2 hl1
  have hR_card_add : R.card + (d + (s + 1) + d * (s + 1) * (t - 1)) = (t + 1) * (s * t + 1) := by
    have hunion_card : ((A ∪ B) ∪ GMeet).card = d + (s + 1) + d * (s + 1) * (t - 1) := by
      rw [card_union_of_disjoint hdisj_AB_GMeet,
        card_union_of_disjoint hAB_disj, hA_card, hB_card, hGMeet_card]
    have htot := card_sdiff_add_card_eq_card (subset_univ ((A ∪ B) ∪ GMeet))
    rw [card_univ, hcardL, hunion_card] at htot
    exact htot
  have hS_line_in_R : ∀ q ∈ S, ∀ m ∈ B, I q m → ∀ l : L, I q l → l ≠ m → l ∈ R := by
    intro q hq m hmB hqm l hql hlm
    have hq_not_G : q ∉ G := (mem_sdiff.mp hq).2
    have hlA : l ∉ A := fun h => hq_not_G ((hmemG q).mpr ⟨l, h, hql⟩)
    have hlB : l ∉ B := fun h => hB_disj l h m hmB hlm q ⟨hql, hqm⟩
    have hlG : l ∉ GMeet := by
      intro hmem
      rcases mem_biUnion.mp hmem with ⟨p, hpG, hpl⟩
      have hpl' : I p l := (mem_filter.mp (mem_sdiff.mp hpl).1).2
      rcases (hmemG p).mp hpG with ⟨lA, hlA', hplA⟩
      have hq_not_lA : ¬ I q lA := fun h => hq_not_G ((hmemG q).mpr ⟨lA, hlA', h⟩)
      obtain ⟨p₀, hp₀lA, hp₀m⟩ := hAB_meet lA hlA' m hmB
      have hp_ne_p₀ : p ≠ p₀ := by
        rintro rfl
        have hqp : q ≠ p := fun h => hq_not_G (h ▸ hpG)
        exact hlm (line_eq_of_two_pts hGQ hqp hql hpl' hqm hp₀m)
      exact hp_ne_p₀ ((existsUnique_proj hGQ hq_not_lA).unique ⟨hplA, l, hql, hpl'⟩ ⟨hp₀lA, m, hqm, hp₀m⟩)
    refine mem_sdiff.mpr ⟨mem_univ _, ?_⟩
    simp [hlA, hlB, hlG]
  have hR_props : ∀ l ∈ R, l ∉ A ∧ l ∉ B ∧ ∀ p ∈ G, ¬ I p l := by
    intro l hlR
    have hnot : l ∉ (A ∪ B) ∪ GMeet := (mem_sdiff.mp hlR).2
    simp only [mem_union, not_or] at hnot
    refine ⟨hnot.1.1, hnot.1.2, ?_⟩
    intro p hpG hpl
    exact hnot.2 (mem_biUnion.mpr ⟨p, hpG, mem_sdiff.mpr
      ⟨mem_filter.mpr ⟨mem_univ _, hpl⟩, by simp [hnot.1.1, hnot.1.2]⟩⟩)
  let k : L → ℕ := fun l => (S.filter (fun q => I q l)).card
  have hsum1 : ∑ l ∈ R, k l = S.card * t := by
    have hswap : ∑ l ∈ R, (S.filter (fun q => I q l)).card =
        ∑ q ∈ S, (R.filter (fun l => I q l)).card := by
      simp_rw [card_filter]; exact sum_comm
    rw [show (∑ l ∈ R, k l) = ∑ l ∈ R, (S.filter (fun q => I q l)).card from rfl, hswap]
    have hq_deg : ∀ q ∈ S, (R.filter (fun l => I q l)).card = t := by
      intro q hq
      rcases (hmemUB q).mp (mem_sdiff.mp hq).1 with ⟨m, hmB, hqm⟩
      have hfilt_eq : R.filter (fun l => I q l) =
          (univ.filter (fun l => I q l)).erase m := by
        ext l
        simp only [mem_filter, mem_erase, mem_univ, true_and]
        constructor
        · rintro ⟨hlR, hql⟩; exact ⟨fun h => (hR_props l hlR).2.1 (h ▸ hmB), hql⟩
        · rintro ⟨hlm, hql⟩; exact ⟨hS_line_in_R q hq m hmB hqm l hql hlm, hql⟩
      have hmmem : m ∈ univ.filter (fun l => I q l) :=
        mem_filter.mpr ⟨mem_univ _, hqm⟩
      rw [hfilt_eq, card_erase_of_mem hmmem, card_lines_through_pt hGQ q]
      omega
    rw [sum_congr rfl hq_deg, sum_const, smul_eq_mul]
  have hsum2 : ∑ l ∈ R, k l * (k l - 1) = S.card * s := by
    let PairsL : Finset (L × P × P) :=
      R.biUnion fun l =>
        (S.filter (fun q => I q l)).biUnion fun q₁ =>
          ((S.filter (fun q => I q l)).erase q₁).image (fun q₂ => (l, q₁, q₂))
    have hcard_PL : PairsL.card = ∑ l ∈ R, k l * (k l - 1) := by
      rw [card_biUnion]
      · refine sum_congr rfl fun l _ => ?_
        rw [card_biUnion]
        · have h1 : ∀ q₁ ∈ S.filter (fun q => I q l),
              (((S.filter (fun q => I q l)).erase q₁).image (fun q₂ => (l, q₁, q₂))).card =
              k l - 1 := by
            intro q₁ hq₁
            rw [card_image_of_injective _ (fun _ _ h => by simpa using h),
              card_erase_of_mem hq₁]
          rw [sum_congr rfl h1, sum_const, smul_eq_mul]
        · intro q₁ _ q₂ _ hne
          change Disjoint _ _
          rw [disjoint_left]
          intro x hx₁ hx₂
          rcases mem_image.mp hx₁ with ⟨_, _, rfl⟩
          rcases mem_image.mp hx₂ with ⟨_, _, hEq⟩
          exact hne (congrArg (fun z => z.2.1) hEq.symm)
      · intro l₁ _ l₂ _ hne
        change Disjoint _ _
        rw [disjoint_left]
        intro x hx₁ hx₂
        rcases mem_biUnion.mp hx₁ with ⟨_, _, h1⟩
        rcases mem_image.mp h1 with ⟨_, _, rfl⟩
        rcases mem_biUnion.mp hx₂ with ⟨_, _, h2⟩
        rcases mem_image.mp h2 with ⟨_, _, hEq⟩
        exact hne (congrArg Prod.fst hEq.symm)
    let PairsR : Finset (P × L) :=
      S.biUnion fun q₁ =>
        (B.filter (fun m₂ => ¬ I q₁ m₂)).image (fun m₂ => (q₁, m₂))
    have hcard_PR : PairsR.card = S.card * s := by
      rw [card_biUnion]
      · have h1 : ∀ q₁ ∈ S,
            ((B.filter (fun m₂ => ¬ I q₁ m₂)).image (fun m₂ => (q₁, m₂))).card = s := by
          intro q₁ hq₁
          rcases (hmemUB q₁).mp (mem_sdiff.mp hq₁).1 with ⟨m₁, hm₁B, hq₁m₁⟩
          have hfilt : B.filter (fun m₂ => ¬ I q₁ m₂) = B.erase m₁ := by
            ext m₂
            simp only [mem_filter, mem_erase]
            constructor
            · rintro ⟨hm₂B, hnq₁⟩; exact ⟨fun h => hnq₁ (h ▸ hq₁m₁), hm₂B⟩
            · rintro ⟨hne, hm₂B⟩
              exact ⟨hm₂B, fun h => hB_disj m₂ hm₂B m₁ hm₁B hne q₁ ⟨h, hq₁m₁⟩⟩
          rw [card_image_of_injective _ (fun _ _ h => by simpa using h),
            hfilt, card_erase_of_mem hm₁B, hB_card]
          omega
        rw [sum_congr rfl h1, sum_const, smul_eq_mul]
      · intro q₁ _ q₂ _ hne
        change Disjoint _ _
        rw [disjoint_left]
        intro x hx₁ hx₂
        rcases mem_image.mp hx₁ with ⟨_, _, rfl⟩
        rcases mem_image.mp hx₂ with ⟨_, _, hEq⟩
        exact hne (congrArg Prod.fst hEq.symm)
    have hmem_PR : ∀ x : P × L, x ∈ PairsR ↔ x.1 ∈ S ∧ x.2 ∈ B ∧ ¬ I x.1 x.2 := by
      rintro ⟨q₁, m₂⟩
      simp only [PairsR, mem_biUnion, mem_image, mem_filter]
      constructor
      · rintro ⟨q', hq', m', ⟨hm', hnq'⟩, hEq⟩
        have h1 : q' = q₁ := congrArg Prod.fst hEq
        have h2 : m' = m₂ := congrArg Prod.snd hEq
        exact ⟨h1 ▸ hq', h2 ▸ hm', h1 ▸ h2 ▸ hnq'⟩
      · rintro ⟨hq, hm, hnq⟩
        exact ⟨q₁, hq, m₂, ⟨hm, hnq⟩, rfl⟩
    have hbij : PairsR.card = PairsL.card := by
      refine card_bij (fun x hx =>
        let hmem := (hmem_PR x).mp hx
        let huniq := existsUnique_proj hGQ hmem.2.2
        (huniq.choose_spec.1.2.choose, x.1, huniq.choose)) ?_ ?_ ?_
      · rintro ⟨q₁, m₂⟩ hx
        have hmem := (hmem_PR (q₁, m₂)).mp hx
        have huniq := existsUnique_proj hGQ hmem.2.2
        let q₂ := huniq.choose
        have hq₂m₂ : I q₂ m₂ := huniq.choose_spec.1.1
        let l := huniq.choose_spec.1.2.choose
        have hl_spec := huniq.choose_spec.1.2.choose_spec
        have hq₁_ne_q₂ : q₁ ≠ q₂ := fun h => hmem.2.2 (h ▸ hq₂m₂)
        rcases (hmemUB q₁).mp (mem_sdiff.mp hmem.1).1 with ⟨m₁, hm₁B, hq₁m₁⟩
        have hlm₁ : l ≠ m₁ := by
          intro hEq
          have hm_ne : m₁ ≠ m₂ := fun h => hmem.2.2 (h ▸ hq₁m₁)
          exact hB_disj m₁ hm₁B m₂ hmem.2.1 hm_ne q₂ ⟨hEq ▸ hl_spec.2, hq₂m₂⟩
        have hlR : l ∈ R := hS_line_in_R q₁ hmem.1 m₁ hm₁B hq₁m₁ l hl_spec.1 hlm₁
        have hq₂_not_G : q₂ ∉ G := fun h => (hR_props l hlR).2.2 q₂ h hl_spec.2
        have hq₂S : q₂ ∈ S := mem_sdiff.mpr ⟨(hmemUB q₂).mpr ⟨m₂, hmem.2.1, hq₂m₂⟩, hq₂_not_G⟩
        simp only [PairsL, mem_biUnion, mem_image, mem_erase, mem_filter]
        exact ⟨l, hlR, q₁, ⟨hmem.1, hl_spec.1⟩, q₂, ⟨hq₁_ne_q₂.symm, hq₂S, hl_spec.2⟩, rfl⟩
      · rintro ⟨q₁, m₂⟩ hx ⟨q₁', m₂'⟩ hx' hEq
        have hmem := (hmem_PR (q₁, m₂)).mp hx
        have hmem' := (hmem_PR (q₁', m₂')).mp hx'
        have hq₁_eq : q₁ = q₁' := congrArg (fun z => z.2.1) hEq
        have hq₂_eq : (existsUnique_proj hGQ hmem.2.2).choose =
            (existsUnique_proj hGQ hmem'.2.2).choose := congrArg (fun z => z.2.2) hEq
        have hI1 : I (existsUnique_proj hGQ hmem.2.2).choose m₂ :=
          (existsUnique_proj hGQ hmem.2.2).choose_spec.1.1
        have hI2 : I (existsUnique_proj hGQ hmem.2.2).choose m₂' :=
          hq₂_eq ▸ (existsUnique_proj hGQ hmem'.2.2).choose_spec.1.1
        have hm_eq : m₂ = m₂' := by
          by_contra hne
          exact hB_disj m₂ hmem.2.1 m₂' hmem'.2.1 hne _ ⟨hI1, hI2⟩
        exact Prod.ext hq₁_eq hm_eq
      · rintro ⟨l, q₁, q₂⟩ hmem
        simp only [PairsL, mem_biUnion, mem_image, mem_erase,
          mem_filter] at hmem
        rcases hmem with ⟨l', hl'R, q₁', ⟨hq₁'S, hq₁'l'⟩, q₂', ⟨hne', hq₂'S, hq₂'l'⟩, hEq⟩
        have hleq : l' = l := congrArg Prod.fst hEq
        have hq1eq : q₁' = q₁ := congrArg (fun z => z.2.1) hEq
        have hq2eq : q₂' = q₂ := congrArg (fun z => z.2.2) hEq
        subst hleq; subst hq1eq; subst hq2eq
        rcases (hmemUB q₂').mp (mem_sdiff.mp hq₂'S).1 with ⟨m₂, hm₂B, hq₂m₂⟩
        have hnq₁ : ¬ I q₁' m₂ := fun hq₁m₂ =>
          (hR_props l' hl'R).2.1 (line_eq_of_two_pts hGQ hne'.symm hq₁'l' hq₂'l' hq₁m₂ hq₂m₂ ▸ hm₂B)
        refine ⟨(q₁', m₂), (hmem_PR (q₁', m₂)).mpr ⟨hq₁'S, hm₂B, hnq₁⟩, ?_⟩
        have huniq := existsUnique_proj hGQ hnq₁
        have hq₂_eq : huniq.choose = q₂' :=
          (huniq.choose_spec.2 q₂' ⟨hq₂m₂, l', hq₁'l', hq₂'l'⟩).symm
        have hl_spec := huniq.choose_spec.1.2.choose_spec
        have hl_eq : huniq.choose_spec.1.2.choose = l' :=
          line_eq_of_two_pts hGQ hne'.symm hl_spec.1 (hq₂_eq ▸ hl_spec.2) hq₁'l' hq₂'l'
        exact Prod.ext hl_eq (Prod.ext rfl hq₂_eq)
    rw [← hcard_PL, ← hbij, hcard_PR]
  have hsum_sq : ∑ l ∈ R, (k l) ^ 2 = S.card * (s + t) := by
    have hstep : ∀ l ∈ R, (k l) ^ 2 = k l * (k l - 1) + k l := by
      intro l _; cases k l with
      | zero => simp
      | succ m => simp only [Nat.add_sub_cancel]; ring
    rw [sum_congr rfl hstep, sum_add_distrib, hsum2, hsum1]; ring
  have hCS : (∑ l ∈ R, k l) ^ 2 ≤ R.card * ∑ l ∈ R, (k l) ^ 2 := by
    have hCS_z : ((∑ l ∈ R, (k l : ℤ)) ^ 2) ≤ (R.card : ℤ) * (∑ l ∈ R, ((k l : ℤ) ^ 2)) := by
      simpa using sum_mul_sq_le_sq_mul_sq R (fun _ => (1 : ℤ)) (fun l => (k l : ℤ))
    have hCS_z' : (((∑ l ∈ R, k l) ^ 2 : ℕ) : ℤ) ≤ ((R.card * ∑ l ∈ R, (k l) ^ 2 : ℕ) : ℤ) := by
      push_cast; exact hCS_z
    exact_mod_cast hCS_z'
  rw [hsum1, hsum_sq] at hCS
  have hineq : S.card * t ^ 2 ≤ R.card * (s + t) := by
    have h1 : S.card * (S.card * t ^ 2) ≤ S.card * (R.card * (s + t)) := by
      calc S.card * (S.card * t ^ 2) = (S.card * t) ^ 2 := by ring
        _ ≤ R.card * (S.card * (s + t)) := hCS
        _ = S.card * (R.card * (s + t)) := by ring
    exact Nat.le_of_mul_le_mul_left h1 hS_pos
  have hident : ((R.card : ℤ) * ((s : ℤ) + (t : ℤ)) - (S.card : ℤ) * (t : ℤ) ^ 2) =
      (s : ℤ) * ((t : ℤ) - 1) * ((t : ℤ) ^ 2 - (s : ℤ) * ((d : ℤ) - 1)) := by
    have hR_z : (R.card : ℤ) = ((t : ℤ) + 1) * ((s : ℤ) * (t : ℤ) + 1) -
        ((d : ℤ) + ((s : ℤ) + 1) + (d : ℤ) * ((s : ℤ) + 1) * ((t : ℤ) - 1)) := by
      have hcast : ((R.card + (d + (s + 1) + d * (s + 1) * (t - 1)) : ℕ) : ℤ) =
          (((t + 1) * (s * t + 1) : ℕ) : ℤ) := by exact_mod_cast hR_card_add
      have ht1 : ((t - 1 : ℕ) : ℤ) = (t : ℤ) - 1 := by omega
      push_cast [ht1] at hcast
      linarith only [hcast]
    have hS_z : (S.card : ℤ) = ((s : ℤ) + 1) * ((s : ℤ) + 1 - (d : ℤ)) := by
      have hcast : (S.card : ℤ) = (((s + 1) * (s + 1 - d) : ℕ) : ℤ) := by exact_mod_cast hS_card
      have hsd : ((s + 1 - d : ℕ) : ℤ) = (s : ℤ) + 1 - (d : ℤ) := by omega
      push_cast [hsd] at hcast
      exact hcast
    rw [hR_z, hS_z]; ring
  have hnonneg : (0 : ℤ) ≤ (s : ℤ) * ((t : ℤ) - 1) * ((t : ℤ) ^ 2 - (s : ℤ) * ((d : ℤ) - 1)) := by
    rw [← hident]
    have hineq_z : (S.card : ℤ) * (t : ℤ) ^ 2 ≤ (R.card : ℤ) * ((s : ℤ) + (t : ℤ)) := by
      exact_mod_cast hineq
    linarith only [hineq_z]
  have hst_pos : (0 : ℤ) < (s : ℤ) * ((t : ℤ) - 1) := mul_pos (by omega) (by omega)
  have hfinal_z : (0 : ℤ) ≤ (t : ℤ) ^ 2 - (s : ℤ) * ((d : ℤ) - 1) :=
    nonneg_of_mul_nonneg_right hnonneg hst_pos
  have hd1_z : ((d - 1 : ℕ) : ℤ) = (d : ℤ) - 1 := by omega
  have hfinal_z' : ((s * (d - 1) : ℕ) : ℤ) ≤ ((t ^ 2 : ℕ) : ℤ) := by
    push_cast [hd1_z]; linarith only [hfinal_z]
  exact_mod_cast hfinal_z'

end GQ

lemma main_proof : ∀ (s t : ℕ), t < s → 2 ≤ t → (s + 1).Prime →
    ∀ (P L : Type) [Finite P] [Finite L] (I : P → L → Prop), IsGQ s t I →
    ∀ (σ : Equiv.Perm P) (τ : Equiv.Perm L),
      (∀ p l, I (σ p) (τ l) ↔ I p l) → orderOf (σ, τ) = s + 1 →
      s * ⌈(⌈((t : ℚ) ^ 2) / ((s : ℚ) + 1)⌉ : ℚ) * (((s : ℚ) + 1) / (t : ℚ))⌉₊ ≤ t * (s + t) := by
  classical
  intro s t hts ht2 hp P L _ _ I hGQ σ τ hauto hord
  letI : Fintype P := Fintype.ofFinite P
  letI : Fintype L := Fintype.ofFinite L
  have hpow : (σ, τ) ^ (s + 1) = 1 := hord ▸ pow_orderOf_eq_one (σ, τ)
  have hσpow : σ ^ (s + 1) = 1 := by
    have := congrArg Prod.fst hpow; simpa [Prod.pow_fst] using this
  have hτpow : τ ^ (s + 1) = 1 := by
    have := congrArg Prod.snd hpow; simpa [Prod.pow_snd] using this
  have hL_nonempty : Nonempty L := by
    by_contra hLempty
    have hPempty : IsEmpty P := by
      refine ⟨fun p => ?_⟩
      have hcard := card_lines_through_pt hGQ p
      have hzero : (univ.filter (fun l : L => I p l)).card = 0 := by
        haveI : IsEmpty L := not_nonempty_iff.mp hLempty
        simp
      omega
    haveI : IsEmpty L := not_nonempty_iff.mp hLempty
    haveI : IsEmpty P := hPempty
    have h1 : (σ, τ) = 1 := Prod.ext (Subsingleton.elim _ _) (Subsingleton.elim _ _)
    rw [h1, orderOf_one] at hord
    omega
  obtain ⟨l_init⟩ := hL_nonempty
  have hcardL : Fintype.card L = (t + 1) * (s * t + 1) := card_L_of_nonempty_L hGQ l_init
  have hnofix : ∀ x : P, σ x ≠ x := no_fixed_points hts ht2 hp hGQ σ τ hauto hord
  let Lfix : Finset L := univ.filter (fun l => τ l = l)
  let Lnonfix : Finset L := univ.filter (fun l => τ l ≠ l)
  let r := Lfix.card
  have hdiv_nonfix : (s + 1) ∣ Lnonfix.card := prime_dvd_card_not_fixed hp hτpow
  have hsplitL : r + Lnonfix.card = (t + 1) * (s * t + 1) := by
    have hdisj : Disjoint Lfix Lnonfix := by
      rw [disjoint_left]
      intro l h1 h2; exact (mem_filter.mp h2).2 (mem_filter.mp h1).2
    have hunion : Lfix ∪ Lnonfix = univ := by ext l; simp [Lfix, Lnonfix, em]
    rw [← card_union_of_disjoint hdisj, hunion, card_univ, hcardL]
  have hdiv_r : (s + 1) ∣ (r + t ^ 2 - 1) := by
    rcases hdiv_nonfix with ⟨c, hc⟩
    have ht2_ge : 1 ≤ t ^ 2 := by nlinarith only [ht2]
    have hident : r + t ^ 2 - 1 + c * (s + 1) = (s + 1) * (t ^ 2 + t) := by
      have h1 : r + c * (s + 1) = (t + 1) * (s * t + 1) := by linarith only [hsplitL, hc]
      have h2 : (t + 1) * (s * t + 1) + t ^ 2 = (s + 1) * (t ^ 2 + t) + 1 := by ring
      omega
    have hle : c ≤ t ^ 2 + t := by nlinarith only [hident]
    refine ⟨t ^ 2 + t - c, ?_⟩
    have hmul : (s + 1) * (t ^ 2 + t - c) = (s + 1) * (t ^ 2 + t) - (s + 1) * c :=
      Nat.mul_sub_left_distrib _ _ _
    have hcomm : (s + 1) * c = c * (s + 1) := mul_comm _ _
    omega
  have hr_pos : 1 ≤ r := by
    by_contra hr0
    have hr_eq : r = 0 := by omega
    rw [hr_eq, zero_add] at hdiv_r
    have hfac : t ^ 2 - 1 = (t - 1) * (t + 1) := by
      have h1 : (t - 1) * (t + 1) + 1 = t ^ 2 := by
        cases t with
        | zero => omega
        | succ k => simp only [Nat.add_sub_cancel]; ring
      omega
    rw [hfac] at hdiv_r
    rcases hp.dvd_mul.mp hdiv_r with h1 | h2
    · exact Nat.not_dvd_of_pos_of_lt (by omega) (by omega) h1
    · exact Nat.not_dvd_of_pos_of_lt (by omega) (by omega) h2
  obtain ⟨M, hM_eq⟩ := hdiv_r
  have hLfix_disj : ∀ l₁ ∈ Lfix, ∀ l₂ ∈ Lfix, l₁ ≠ l₂ → ∀ p : P, ¬ (I p l₁ ∧ I p l₂) := by
    intro l₁ hl₁ l₂ hl₂ hne p ⟨hp₁, hp₂⟩
    have hτ₁ : τ l₁ = l₁ := (mem_filter.mp hl₁).2
    have hτ₂ : τ l₂ = l₂ := (mem_filter.mp hl₂).2
    have hσp₁ : I (σ p) l₁ := hτ₁ ▸ (hauto p l₁).mpr hp₁
    have hσp₂ : I (σ p) l₂ := hτ₂ ▸ (hauto p l₂).mpr hp₂
    exact hne (line_eq_of_two_pts hGQ (hnofix p) hσp₁ hp₁ hσp₂ hp₂)
  obtain ⟨l₀, hl₀⟩ := card_pos.mp (by omega : 0 < Lfix.card)
  have hPl₀_nonempty : (univ.filter (fun p : P => I p l₀)).Nonempty :=
    card_pos.mp (by rw [card_pts_on_line hGQ l₀]; omega)
  obtain ⟨x, hx⟩ := hPl₀_nonempty
  have hxl₀ : I x l₀ := (mem_filter.mp hx).2
  let OtherLines : Finset L := (univ.filter (fun m : L => I x m)).erase l₀
  have hOL_card : OtherLines.card = t := by
    have hl₀mem : l₀ ∈ univ.filter (fun m : L => I x m) :=
      mem_filter.mpr ⟨mem_univ _, hxl₀⟩
    rw [card_erase_of_mem hl₀mem, card_lines_through_pt hGQ x]
    omega
  have hx_not_l : ∀ l ∈ Lfix.erase l₀, ¬ I x l := fun l hl h =>
    hLfix_disj l (mem_of_mem_erase hl) l₀ hl₀ (ne_of_mem_erase hl) x ⟨h, hxl₀⟩
  let projTo : L → L := fun l =>
    if hl : l ∈ Lfix.erase l₀ then (existsUnique_proj hGQ (hx_not_l l hl)).choose_spec.1.2.choose
    else l₀
  have hproj_mem_OL : ∀ l ∈ Lfix.erase l₀, projTo l ∈ OtherLines := by
    intro l hl
    have hl_fix : l ∈ Lfix := mem_of_mem_erase hl
    have hl_ne : l ≠ l₀ := ne_of_mem_erase hl
    have hspec := (existsUnique_proj hGQ (hx_not_l l hl)).choose_spec
    let q := (existsUnique_proj hGQ (hx_not_l l hl)).choose
    let m := hspec.1.2.choose
    have hxm : I x m := hspec.1.2.choose_spec.1
    have hqm : I q m := hspec.1.2.choose_spec.2
    have hql : I q l := hspec.1.1
    have hml₀ : m ≠ l₀ := fun h => hLfix_disj l hl_fix l₀ hl₀ hl_ne q ⟨hql, h ▸ hqm⟩
    dsimp only [projTo]
    rw [dif_pos hl]
    exact mem_erase.mpr ⟨hml₀, mem_filter.mpr ⟨mem_univ _, hxm⟩⟩
  have hOL_nonempty : OtherLines.Nonempty := card_pos.mp (by omega)
  have hsum_fib : ∑ m ∈ OtherLines, ((Lfix.erase l₀).filter (fun l => projTo l = m)).card = r - 1 := by
    rw [← card_biUnion]
    · have hunion : OtherLines.biUnion (fun m => (Lfix.erase l₀).filter (fun l => projTo l = m)) =
          Lfix.erase l₀ := by
        ext l
        simp only [mem_biUnion, mem_filter]
        constructor
        · rintro ⟨_, _, hl, _⟩; exact hl
        · intro hl; exact ⟨projTo l, hproj_mem_OL l hl, hl, rfl⟩
      rw [hunion, card_erase_of_mem hl₀]
    · intro m₁ _ m₂ _ hne
      change Disjoint _ _
      rw [disjoint_left]
      intro l hl₁ hl₂
      exact hne ((mem_filter.mp hl₁).2.symm.trans (mem_filter.mp hl₂).2)
  obtain ⟨m₀, hm₀_OL, hm₀_ge⟩ : ∃ m₀ ∈ OtherLines,
      r - 1 ≤ t * ((Lfix.erase l₀).filter (fun l => projTo l = m₀)).card := by
    by_contra hall
    push_neg at hall
    have hlt : ∑ m ∈ OtherLines, ((Lfix.erase l₀).filter (fun l => projTo l = m)).card * t <
        ∑ m ∈ OtherLines, (r - 1) := by
      refine sum_lt_sum_of_nonempty hOL_nonempty fun m hm => ?_
      have := hall m hm; linarith only [this]
    rw [← sum_mul, hsum_fib, sum_const, smul_eq_mul, hOL_card] at hlt
    linarith only [hlt]
  have hxm₀ : I x m₀ := (mem_filter.mp (mem_of_mem_erase hm₀_OL)).2
  have hm₀_ne_l₀ : m₀ ≠ l₀ := ne_of_mem_erase hm₀_OL
  have hm₀_not_fix : τ m₀ ≠ m₀ := by
    intro hfix
    have hm₀_in : m₀ ∈ Lfix := mem_filter.mpr ⟨mem_univ _, hfix⟩
    exact hLfix_disj m₀ hm₀_in l₀ hl₀ hm₀_ne_l₀ x ⟨hxm₀, hxl₀⟩
  let A : Finset L := Lfix.filter (fun l => ∃ p : P, I p l ∧ I p m₀)
  let B : Finset L := univ.image (fun i : Fin (s + 1) => (τ ^ i.val) m₀)
  let d := A.card
  have hl₀_A : l₀ ∈ A := mem_filter.mpr ⟨hl₀, x, hxl₀, hxm₀⟩
  have hd1 : 1 ≤ d := card_pos.mpr ⟨l₀, hl₀_A⟩
  have hfib_sub : (Lfix.erase l₀).filter (fun l => projTo l = m₀) ⊆ A.erase l₀ := by
    intro l hl
    rw [mem_filter] at hl
    have hl_fix : l ∈ Lfix := mem_of_mem_erase hl.1
    have hl_ne : l ≠ l₀ := ne_of_mem_erase hl.1
    have hproj_eq : projTo l = m₀ := hl.2
    have hspec := (existsUnique_proj hGQ (hx_not_l l hl.1)).choose_spec
    have hm_eq : hspec.1.2.choose = m₀ := by
      dsimp only [projTo] at hproj_eq
      rw [dif_pos hl.1] at hproj_eq
      exact hproj_eq
    have hqm₀ : I (existsUnique_proj hGQ (hx_not_l l hl.1)).choose m₀ := by
      have h2 := hspec.1.2.choose_spec.2
      rwa [hm_eq] at h2
    exact mem_erase.mpr ⟨hl_ne, mem_filter.mpr ⟨hl_fix,
      (existsUnique_proj hGQ (hx_not_l l hl.1)).choose, hspec.1.1, hqm₀⟩⟩
  have hd_pigeon : r - 1 ≤ t * (d - 1) := by
    have hle : ((Lfix.erase l₀).filter (fun l => projTo l = m₀)).card ≤ d - 1 := by
      have := card_le_card hfib_sub
      rwa [card_erase_of_mem hl₀_A] at this
    exact le_trans hm₀_ge (Nat.mul_le_mul_left t hle)
  have hauto_pow : ∀ (k : ℕ) (p : P) (l : L), I ((σ ^ k) p) ((τ ^ k) l) ↔ I p l := by
    intro k; induction k with
    | zero => intro p l; simp
    | succ k ih =>
      intro p l
      rw [pow_succ', pow_succ', Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, hauto, ih]
  have hfix_pow : ∀ (k : ℕ) (l : L), τ l = l → (τ ^ k) l = l := by
    intro k l hl; induction k with
    | zero => simp
    | succ k ih => rw [pow_succ', Equiv.Perm.mul_apply, ih, hl]
  have hB_inj : Function.Injective (fun i : Fin (s + 1) => (τ ^ i.val) m₀) :=
    prime_orbit_inj hp hτpow hm₀_not_fix
  have hB_card : B.card = s + 1 := by
    rw [card_image_of_injective _ hB_inj, card_univ, Fintype.card_fin]
  have hσx_inj : Function.Injective (fun i : Fin (s + 1) => (σ ^ i.val) x) :=
    prime_orbit_inj hp hσpow (hnofix x)
  have hA_disj : ∀ l₁ ∈ A, ∀ l₂ ∈ A, l₁ ≠ l₂ → ∀ p : P, ¬ (I p l₁ ∧ I p l₂) :=
    fun l₁ hl₁ l₂ hl₂ hne p => hLfix_disj l₁ (mem_filter.mp hl₁).1
      l₂ (mem_filter.mp hl₂).1 hne p
  have hAB_meet : ∀ l ∈ A, ∀ m ∈ B, ∃ p : P, I p l ∧ I p m := by
    intro l hlA m hmB
    rcases mem_filter.mp hlA with ⟨hlfix, p, hpl, hpm₀⟩
    rcases mem_image.mp hmB with ⟨i, _, rfl⟩
    have hτl : τ l = l := (mem_filter.mp hlfix).2
    refine ⟨(σ ^ i.val) p, ?_, (hauto_pow i.val p m₀).mpr hpm₀⟩
    rw [← hfix_pow i.val l hτl]
    exact (hauto_pow i.val p l).mpr hpl
  have hB_disj : ∀ m₁ ∈ B, ∀ m₂ ∈ B, m₁ ≠ m₂ → ∀ y : P, ¬ (I y m₁ ∧ I y m₂) := by
    intro m₁ hm₁ m₂ hm₂ hne y ⟨hym₁, hym₂⟩
    rcases mem_image.mp hm₁ with ⟨i, _, rfl⟩
    rcases mem_image.mp hm₂ with ⟨j, _, rfl⟩
    have hij : i ≠ j := fun h => hne (by rw [h])
    have hτl₀ : τ l₀ = l₀ := (mem_filter.mp hl₀).2
    have hpi_l₀ : I ((σ ^ i.val) x) l₀ := by
      rw [← hfix_pow i.val l₀ hτl₀]; exact (hauto_pow i.val x l₀).mpr hxl₀
    have hpj_l₀ : I ((σ ^ j.val) x) l₀ := by
      rw [← hfix_pow j.val l₀ hτl₀]; exact (hauto_pow j.val x l₀).mpr hxl₀
    have hpi_m : I ((σ ^ i.val) x) ((τ ^ i.val) m₀) := (hauto_pow i.val x m₀).mpr hxm₀
    have hpj_m : I ((σ ^ j.val) x) ((τ ^ j.val) m₀) := (hauto_pow j.val x m₀).mpr hxm₀
    have hp_ne : (σ ^ i.val) x ≠ (σ ^ j.val) x := fun h => hij (hσx_inj h)
    by_cases hyl₀ : I y l₀
    · by_cases hyi : y = (σ ^ i.val) x
      · subst hyi
        have hEq : (τ ^ j.val) m₀ = l₀ :=
          line_eq_of_two_pts hGQ hp_ne hym₂ hpj_m hpi_l₀ hpj_l₀
        have : τ ((τ ^ j.val) m₀) = (τ ^ j.val) m₀ := hEq ▸ hτl₀
        have hcomm : (τ ^ j.val) (τ m₀) = (τ ^ j.val) m₀ := by
          rw [← Equiv.Perm.mul_apply, ← pow_succ, pow_succ', Equiv.Perm.mul_apply, this]
        exact hm₀_not_fix ((τ ^ j.val).injective hcomm)
      · have hEq : (τ ^ i.val) m₀ = l₀ :=
          line_eq_of_two_pts hGQ hyi hym₁ hpi_m hyl₀ hpi_l₀
        have : τ ((τ ^ i.val) m₀) = (τ ^ i.val) m₀ := hEq ▸ hτl₀
        have hcomm : (τ ^ i.val) (τ m₀) = (τ ^ i.val) m₀ := by
          rw [← Equiv.Perm.mul_apply, ← pow_succ, pow_succ', Equiv.Perm.mul_apply, this]
        exact hm₀_not_fix ((τ ^ i.val).injective hcomm)
    · exact hp_ne ((existsUnique_proj hGQ hyl₀).unique
        ⟨hpi_l₀, (τ ^ i.val) m₀, hym₁, hpi_m⟩ ⟨hpj_l₀, (τ ^ j.val) m₀, hym₂, hpj_m⟩)
  have hgrid : s * (d - 1) ≤ t ^ 2 :=
    grid_bound hts ht2 hGQ rfl hd1 hB_card hA_disj hB_disj hAB_meet
  have hM_split : (r - 1) + t ^ 2 = (s + 1) * M := by omega
  have hM_ge_nat : (t ^ 2 : ℚ) / ((s : ℚ) + 1) ≤ (M : ℚ) := by
    have hsp : (0 : ℚ) < (s : ℚ) + 1 := by positivity
    rw [div_le_iff₀ hsp]
    have hnat : t ^ 2 ≤ M * (s + 1) := by nlinarith only [hM_split]
    exact_mod_cast hnat
  have hceil1_le_M : (⌈((t : ℚ) ^ 2) / ((s : ℚ) + 1)⌉ : ℚ) ≤ (M : ℚ) := by
    have h1 : ⌈((t : ℚ) ^ 2) / ((s : ℚ) + 1)⌉ ≤ (M : ℤ) := Int.ceil_le.mpr hM_ge_nat
    exact_mod_cast h1
  have hceil2_le : ⌈(⌈((t : ℚ) ^ 2) / ((s : ℚ) + 1)⌉ : ℚ) * (((s : ℚ) + 1) / (t : ℚ))⌉₊ ≤
      t + (d - 1) := by
    refine Nat.ceil_le.mpr ?_
    have htp : (0 : ℚ) < (t : ℚ) := by positivity
    have hsp : (0 : ℚ) ≤ ((s : ℚ) + 1) / (t : ℚ) := by positivity
    calc (⌈((t : ℚ) ^ 2) / ((s : ℚ) + 1)⌉ : ℚ) * (((s : ℚ) + 1) / (t : ℚ))
        ≤ (M : ℚ) * (((s : ℚ) + 1) / (t : ℚ)) := mul_le_mul_of_nonneg_right hceil1_le_M hsp
      _ = ((M * (s + 1) : ℕ) : ℚ) / (t : ℚ) := by push_cast; ring
      _ ≤ ((t + (d - 1) : ℕ) : ℚ) := by
        rw [div_le_iff₀ htp]
        have hnat : M * (s + 1) ≤ (t + (d - 1)) * t := by nlinarith only [hM_split, hd_pigeon]
        exact_mod_cast hnat
  calc s * ⌈(⌈((t : ℚ) ^ 2) / ((s : ℚ) + 1)⌉ : ℚ) * (((s : ℚ) + 1) / (t : ℚ))⌉₊
      ≤ s * (t + (d - 1)) := Nat.mul_le_mul_left s hceil2_le
    _ = s * t + s * (d - 1) := by ring
    _ ≤ s * t + t ^ 2 := Nat.add_le_add_left hgrid (s * t)
    _ = t * (s + t) := by ring

end OMA.Proof_arxiv_1809_05569

theorem OMA.solution : type_of% @OMA.S_arxiv_1809_05569.main :=
  OMA.Proof_arxiv_1809_05569.main_proof
