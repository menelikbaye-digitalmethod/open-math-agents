import OMAStatements.S_mo_380680

/-!
# An epimorphism criterion for the amenable direct-square problem

The quotient construction follows R. Hirshon and D. Meier, Theorem 4 of
*Groups with a quotient that contains the original group as a direct factor*
(1992), https://doi.org/10.1017/S0004972700030422.

Finite generation ensures that the increasing union of the proper kernels is
proper. The induced map on the resulting quotient is both injective and onto.
-/

namespace OMA.R_mo_380680_R1

open OMA.S_mo_380680

/-- Every member of a finite generating set has a preimage under the first
endomorphism and a preimage under the second lying in the first one's kernel. -/
def H1 : Prop :=
  ∃ (G : Type) (_ : Group G), Folner G ∧ Nontrivial G ∧
    ∃ (S : Finset G) (a b : G →* G), Subgroup.closure (S : Set G) = ⊤ ∧
      ∀ s ∈ S, (∃ x, a x = s) ∧ ∃ k, a k = 1 ∧ b k = s

/-- The finite-set Følner condition passes to quotient groups. -/
def H2 : Prop :=
  ∀ (G : Type) [Group G] (N : Subgroup G) [N.Normal], Folner G → Folner (G ⧸ N)

/-- Repeatedly take the preimage of the product of the previous kernel with
itself. The union of these kernels gives the self-square quotient. -/
theorem exists_quotient_equiv_square {G : Type} [Group G] [Group.FG G] [Nontrivial G]
    (f : G →* G × G) (hf : Function.Surjective f) :
    ∃ (N : Subgroup G) (_ : N.Normal), N ≠ ⊤ ∧
      Nonempty ((G ⧸ N) ≃* (G ⧸ N) × (G ⧸ N)) := by
  let step (A : Subgroup G) := (A.prod A).comap f
  have step_mono : Monotone step := fun _ _ h => Subgroup.comap_mono (Subgroup.prod_mono h h)
  let K (n : ℕ) := step^[n] (⊥ : Subgroup G)
  have hstep (n : ℕ) : K (n + 1) = step (K n) := Function.iterate_succ_apply' ..
  have monoK : Monotone K := step_mono.monotone_iterate_of_le_map bot_le
  have normalK (n : ℕ) : (K n).Normal := by
    induction n with
    | zero => exact (inferInstance : (⊥ : Subgroup G).Normal)
    | succ n ih =>
      rw [hstep]
      dsimp only [step]
      infer_instance
  have properK (n : ℕ) : K n ≠ ⊤ := by
    induction n with
    | zero => exact bot_ne_top
    | succ n ih =>
      intro h
      apply ih
      apply top_unique
      intro y _
      obtain ⟨x, hx⟩ := hf (y, 1)
      have hmem : x ∈ K (n+1) := h.symm ▸ Subgroup.mem_top x
      rw [hstep] at hmem
      have hfst : (f x).1 ∈ K n := hmem.1
      simpa [hx] using hfst
  let N := iSup K
  let _ : N.Normal := Subgroup.iSup_normal K
  have memN (x : G) : x ∈ N ↔ ∃ n, x ∈ K n := Subgroup.mem_iSup_of_directed monoK.directed_le
  have proper : N ≠ ⊤ := by
    intro htop
    obtain ⟨s, hs⟩ := Group.fg_def.mp (inferInstance : Group.FG G)
    have hall (x : G) : ∃ n, x ∈ K n := (memN x).mp (htop.symm ▸ Subgroup.mem_top x)
    choose stage hstage using hall
    apply properK (s.sup stage)
    apply top_unique
    rw [← hs]
    exact (Subgroup.closure_le _).mpr fun x hx => monoK (Finset.le_sup hx) (hstage x)
  have fixed (x : G) : x ∈ N ↔ (f x).1 ∈ N ∧ (f x).2 ∈ N := by
    constructor
    · intro hx
      obtain ⟨n, hn⟩ := (memN x).mp hx
      have hpair := monoK (Nat.le_succ n) hn
      rw [hstep] at hpair
      exact ⟨(memN _).mpr ⟨n, hpair.1⟩, (memN _).mpr ⟨n, hpair.2⟩⟩
    · rintro ⟨h₁, h₂⟩
      obtain ⟨i, hi⟩ := (memN _).mp h₁
      obtain ⟨j, hj⟩ := (memN _).mp h₂
      refine (memN _).mpr ⟨max i j + 1, ?_⟩
      rw [hstep]
      exact ⟨monoK (le_max_left i j) hi, monoK (le_max_right i j) hj⟩
  let q := QuotientGroup.mk' N
  let p := (q.prodMap q).comp f
  have hp : Function.Surjective p := by
    rintro ⟨y, z⟩
    obtain ⟨u, rfl⟩ := QuotientGroup.mk'_surjective N y
    obtain ⟨v, rfl⟩ := QuotientGroup.mk'_surjective N z
    obtain ⟨x, hx⟩ := hf (u, v)
    exact ⟨x, by simp [p, q, hx]⟩
  have hker : N = p.ker := by
    ext x
    change x ∈ N ↔ ((q (f x).1, q (f x).2) : (G ⧸ N) × (G ⧸ N)) = 1
    simpa only [Prod.ext_iff, Prod.fst_one, Prod.snd_one, q,
      QuotientGroup.mk'_apply, QuotientGroup.eq_one_iff] using fixed x
  exact ⟨N, inferInstance, proper, ⟨(QuotientGroup.quotientMulEquivOfEq hker).trans
    (QuotientGroup.quotientKerEquivOfSurjective p hp)⟩⟩

theorem main : H1 → H2 → type_of% @OMA.S_mo_380680.main := by
  rintro ⟨G, inst, hF, hnt, S, a, b, hS, hpre⟩ descent
  have hfg : Group.FG G := Group.fg_def.mpr ⟨S, hS⟩
  have generates (A : Subgroup G) (h : ∀ s ∈ S, s ∈ A) : A = ⊤ := by
    apply top_unique
    rw [← hS]
    exact (Subgroup.closure_le _).mpr (fun s hs => h s hs)
  have ha : Function.Surjective a :=
    MonoidHom.range_eq_top.mp (generates a.range fun s hs => (hpre s hs).1)
  have hb : a.ker.map b = ⊤ := by
    apply generates
    intro s hs
    obtain ⟨k, hk, hbk⟩ := (hpre s hs).2
    exact ⟨k, MonoidHom.mem_ker.mpr hk, hbk⟩
  have onto : Function.Surjective (a.prod b) := by
    rintro ⟨u, v⟩
    obtain ⟨x, rfl⟩ := ha u
    have hmem : (b x)⁻¹ * v ∈ a.ker.map b := hb.symm ▸ Subgroup.mem_top _
    obtain ⟨k, hk, hbk⟩ := hmem
    refine ⟨x * k, Prod.ext ?_ ?_⟩
    · change a (x * k) = a x
      simp [map_mul, MonoidHom.mem_ker.mp hk]
    · change b (x * k) = v
      simp [map_mul, hbk]
  obtain ⟨N, normalN, hN, he⟩ := exists_quotient_equiv_square (a.prod b) onto
  exact ⟨G ⧸ N, inferInstance, inferInstance, descent G N hF,
    (QuotientGroup.nontrivial_iff).mpr hN, he⟩

end OMA.R_mo_380680_R1
