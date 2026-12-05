import OMAStatements.S_oeis_a227937

-- Problem: A227937 n divides a(n+k) for n coprime to 6: every S_N orbit has size divisible by n
-- Upstream: formal-conjectures :0 (declaration OMA.S_oeis_a227937.main)
-- Credit: @weizj99 (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.
import Mathlib

namespace A227937

abbrev Good (N : ℕ) := {P : Finpartition (Finset.univ : Finset (Fin N)) //
  ∀ b ∈ P.parts, b.card = 2 ∨ b.card = 3}

def relabelOrder {N : ℕ} (g : Equiv.Perm (Fin N)) :
    Finset (Fin N) ≃o Finset (Fin N) where
  toEquiv := g.finsetCongr
  map_rel_iff' := Finset.map_subset_map

def relabel {N : ℕ} (g : Equiv.Perm (Fin N)) (P : Good N) : Good N := by
  refine ⟨(P.val.map (relabelOrder g)).copy (relabelOrder g).map_top, ?_⟩
  intro b hb
  obtain ⟨c, hc, rfl⟩ := Finset.mem_map.mp hb
  change (c.map g.toEmbedding).card = 2 ∨ (c.map g.toEmbedding).card = 3
  simpa only [Finset.card_map] using P.property c hc

instance relabelAction {N : ℕ} : MulAction (Equiv.Perm (Fin N)) (Good N) where
  smul := relabel
  one_smul P := by
    apply Subtype.ext
    apply Finpartition.ext
    change P.val.parts.map (relabelOrder 1).toEquiv.toEmbedding = P.val.parts
    have he : (relabelOrder (1 : Equiv.Perm (Fin N))).toEquiv.toEmbedding =
        Function.Embedding.refl _ := by
      apply Function.Embedding.ext
      intro s
      exact Finset.map_refl
    rw [he, Finset.map_refl]
  mul_smul g k P := by
    apply Subtype.ext
    apply Finpartition.ext
    change P.val.parts.map (relabelOrder (g * k)).toEquiv.toEmbedding =
      (P.val.parts.map (relabelOrder k).toEquiv.toEmbedding).map
        (relabelOrder g).toEquiv.toEmbedding
    rw [Finset.map_map]
    apply congrArg (fun e => P.val.parts.map e)
    apply Function.Embedding.ext
    intro s
    change s.map (g * k).toEmbedding = (s.map k.toEmbedding).map g.toEmbedding
    rw [Finset.map_map]
    rfl

theorem maps_block {N : ℕ} (P : Good N)
    (g : MulAction.stabilizer (Equiv.Perm (Fin N)) P) (s : Finset (Fin N))
    (hs : s ∈ P.val.parts) : s.map g.val.toEmbedding ∈ P.val.parts := by
  have hg : g.val • P = P := g.property
  have he := congrArg (fun Q : Good N => Q.val.parts) hg
  rw [← he]
  exact Finset.mem_map_of_mem (relabelOrder g.val).toEquiv.toEmbedding hs

/-- The block action controls the image, and restriction to each block controls the kernel. -/
theorem stabilizer_card_dvd {N : ℕ}
    (P : Finpartition (Finset.univ : Finset (Fin N)))
    (H : Subgroup (Equiv.Perm (Fin N)))
    (h : ∀ g : H, ∀ s ∈ P.parts, s.map g.val.toEmbedding ∈ P.parts) :
    Nat.card H ∣ P.parts.card.factorial * ∏ b : P.parts, b.val.card.factorial := by
  classical
  let f : H →* Equiv.Perm P.parts :=
    { toFun := fun g => Equiv.Perm.subtypePermOfFintype g.val.finsetCongr (fun s hs => h g s hs)
      map_one' := by
        apply Equiv.ext
        intro b
        apply Subtype.ext
        exact Finset.map_refl
      map_mul' := by
        intro g k
        apply Equiv.ext
        intro b
        apply Subtype.ext
        change b.val.map (g.val * k.val).toEmbedding =
          (b.val.map k.val.toEmbedding).map g.val.toEmbedding
        rw [Finset.map_map]
        rfl }
  have keeps (g : f.ker) (b : P.parts) :
      b.val.map g.val.val.toEmbedding = b.val := by
    have hg : f g.val = 1 := g.property
    exact congrArg Subtype.val (Equiv.congr_fun hg b)
  let d : f.ker →* (∀ b : P.parts, Equiv.Perm b.val) :=
    { toFun := fun g b => g.val.val.subtypePermOfFintype (fun x hx => by
        rw [← keeps g b]
        exact Finset.mem_map_of_mem _ hx)
      map_one' := by
        funext b
        apply Equiv.ext
        intro x
        apply Subtype.ext
        rfl
      map_mul' := by
        intro g k
        funext b
        apply Equiv.ext
        intro x
        apply Subtype.ext
        rfl }
  have hd : Function.Injective d := by
    intro g k he
    apply Subtype.ext
    apply Subtype.ext
    apply Equiv.ext
    intro x
    obtain ⟨b, hb, hx⟩ := P.exists_mem (Finset.mem_univ x)
    exact congrArg Subtype.val (Equiv.congr_fun (congrFun he ⟨b, hb⟩) ⟨x, hx⟩)
  have hker : Nat.card f.ker ∣ ∏ b : P.parts, b.val.card.factorial := by
    simpa only [Nat.card_eq_fintype_card, Fintype.card_pi, Fintype.card_perm,
      Fintype.card_coe] using Subgroup.card_dvd_of_injective d hd
  have hrange : Nat.card f.range ∣ P.parts.card.factorial := by
    simpa only [Nat.card_eq_fintype_card, Fintype.card_perm, Fintype.card_coe]
      using f.range.card_subgroup_dvd_card
  rw [← f.ker.index_mul_card, Subgroup.index_ker]
  exact Nat.mul_dvd_mul hrange hker

/-- The largest multiple of n below or equal to N lies strictly above b. -/
theorem factorial_interval {n b N : ℕ} (hn : 0 < n) (hle : n ≤ N)
    (hb : 2 * b ≤ N) : b.factorial * n ∣ N.factorial := by
  let q := n * (N / n)
  have hq : q ≤ N := Nat.mul_div_le N n
  have hsum : N % n + q = N := Nat.mod_add_div N n
  have hr : N % n < n := Nat.mod_lt N hn
  have hqn : n ≤ q := by
    have hquot : 1 ≤ N / n := (Nat.le_div_iff_mul_le hn).2 (by simpa)
    simpa [q] using Nat.mul_le_mul_left n hquot
  have hbq : b < q := by omega
  have hd : n ∣ q := ⟨N / n, rfl⟩
  obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero (show q ≠ 0 by omega)
  rw [hm] at hd hbq hq
  have h := Nat.mul_dvd_mul (Nat.factorial_dvd_factorial (show b ≤ m by omega)) hd
  exact (show b.factorial * n ∣ (m + 1).factorial by
    simpa only [Nat.factorial_succ, Nat.mul_comm m.factorial (m + 1)] using h).trans
    (Nat.factorial_dvd_factorial hq)

theorem orbit_dvd_of_bounds {n N b w s o : ℕ} (hn : 0 < n) (hle : n ≤ N)
    (hb : 2 * b ≤ N) (hw : n.Coprime w) (hs : s ∣ b.factorial * w)
    (ho : o * s = N.factorial) : n ∣ o := by
  have hdiv := factorial_interval hn hle hb
  rw [← ho] at hdiv
  have h := hdiv.trans (Nat.mul_dvd_mul_left o hs)
  have h' : b.factorial * n ∣ b.factorial * (o * w) := by
    simpa only [mul_left_comm o b.factorial w] using h
  have hn' : n ∣ o * w := Nat.dvd_of_mul_dvd_mul_left (Nat.factorial_pos _) h'
  exact hw.dvd_of_dvd_mul_right hn'

theorem block_bounds {N n : ℕ} (P : Finpartition (Finset.univ : Finset (Fin N)))
    (hP : ∀ b ∈ P.parts, b.card = 2 ∨ b.card = 3)
    (h2 : n.Coprime 2) (h3 : n.Coprime 3) :
    2 * P.parts.card ≤ N ∧ n.Coprime (∏ b : P.parts, b.val.card.factorial) := by
  classical
  constructor
  · calc
      2 * P.parts.card = ∑ _b ∈ P.parts, 2 := by simp [mul_comm]
      _ ≤ ∑ b ∈ P.parts, b.card := Finset.sum_le_sum fun b hb => by
        rcases hP b hb with h | h <;> omega
      _ = N := by simpa using P.sum_card_parts
  · apply Nat.Coprime.prod_right
    intro b _
    rcases hP b.val b.property with h | h
    · simpa only [h, Nat.factorial_two] using h2
    · rw [h]
      exact (show n.Coprime (3 * 2) from Nat.coprime_mul_iff_right.mpr ⟨h3, h2⟩)

theorem dvd_card_of_orbits {G X : Type*} [Group G] [MulAction G X] [Finite X]
    (n : ℕ) (h : ∀ x : X, n ∣ Nat.card (MulAction.orbit G x)) : n ∣ Nat.card X := by
  classical
  let _ := Fintype.ofFinite (Quotient (MulAction.orbitRel G X))
  rw [Nat.card_congr (MulAction.selfEquivSigmaOrbits G X), Nat.card_sigma]
  exact Finset.dvd_sum fun i _ => h i.out

theorem orbit_divisibility {N n : ℕ} (P : Good N) (hn : 0 < n) (hle : n ≤ N)
    (h2 : n.Coprime 2) (h3 : n.Coprime 3) :
    n ∣ Nat.card (MulAction.orbit (Equiv.Perm (Fin N)) P) := by
  classical
  let G := Equiv.Perm (Fin N)
  let H := MulAction.stabilizer G P
  obtain ⟨hb, hw⟩ := block_bounds P.val P.property h2 h3
  have hs := stabilizer_card_dvd P.val H (maps_block P)
  have ho : Nat.card (MulAction.orbit G P) * Nat.card H = N.factorial := by
    rw [← Nat.card_prod, Nat.card_congr (MulAction.orbitProdStabilizerEquivGroup G P)]
    simp only [G, Nat.card_eq_fintype_card, Fintype.card_perm, Fintype.card_fin]
  exact orbit_dvd_of_bounds hn hle hb hw hs ho

end A227937

theorem OMA.solution : type_of% @OMA.S_oeis_a227937.main := by
  classical
  intro n k h2 h3
  have hn : 0 < n := by
    by_contra! hz
    have : n = 0 := by omega
    simp [this] at h2
  change n ∣ Fintype.card (A227937.Good (n + k))
  rw [← Nat.card_eq_fintype_card]
  apply A227937.dvd_card_of_orbits (G := Equiv.Perm (Fin (n + k)))
  intro P
  exact A227937.orbit_divisibility P hn (by omega) h2 h3
