import OMAStatements.S_oeis_a320574

-- Reduction oeis-a320574.R1 of A320574: a(n) gives the number of configurations of non-attacking rooks up to symmetry on an n X n chessboard such that the number of disti
-- Credit: @perturbedmuffin
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

namespace OMA.R_oeis_a320574_R1

open OMA.S_oeis_a320574
open scoped BigOperators

private lemma numD_le_of_distance_map {n : ℕ} (σ τ : Equiv.Perm (Fin n))
    (f : Fin n → Fin n) (hf : Function.Injective f)
    (hdist : ∀ a b : Fin n,
      ((a : ℤ) - b)^2 + ((σ a : ℤ) - σ b)^2 =
        ((f a : ℤ) - f b)^2 + ((τ (f a) : ℤ) - τ (f b))^2) :
    numD n σ ≤ numD n τ := by
  unfold numD
  apply Finset.card_le_card
  intro d hd
  obtain ⟨⟨a,b⟩, hab, rfl⟩ := Finset.mem_image.mp hd
  have hab' : a < b := (Finset.mem_filter.mp hab).2
  have hne : f a ≠ f b := fun heq => hab'.ne (hf heq)
  apply Finset.mem_image.mpr
  rcases lt_or_gt_of_ne hne with h | h
  · refine ⟨(f a, f b), by simp [h], (hdist a b).symm⟩
  · refine ⟨(f b, f a), by simp [h], ?_⟩
    rw [hdist a b]
    dsimp
    ring

private lemma revDiffSq {n : ℕ} (a b : Fin n) :
    ((a.rev : ℤ) - b.rev)^2 = ((a : ℤ) - b)^2 := by
  have h (j : Fin n) : ((j.rev : ℕ) : ℤ) = (n : ℤ) - 1 - (j : ℤ) := by
    have hsum : (j.rev : ℕ) + (j : ℕ) + 1 = n := by
      rw [Fin.val_rev]
      have := j.isLt
      omega
    omega
  change (((a.rev : ℕ) : ℤ) - ((b.rev : ℕ) : ℤ))^2 = _
  rw [h, h]
  ring

private lemma numD_inverse_le {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    numD n σ ≤ numD n σ⁻¹ := by
  apply numD_le_of_distance_map σ σ⁻¹ σ σ.injective
  intro a b
  change ((a : ℤ) - b)^2 + ((σ a : ℤ) - σ b)^2 =
    ((σ a : ℤ) - σ b)^2 + (((σ.symm (σ a) : Fin n) : ℤ) - σ.symm (σ b))^2
  rw [σ.symm_apply_apply, σ.symm_apply_apply, add_comm]

private lemma numD_left_rev_le {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    numD n σ ≤ numD n (Fin.revPerm * σ) := by
  apply numD_le_of_distance_map σ (Fin.revPerm * σ) id Function.injective_id
  intro a b
  change ((a : ℤ) - b)^2 + ((σ a : ℤ) - σ b)^2 =
    ((a : ℤ) - b)^2 + (((σ a).rev : ℤ) - (σ b).rev)^2
  rw [revDiffSq]

private lemma numD_right_rev_le {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    numD n σ ≤ numD n (σ * Fin.revPerm) := by
  apply numD_le_of_distance_map σ (σ * Fin.revPerm) Fin.rev Fin.rev_injective
  intro a b
  change ((a : ℤ) - b)^2 + ((σ a : ℤ) - σ b)^2 =
    ((a.rev : ℤ) - b.rev)^2 + ((σ a.rev.rev : ℤ) - σ b.rev.rev)^2
  rw [revDiffSq, Fin.rev_rev, Fin.rev_rev]

private lemma revPerm_mul_self (n : ℕ) : (Fin.revPerm : Equiv.Perm (Fin n)) * Fin.revPerm = 1 := by
  apply Equiv.ext
  intro a
  exact Fin.rev_rev a

@[simp] private lemma numD_inverse {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    numD n σ⁻¹ = numD n σ :=
  le_antisymm (by simpa using numD_inverse_le σ⁻¹) (numD_inverse_le σ)

@[simp] private lemma numD_left_rev {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    numD n (Fin.revPerm * σ) = numD n σ :=
  le_antisymm (by
    have h := numD_left_rev_le (Fin.revPerm * σ)
    rw [← mul_assoc, revPerm_mul_self, one_mul] at h
    exact h) (numD_left_rev_le σ)

@[simp] private lemma numD_right_rev {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    numD n (σ * Fin.revPerm) = numD n σ :=
  le_antisymm (by
    have h := numD_right_rev_le (σ * Fin.revPerm)
    rw [mul_assoc, revPerm_mul_self, mul_one] at h
    exact h) (numD_right_rev_le σ)

private lemma numD_sym {n : ℕ} (t : Bool × Bool × Bool) (σ : Equiv.Perm (Fin n)) :
    numD n (sym t σ) = numD n σ := by
  obtain ⟨x,y,z⟩ := t
  cases x <;> cases y <;> cases z <;> simp [sym]

private lemma rev_inv (n : ℕ) : (Fin.revPerm : Equiv.Perm (Fin n))⁻¹ = Fin.revPerm :=
  Fin.revPerm_symm

private lemma rev_ne_one {n : ℕ} (hn : 1 < n) : (Fin.revPerm : Equiv.Perm (Fin n)) ≠ 1 := by
  intro heq
  let i : Fin n := ⟨0, by omega⟩
  have hv := congrArg (fun g : Equiv.Perm (Fin n) => (g i).val) heq
  change n - (0 + 1) = 0 at hv
  omega

private lemma sym_only_identity {n : ℕ} (hn : 1 < n) {σ : Equiv.Perm (Fin n)}
    (hdiag : σ⁻¹ ≠ σ) (hanti : (Fin.revPerm * σ)⁻¹ ≠ Fin.revPerm * σ)
    (hcenter : Fin.revPerm * σ * Fin.revPerm ≠ σ)
    (t : Bool × Bool × Bool) (h : sym t σ = σ) : t = (false, false, false) := by
  have hrev := rev_ne_one hn
  rcases t with ⟨a, b, c⟩
  cases a <;> cases b <;> cases c <;> simp only [sym, Bool.false_eq_true, if_false, if_true] at h
  · rfl
  · exact (hrev (mul_left_cancel (h.trans (mul_one σ).symm))).elim
  · exact (hrev (mul_right_cancel (h.trans (one_mul σ).symm))).elim
  · exact (hcenter h).elim
  · exact (hdiag h).elim
  · have hinv := congrArg (fun g : Equiv.Perm (Fin n) => g⁻¹) h
    simp only [mul_inv_rev, inv_inv, rev_inv] at hinv
    exact (hcenter ((congrArg (fun g => g * Fin.revPerm) hinv).trans h)).elim
  · have hinv := congrArg (fun g : Equiv.Perm (Fin n) => g⁻¹) h
    simp only [mul_inv_rev, inv_inv, rev_inv] at hinv
    apply False.elim (hcenter ?_)
    rw [mul_assoc, hinv, h]
  · apply False.elim (hanti ?_)
    rw [mul_inv_rev, rev_inv]
    have hcancel : (Fin.revPerm : Equiv.Perm (Fin n)) * Fin.revPerm * σ⁻¹ = σ⁻¹ := by
      rw [revPerm_mul_self, one_mul]
    calc
      σ⁻¹ * Fin.revPerm = Fin.revPerm * (Fin.revPerm * σ⁻¹ * Fin.revPerm) := by
        rw [← mul_assoc, ← mul_assoc, hcancel]
      _ = Fin.revPerm * σ := by rw [h]

private lemma symCompose {n : ℕ} (a b c x y z : Bool) (σ : Equiv.Perm (Fin n)) :
    sym (a, b, c) (sym (x, y, z) σ) =
      sym (Bool.xor a x, Bool.xor b (if a then z else y), Bool.xor c (if a then y else z)) σ := by
  have hleft (s : Equiv.Perm (Fin n)) : Fin.revPerm * (Fin.revPerm * s) = s := by
    rw [← mul_assoc, revPerm_mul_self, one_mul]
  cases a <;> cases b <;> cases c <;> cases x <;> cases y <;> cases z <;>
    simp [sym, mul_inv_rev, rev_inv, mul_assoc, revPerm_mul_self, hleft]

private lemma rookOrbitInjective {n : ℕ} (hn : 1 < n) {σ : Equiv.Perm (Fin n)}
    (hdiag : σ⁻¹ ≠ σ) (hanti : (Fin.revPerm * σ)⁻¹ ≠ Fin.revPerm * σ)
    (hcenter : Fin.revPerm * σ * Fin.revPerm ≠ σ) :
    Function.Injective (fun t => sym t σ) := by
  rintro ⟨a, b, c⟩ ⟨x, y, z⟩ h
  have h' := congrArg (sym (a, if a then c else b, if a then b else c)) h.symm
  have hinv : sym (a, if a then c else b, if a then b else c) (sym (a, b, c) σ) = σ := by
    rw [symCompose]
    cases a <;> cases b <;> cases c <;> rfl
  rw [hinv, symCompose] at h'
  have hid := sym_only_identity hn hdiag hanti hcenter _ h'
  cases a <;> cases b <;> cases c <;> cases x <;> cases y <;> cases z <;> simp_all

private lemma sym_comp {n : ℕ} (s t : Bool × Bool × Bool) (σ : Equiv.Perm (Fin n)) :
    ∃ u, sym s (sym t σ) = sym u σ := by
  rcases s with ⟨a, b, c⟩
  rcases t with ⟨x, y, z⟩
  exact ⟨_, symCompose a b c x y z σ⟩

private lemma sym_inverse {n : ℕ} (s : Bool × Bool × Bool) (σ : Equiv.Perm (Fin n)) :
    ∃ t, sym t (sym s σ) = σ := by
  rcases s with ⟨a, b, c⟩
  refine ⟨(a, if a then c else b, if a then b else c), ?_⟩
  rw [symCompose]
  cases a <;> cases b <;> cases c <;> rfl

private lemma cardOfRegularOrbits {α ι : Type*} [Fintype ι] [DecidableEq α]
    (act : ι → α → α) (placements : Finset α)
    (identity : ∃ e, ∀ x, act e x = x)
    (compose : ∀ s t x, ∃ u, act s (act t x) = act u x)
    (inverse : ∀ t x, ∃ u, act u (act t x) = x)
    (closed : ∀ x ∈ placements, ∀ t, act t x ∈ placements)
    (free : ∀ x ∈ placements, Function.Injective (fun t => act t x)) :
    Fintype.card ι * (placements.image (fun x => Finset.univ.image (fun t => act t x))).card =
      placements.card := by
  let orbit (x : α) := Finset.univ.image (fun t => act t x)
  let orbits := placements.image orbit
  have hmem (x y : α) : y ∈ orbit x ↔ ∃ t, act t x = y := by
    simp [orbit]
  have horbit {x y : α} (hy : y ∈ orbit x) : orbit y = orbit x := by
    obtain ⟨t, rfl⟩ := (hmem x y).mp hy
    obtain ⟨r, hr⟩ := inverse t x
    ext z
    simp only [hmem]
    constructor
    · rintro ⟨s, hs⟩
      obtain ⟨u, hu⟩ := compose s t x
      exact ⟨u, hu.symm.trans hs⟩
    · rintro ⟨s, hs⟩
      obtain ⟨u, hu⟩ := compose s r (act t x)
      exact ⟨u, hu.symm.trans (by rwa [hr])⟩
  have hdisjoint : (↑orbits : Set (Finset α)).PairwiseDisjoint id := by
    intro o₁ ho₁ o₂ ho₂ hne
    change Disjoint o₁ o₂
    obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp ho₁)
    obtain ⟨y, _, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp ho₂)
    exact Finset.disjoint_left.mpr fun _ hx hy => hne ((horbit hx).symm.trans (horbit hy))
  have hcover : orbits.biUnion id = placements := by
    ext x
    constructor
    · intro hx
      obtain ⟨o, ho, hx⟩ := Finset.mem_biUnion.mp hx
      obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp ho
      obtain ⟨t, rfl⟩ := (hmem y x).mp hx
      exact closed y hy t
    · intro hx
      obtain ⟨e, he⟩ := identity
      exact Finset.mem_biUnion.mpr ⟨orbit x, Finset.mem_image.mpr ⟨x, hx, rfl⟩,
        (hmem x x).mpr ⟨e, he x⟩⟩
  have hcard (o : Finset α) (ho : o ∈ orbits) : o.card = Fintype.card ι := by
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp ho
    change (Finset.univ.image (fun t => act t x)).card = Fintype.card ι
    rw [Finset.card_image_of_injective _ (free x hx), Finset.card_univ]
  change Fintype.card ι * orbits.card = placements.card
  calc
    _ = ∑ o ∈ orbits, Fintype.card ι := by simp [Nat.mul_comm]
    _ = ∑ o ∈ orbits, o.card := Finset.sum_congr rfl fun o ho => (hcard o ho).symm
    _ = (orbits.biUnion id).card := (Finset.card_biUnion hdisjoint).symm
    _ = _ := congrArg Finset.card hcover

/-- No placement fixed by transposition attains the maximum number of distances.
The other diagonal is handled by reversing columns before transposing. -/
def H1 : Prop :=
  ∀ n : ℕ, 3 < n → ∀ σ ∈ opt n, σ⁻¹ ≠ σ

/-- No placement fixed by a half-turn attains the maximum number of distances.
Any placement fixed by a quarter-turn is also fixed by a half-turn. -/
def H2 : Prop :=
  ∀ n : ℕ, 3 < n → ∀ σ ∈ opt n, Fin.revPerm * σ * Fin.revPerm ≠ σ

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a320574.main := by
  intro hdiagonal hhalfturn n hn
  have hclosed (σ : Equiv.Perm (Fin n)) (hσ : σ ∈ opt n) (t : Bool × Bool × Bool) :
      sym t σ ∈ opt n := by
    simp only [opt, Finset.mem_filter, Finset.mem_univ, true_and] at hσ ⊢
    rwa [numD_sym]
  have hfree (σ : Equiv.Perm (Fin n)) (hσ : σ ∈ opt n) :
      Function.Injective (fun t : Bool × Bool × Bool => sym t σ) := by
    have hrev : Fin.revPerm * σ ∈ opt n := hclosed σ hσ (false, true, false)
    exact rookOrbitInjective (by omega) (hdiagonal n hn σ hσ)
      (hdiagonal n hn _ hrev) (hhalfturn n hn σ hσ)
  have hcard := cardOfRegularOrbits sym (opt n) ⟨(false, false, false), fun _ => rfl⟩
    sym_comp sym_inverse hclosed hfree
  have h8 : Fintype.card (Bool × Bool × Bool) = 8 := by decide
  simpa only [orbitCount, h8] using hcard

end OMA.R_oeis_a320574_R1
