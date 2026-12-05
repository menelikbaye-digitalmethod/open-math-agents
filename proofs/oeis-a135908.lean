import OMAStatements.S_oeis_a135908
import Mathlib

namespace OMA.P_oeis_a135908

open OMA.S_oeis_a135908

private def f : ℕ → ℕ
  | 0 => 1
  | 1 => 1
  | 2 => 2
  | 3 => 3
  | 4 => 4
  | n + 5 => 3 * f (n + 2)

private lemma f_pos (n : ℕ) : 1 ≤ f n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    match n with
    | 0 | 1 | 2 | 3 | 4 => simp [f]
    | m + 5 =>
      have h1 := ih (m + 2) (by omega)
      simp only [f]
      omega

private lemma f_step {n : ℕ} (hn : 5 ≤ n) : f n = 3 * f (n - 3) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 5 := ⟨n - 5, by omega⟩
  simp [f]

private lemma f_mono_step (n : ℕ) : f n ≤ f (n + 1) := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    match n with
    | 0 | 1 | 2 | 3 | 4 => decide
    | m + 5 =>
      have h1 := ih (m + 2) (by omega)
      simpa only [f, show m + 5 + 1 = (m + 1) + 5 by omega] using Nat.mul_le_mul_left 3 h1

private lemma f_mono : Monotone f := monotone_nat_of_le_succ f_mono_step

private lemma mul_f_sub_le (k m : ℕ) (hk : 1 ≤ k) (hkm : k ≤ m) : k * f (m - k) ≤ f m := by
  induction m using Nat.strong_induction_on generalizing k with
  | h m ih =>
    by_cases hk1 : k = 1
    · subst hk1
      simpa using f_mono (Nat.sub_le m 1)
    · by_cases hk2 : k = 2
      · subst hk2
        by_cases hm : m < 7
        · interval_cases m <;> decide
        · have hm5 : 5 ≤ m := by omega
          have hm3 : 3 ≤ m - 3 := by omega
          have hstep1 := f_step hm5
          have hstep2 := f_step (by omega : 5 ≤ m - 2)
          have hih := ih (m - 3) (by omega) 2 (by omega) (by omega)
          have heq : m - 2 - 3 = m - 3 - 2 := by omega
          rw [hstep1, hstep2, heq]
          nlinarith
      · by_cases hk3 : k = 3
        · subst hk3
          by_cases hm : m < 5
          · interval_cases m <;> decide
          · exact (f_step (by omega : 5 ≤ m)).ge
        · by_cases hk4 : k = 4
          · subst hk4
            by_cases hm : m < 9
            · interval_cases m <;> decide
            · have hm5 : 5 ≤ m := by omega
              have hstep1 := f_step hm5
              have hstep2 := f_step (by omega : 5 ≤ m - 4)
              have hih := ih (m - 3) (by omega) 4 (by omega) (by omega)
              have heq : m - 4 - 3 = m - 3 - 4 := by omega
              rw [hstep1, hstep2, heq]
              nlinarith
          · have hk5 : 5 ≤ k := by omega
            have hm5 : 5 ≤ m := by omega
            have hstep1 := f_step hm5
            have hih := ih (m - 3) (by omega) (k - 3) (by omega) (by omega)
            have heq : m - k = m - 3 - (k - 3) := by omega
            have hk3le : k ≤ 3 * (k - 3) := by omega
            calc k * f (m - k) ≤ 3 * (k - 3) * f (m - k) := Nat.mul_le_mul_right _ hk3le
              _ = 3 * ((k - 3) * f (m - 3 - (k - 3))) := by rw [heq]; ring
              _ ≤ 3 * f (m - 3) := Nat.mul_le_mul_left 3 hih
              _ = f m := hstep1.symm

open Classical in
private lemma card_abelian_le_aux (m : ℕ) :
    ∀ (α : Type) [Fintype α] [DecidableEq α], Fintype.card α = m →
      ∀ (H : Subgroup (Equiv.Perm α)),
        (∀ x ∈ H, ∀ y ∈ H, x * y = y * x) →
        Fintype.card H ≤ f m := by
  induction m using Nat.strong_induction_on with
  | h m ih =>
    intro α _ _ hm H hcomm
    by_cases hm1 : m ≤ 1
    · have hle : Fintype.card H ≤ Fintype.card (Equiv.Perm α) :=
        Fintype.card_le_of_injective Subtype.val Subtype.val_injective
      have hp : Fintype.card (Equiv.Perm α) = 1 := by
        rw [Fintype.card_perm, hm]
        interval_cases m <;> simp
      have hf1 : f m = 1 := by interval_cases m <;> rfl
      omega
    · have hm2 : 2 ≤ m := by omega
      have hpos : 0 < Fintype.card α := by omega
      have hne : Nonempty α := Fintype.card_pos_iff.mp hpos
      let x0 : α := Classical.arbitrary α
      let O : Finset α := Finset.univ.image (fun g : H => g.1 x0)
      have hx0_mem : x0 ∈ O :=
        Finset.mem_image.mpr ⟨1, Finset.mem_univ _, by simp⟩
      have hO_pos : 1 ≤ O.card := Finset.card_pos.mpr ⟨x0, hx0_mem⟩
      have hO_le : O.card ≤ m := by
        rw [← hm]
        exact Finset.card_le_univ O
      have hfixO : ∀ g ∈ H, g x0 = x0 → ∀ y ∈ O, g y = y := by
        intro g hg hgx y hy
        rcases Finset.mem_image.mp hy with ⟨⟨h, hh⟩, _, rfl⟩
        calc g (h x0) = (g * h) x0 := rfl
          _ = (h * g) x0 := by rw [hcomm g hg h hh]
          _ = h (g x0) := rfl
          _ = h x0 := by rw [hgx]
      have hmemO : ∀ g ∈ H, g x0 = x0 → ∀ z : α, g z ∈ O ↔ z ∈ O := by
        intro g hg hgx z
        constructor
        · intro hgz
          have h1 := hfixO g⁻¹ (H.inv_mem hg) (by
            calc g⁻¹ x0 = g⁻¹ (g x0) := by rw [hgx]
              _ = x0 := by simp) (g z) hgz
          have hz_eq : z = g z := by
            calc z = g⁻¹ (g z) := by simp
              _ = g z := h1
          rwa [hz_eq]
        · intro hz
          rwa [hfixO g hg hgx z hz]
      let β := {z : α // z ∉ O}
      have hcard_beta : Fintype.card β = m - O.card := by
        rw [Fintype.card_subtype_compl (fun z : α => z ∈ O), Fintype.card_coe, hm]
      let K' : Subgroup (Equiv.Perm β) :=
        { carrier := {σ | ∃ g ∈ H, g x0 = x0 ∧ ∀ z : β, (σ z : α) = g z.1}
          mul_mem' := by
            rintro σ₁ σ₂ ⟨g₁, hg₁, hgx₁, h₁⟩ ⟨g₂, hg₂, hgx₂, h₂⟩
            refine ⟨g₁ * g₂, H.mul_mem hg₁ hg₂, by simp [hgx₁, hgx₂], fun z => ?_⟩
            calc ((σ₁ * σ₂) z : α) = (σ₁ (σ₂ z) : α) := rfl
              _ = g₁ (σ₂ z : α) := h₁ (σ₂ z)
              _ = g₁ (g₂ z.1) := by rw [h₂ z]
              _ = (g₁ * g₂) z.1 := rfl
          one_mem' := ⟨1, H.one_mem, rfl, fun z => rfl⟩
          inv_mem' := by
            rintro σ ⟨g, hg, hgx, hσ⟩
            refine ⟨g⁻¹, H.inv_mem hg, by
              calc g⁻¹ x0 = g⁻¹ (g x0) := by rw [hgx]
                _ = x0 := by simp, fun z => ?_⟩
            have hz : g (σ⁻¹ z : α) = z.1 := by
              rw [← hσ (σ⁻¹ z)]
              simp
            calc (σ⁻¹ z : α) = g⁻¹ (g (σ⁻¹ z : α)) := by simp
              _ = g⁻¹ z.1 := by rw [hz] }
      have hK'comm : ∀ σ₁ ∈ K', ∀ σ₂ ∈ K', σ₁ * σ₂ = σ₂ * σ₁ := by
        rintro σ₁ ⟨g₁, hg₁, _, h₁⟩ σ₂ ⟨g₂, hg₂, _, h₂⟩
        ext z
        calc ((σ₁ * σ₂) z : α) = g₁ (σ₂ z : α) := h₁ (σ₂ z)
          _ = g₁ (g₂ z.1) := by rw [h₂ z]
          _ = (g₁ * g₂) z.1 := rfl
          _ = (g₂ * g₁) z.1 := by rw [hcomm g₁ hg₁ g₂ hg₂]
          _ = g₂ (g₁ z.1) := rfl
          _ = g₂ (σ₁ z : α) := by rw [← h₁ z]
          _ = ((σ₂ * σ₁) z : α) := (h₂ (σ₁ z)).symm
      have hK'card : Fintype.card K' ≤ f (m - O.card) :=
        ih (m - O.card) (by omega) β hcard_beta K' hK'comm
      let rep : O → H := fun y => Classical.choose (Finset.mem_image.mp y.2)
      have hrep : ∀ y : O, (rep y).1 x0 = y.1 := fun y =>
        (Classical.choose_spec (Finset.mem_image.mp y.2)).2
      let rest : ∀ (k : Equiv.Perm α), k ∈ H → k x0 = x0 → K' := fun k hk hkx =>
        ⟨Equiv.subtypeEquiv k (fun z => not_congr (hmemO k hk hkx z).symm),
          ⟨k, hk, hkx, fun _ => rfl⟩⟩
      let phi : H → O × K' := fun g =>
        let y : O := ⟨g.1 x0, Finset.mem_image.mpr ⟨g, Finset.mem_univ _, rfl⟩⟩
        let k : Equiv.Perm α := (rep y).1⁻¹ * g.1
        have hkH : k ∈ H := H.mul_mem (H.inv_mem (rep y).2) g.2
        have hkx : k x0 = x0 := by
          calc k x0 = (rep y).1⁻¹ (g.1 x0) := rfl
            _ = (rep y).1⁻¹ ((rep y).1 x0) := by rw [hrep y]
            _ = x0 := by simp
        (y, rest k hkH hkx)
      have hphi_inj : Function.Injective phi := by
        intro g₁ g₂ heq
        have hy : g₁.1 x0 = g₂.1 x0 := congrArg (fun p => p.1.1) heq
        have hrep_eq : rep ⟨g₁.1 x0, Finset.mem_image.mpr ⟨g₁, Finset.mem_univ _, rfl⟩⟩ =
            rep ⟨g₂.1 x0, Finset.mem_image.mpr ⟨g₂, Finset.mem_univ _, rfl⟩⟩ := by
          congr 1; exact Subtype.ext hy
        have hrest_eq : (phi g₁).2.1 = (phi g₂).2.1 := congrArg (fun p => p.2.1) heq
        let y₁ : O := ⟨g₁.1 x0, Finset.mem_image.mpr ⟨g₁, Finset.mem_univ _, rfl⟩⟩
        let k₁ : Equiv.Perm α := (rep y₁).1⁻¹ * g₁.1
        let k₂ : Equiv.Perm α := (rep y₁).1⁻¹ * g₂.1
        have hk₁H : k₁ ∈ H := H.mul_mem (H.inv_mem (rep y₁).2) g₁.2
        have hk₁x : k₁ x0 = x0 := by
          calc k₁ x0 = (rep y₁).1⁻¹ (g₁.1 x0) := rfl
            _ = (rep y₁).1⁻¹ ((rep y₁).1 x0) := by rw [hrep y₁]
            _ = x0 := by simp
        have hk₂H : k₂ ∈ H := H.mul_mem (H.inv_mem (rep y₁).2) g₂.2
        have hk₂x : k₂ x0 = x0 := by
          calc k₂ x0 = (rep y₁).1⁻¹ (g₂.1 x0) := rfl
            _ = (rep y₁).1⁻¹ (g₁.1 x0) := by rw [hy]
            _ = (rep y₁).1⁻¹ ((rep y₁).1 x0) := by rw [hrep y₁]
            _ = x0 := by simp
        have hk_eq : k₁ = k₂ := by
          ext z
          by_cases hz : z ∈ O
          · rw [hfixO k₁ hk₁H hk₁x z hz, hfixO k₂ hk₂H hk₂x z hz]
          · have h1 := congrArg (fun σ : Equiv.Perm β => (σ ⟨z, hz⟩ : α)) hrest_eq
            dsimp only [phi, rest] at h1
            have hrep2 : (rep ⟨g₂.1 x0, Finset.mem_image.mpr ⟨g₂, Finset.mem_univ _, rfl⟩⟩).1 =
                (rep y₁).1 := congrArg Subtype.val hrep_eq.symm
            change ((rep y₁).1⁻¹ * g₁.1) z =
                ((rep ⟨g₂.1 x0, Finset.mem_image.mpr ⟨g₂, Finset.mem_univ _, rfl⟩⟩).1⁻¹ * g₂.1) z at h1
            rw [hrep2] at h1
            exact h1
        apply Subtype.ext
        calc g₁.1 = (rep y₁).1 * k₁ := by simp [k₁]
          _ = (rep y₁).1 * k₂ := by rw [hk_eq]
          _ = g₂.1 := by simp [k₂]
      calc Fintype.card H ≤ Fintype.card (O × K') := Fintype.card_le_of_injective phi hphi_inj
        _ = O.card * Fintype.card K' := by rw [Fintype.card_prod, Fintype.card_coe]
        _ ≤ O.card * f (m - O.card) := Nat.mul_le_mul_left O.card hK'card
        _ ≤ f m := mul_f_sub_le O.card m hO_pos hO_le

private lemma commute_closure {G : Type*} [Group G] {S : Set G} {y : G}
    (h : ∀ s ∈ S, s * y = y * s) : ∀ x ∈ Subgroup.closure S, x * y = y * x := by
  intro x hx
  induction hx using Subgroup.closure_induction with
  | mem s hs => exact h s hs
  | one => simp
  | mul a b _ _ ha hb =>
    calc (a * b) * y = a * (b * y) := mul_assoc a b y
      _ = a * (y * b) := by rw [hb]
      _ = (a * y) * b := (mul_assoc a y b).symm
      _ = (y * a) * b := by rw [ha]
      _ = y * (a * b) := mul_assoc y a b
  | inv a _ ha =>
    calc a⁻¹ * y = a⁻¹ * (y * (a * a⁻¹)) := by simp
      _ = a⁻¹ * ((y * a) * a⁻¹) := by simp [mul_assoc]
      _ = a⁻¹ * ((a * y) * a⁻¹) := by rw [ha]
      _ = (a⁻¹ * a) * (y * a⁻¹) := by simp [mul_assoc]
      _ = y * a⁻¹ := by simp

private lemma a_le_f_sub_one (_hn : 3 ≤ n) : a n ≤ f n - 1 := by
  classical
  dsimp only [a]
  refine Finset.sup_le fun s hs => ?_
  rcases Finset.mem_filter.mp hs with ⟨_, hnc, hcomm⟩
  let H := Subgroup.closure (s : Set (Equiv.Perm (Fin n)))
  have hHcomm : ∀ x ∈ H, ∀ y ∈ H, x * y = y * x := fun x hx y hy => by
    refine commute_closure (fun b hb => ?_) x hx
    exact (commute_closure (fun c hc => (hcomm b hb c hc).symm) y hy).symm
  have h1not : (1 : Equiv.Perm (Fin n)) ∉ s := fun h1 => by
    obtain ⟨h, hne⟩ := hnc 1 h1
    exact hne (by simp)
  let T : Finset (Equiv.Perm (Fin n)) := Finset.univ.filter (· ∈ H)
  have hs_sub : s ⊆ T.erase 1 := fun g hg =>
    Finset.mem_erase.mpr ⟨fun h => h1not (h ▸ hg),
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, Subgroup.subset_closure hg⟩⟩
  have h1T : (1 : Equiv.Perm (Fin n)) ∈ T := Finset.mem_filter.mpr ⟨Finset.mem_univ _, H.one_mem⟩
  have hTcard : T.card = Fintype.card H := by
    rw [← Fintype.card_subtype]
  have hHle : Fintype.card H ≤ f n :=
    card_abelian_le_aux n (Fin n) (Fintype.card_fin n) H hHcomm
  calc s.card ≤ (T.erase 1).card := Finset.card_le_card hs_sub
    _ = T.card - 1 := Finset.card_erase_of_mem h1T
    _ ≤ f n - 1 := Nat.sub_le_sub_right (hTcard ▸ hHle) 1

private lemma noncentral_of_ne_one {n : ℕ} (hn : 3 ≤ n) {g : Equiv.Perm (Fin n)} (hg : g ≠ 1) :
    ∃ h : Equiv.Perm (Fin n), g * h ≠ h * g := by
  have hex : ∃ i : Fin n, g i ≠ i := by
    by_contra hall
    push Not at hall
    exact hg (Equiv.ext hall)
  obtain ⟨i, hi⟩ := hex
  have hcard : 1 ≤ ((Finset.univ : Finset (Fin n)).erase i |>.erase (g i)).card := by
    have h1 : (Finset.univ : Finset (Fin n)).card = n := Finset.card_fin n
    have h2 : ((Finset.univ : Finset (Fin n)).erase i).card = n - 1 := by
      rw [Finset.card_erase_of_mem (Finset.mem_univ _), h1]
    have hgi_mem : g i ∈ (Finset.univ : Finset (Fin n)).erase i :=
      Finset.mem_erase.mpr ⟨hi, Finset.mem_univ _⟩
    have h3 := Finset.card_erase_of_mem hgi_mem
    omega
  obtain ⟨k, hk⟩ := Finset.card_pos.mp hcard
  have hki : k ≠ i := (Finset.mem_erase.mp (Finset.mem_erase.mp hk).2).1
  have hkg : k ≠ g i := (Finset.mem_erase.mp hk).1
  refine ⟨Equiv.swap (g i) k, fun heq => ?_⟩
  have hval := congrArg (fun p : Equiv.Perm (Fin n) => p i) heq
  change g (Equiv.swap (g i) k i) = Equiv.swap (g i) k (g i) at hval
  rw [Equiv.swap_apply_of_ne_of_ne hi.symm hki.symm, Equiv.swap_apply_left] at hval
  exact hkg hval.symm

private def c3 : Equiv.Perm (Fin 3) := Equiv.swap 0 1 * Equiv.swap 1 2

private def blockPerm {a b c : ℕ} (h : a + b = c)
    (σ : Equiv.Perm (Fin a)) (τ : Equiv.Perm (Fin b)) : Equiv.Perm (Fin c) :=
  let e : Fin a ⊕ Fin b ≃ Fin c := finSumFinEquiv.trans (finCongr h)
  e.symm.trans ((Equiv.sumCongr σ τ).trans e)

private lemma blockPerm_mul {a b c : ℕ} (h : a + b = c)
    (σ₁ σ₂ : Equiv.Perm (Fin a)) (τ₁ τ₂ : Equiv.Perm (Fin b)) :
    blockPerm h σ₁ τ₁ * blockPerm h σ₂ τ₂ = blockPerm h (σ₁ * σ₂) (τ₁ * τ₂) := by
  ext i
  simp [blockPerm, Equiv.Perm.mul_def]

private lemma blockPerm_one {a b c : ℕ} (h : a + b = c) :
    blockPerm h (1 : Equiv.Perm (Fin a)) (1 : Equiv.Perm (Fin b)) = 1 := by
  ext i
  simp [blockPerm]

private lemma blockPerm_inj {a b c : ℕ} (h : a + b = c) :
    Function.Injective (fun p : Equiv.Perm (Fin a) × Equiv.Perm (Fin b) => blockPerm h p.1 p.2) := by
  rintro ⟨σ₁, τ₁⟩ ⟨σ₂, τ₂⟩ heq
  let e : Fin a ⊕ Fin b ≃ Fin c := finSumFinEquiv.trans (finCongr h)
  have hL : σ₁ = σ₂ := by
    apply Equiv.ext; intro x
    have hv := congrArg (fun p : Equiv.Perm (Fin c) => e.symm (p (e (Sum.inl x)))) heq
    simpa [blockPerm, e] using hv
  have hR : τ₁ = τ₂ := by
    apply Equiv.ext; intro y
    have hv := congrArg (fun p : Equiv.Perm (Fin c) => e.symm (p (e (Sum.inr y)))) heq
    simpa [blockPerm, e] using hv
  exact Prod.ext hL hR

private lemma perm_fin2_eq (g : Equiv.Perm (Fin 2)) : g = 1 ∨ g = Equiv.swap 0 1 := by
  by_cases h0 : g 0 = 0
  · left
    apply Equiv.ext; intro i
    fin_cases i
    · exact h0
    · have hne : g 1 ≠ g 0 := g.injective.ne (by decide)
      rcases Fin.exists_fin_two.mp ⟨g 1, rfl⟩ with h10 | h11
      · exfalso; exact hne (h10.trans h0.symm)
      · exact h11
  · right
    apply Equiv.ext; intro i
    fin_cases i
    · rcases Fin.exists_fin_two.mp ⟨g 0, rfl⟩ with h00 | h01
      · exact absurd h00 h0
      · exact h01
    · have hne : g 1 ≠ g 0 := g.injective.ne (by decide)
      rcases Fin.exists_fin_two.mp ⟨g 0, rfl⟩ with h00 | h01
      · exact absurd h00 h0
      · rcases Fin.exists_fin_two.mp ⟨g 1, rfl⟩ with h10 | h11
        · exact h10
        · exfalso; exact hne (h11.trans h01.symm)

private lemma perm_fin2_comm (g h : Equiv.Perm (Fin 2)) : g * h = h * g := by
  rcases perm_fin2_eq g with rfl | rfl <;> rcases perm_fin2_eq h with rfl | rfl <;>
    · apply Equiv.ext; intro i; fin_cases i <;> rfl

private lemma commPerm2_spec :
    let S : Finset (Equiv.Perm (Fin 2)) := {1, Equiv.swap 0 1}
    S.card = f 2 ∧ (1 : Equiv.Perm (Fin 2)) ∈ S ∧ ∀ g ∈ S, ∀ h ∈ S, g * h = h * g := by
  intro S
  have hne : (1 : Equiv.Perm (Fin 2)) ≠ Equiv.swap 0 1 := fun h => by
    have := Equiv.congr_fun h 0; revert this; decide
  refine ⟨?_, Finset.mem_insert_self _ _, fun g _ h _ => perm_fin2_comm g h⟩
  rw [Finset.card_insert_of_notMem (by simp [hne]), Finset.card_singleton]; rfl

private lemma commPerm3_spec :
    let S : Finset (Equiv.Perm (Fin 3)) := {1, c3, c3 * c3}
    S.card = f 3 ∧ (1 : Equiv.Perm (Fin 3)) ∈ S ∧ ∀ g ∈ S, ∀ h ∈ S, g * h = h * g := by
  intro S
  have h12 : (1 : Equiv.Perm (Fin 3)) ≠ c3 := fun h => by
    have := Equiv.congr_fun h 0; revert this; decide
  have h13 : (1 : Equiv.Perm (Fin 3)) ≠ c3 * c3 := fun h => by
    have := Equiv.congr_fun h 0; revert this; decide
  have h23 : c3 ≠ c3 * c3 := fun h => by
    have := Equiv.congr_fun h 0; revert this; decide
  have hpow : ∀ g ∈ S, ∃ k : ℕ, g = c3 ^ k := fun g hg => by
    rcases Finset.mem_insert.mp hg with rfl | hg
    · exact ⟨0, rfl⟩
    · rcases Finset.mem_insert.mp hg with rfl | hg
      · exact ⟨1, (pow_one c3).symm⟩
      · rw [Finset.mem_singleton.mp hg]; exact ⟨2, (sq c3).symm⟩
  refine ⟨?_, Finset.mem_insert_self _ _, fun g hg h hh => ?_⟩
  · rw [Finset.card_insert_of_notMem (by simp [h12, h13]),
      Finset.card_insert_of_notMem (by simp [h23]), Finset.card_singleton]; rfl
  · obtain ⟨i, rfl⟩ := hpow g hg
    obtain ⟨j, rfl⟩ := hpow h hh
    rw [← pow_add, add_comm, pow_add]

private lemma commPerm4_spec :
    let s0 := Equiv.swap (0 : Fin 4) 1
    let s1 := Equiv.swap (2 : Fin 4) 3
    let S : Finset (Equiv.Perm (Fin 4)) := {1, s0, s1, s0 * s1}
    S.card = f 4 ∧ (1 : Equiv.Perm (Fin 4)) ∈ S ∧ ∀ g ∈ S, ∀ h ∈ S, g * h = h * g := by
  intro s0 s1 S
  have h1_s0 : (1 : Equiv.Perm (Fin 4)) ≠ s0 := fun h => by
    have := Equiv.congr_fun h 0; revert this; decide
  have h1_s1 : (1 : Equiv.Perm (Fin 4)) ≠ s1 := fun h => by
    have := Equiv.congr_fun h 2; revert this; decide
  have h1_s01 : (1 : Equiv.Perm (Fin 4)) ≠ s0 * s1 := fun h => by
    have := Equiv.congr_fun h 0; revert this; decide
  have hs0_s1 : s0 ≠ s1 := fun h => by
    have := Equiv.congr_fun h 0; revert this; decide
  have hs0_s01 : s0 ≠ s0 * s1 := fun h => by
    have := Equiv.congr_fun h 2; revert this; decide
  have hs1_s01 : s1 ≠ s0 * s1 := fun h => by
    have := Equiv.congr_fun h 0; revert this; decide
  have hs01 : Commute s0 s1 := by
    apply Equiv.ext; intro i; fin_cases i <;> rfl
  have hpow : ∀ g ∈ S, ∃ a b : ℕ, g = s0 ^ a * s1 ^ b := fun g hg => by
    rcases Finset.mem_insert.mp hg with rfl | hg
    · exact ⟨0, 0, by simp⟩
    · rcases Finset.mem_insert.mp hg with rfl | hg
      · exact ⟨1, 0, by simp⟩
      · rcases Finset.mem_insert.mp hg with rfl | hg
        · exact ⟨0, 1, by simp⟩
        · rw [Finset.mem_singleton.mp hg]; exact ⟨1, 1, by simp⟩
  refine ⟨?_, Finset.mem_insert_self _ _, fun g hg h hh => ?_⟩
  · rw [Finset.card_insert_of_notMem (by simp [h1_s0, h1_s1, h1_s01]),
      Finset.card_insert_of_notMem (by simp [hs0_s1, hs0_s01]),
      Finset.card_insert_of_notMem (by simp [hs1_s01]), Finset.card_singleton]; rfl
  · obtain ⟨a₁, b₁, rfl⟩ := hpow g hg
    obtain ⟨a₂, b₂, rfl⟩ := hpow h hh
    have hcm1 : Commute (s1 ^ b₁) (s0 ^ a₂) := (Commute.symm hs01).pow_pow b₁ a₂
    have hcm2 : Commute (s0 ^ a₁) (s1 ^ b₂) := hs01.pow_pow a₁ b₂
    have ha : s0 ^ a₁ * s0 ^ a₂ = s0 ^ a₂ * s0 ^ a₁ := by rw [← pow_add, add_comm a₁ a₂, pow_add]
    have hb : s1 ^ b₁ * s1 ^ b₂ = s1 ^ b₂ * s1 ^ b₁ := by rw [← pow_add, add_comm b₁ b₂, pow_add]
    calc (s0 ^ a₁ * s1 ^ b₁) * (s0 ^ a₂ * s1 ^ b₂)
        = s0 ^ a₁ * (s1 ^ b₁ * s0 ^ a₂) * s1 ^ b₂ := by simp only [mul_assoc]
      _ = s0 ^ a₁ * (s0 ^ a₂ * s1 ^ b₁) * s1 ^ b₂ := by rw [hcm1.eq]
      _ = (s0 ^ a₁ * s0 ^ a₂) * (s1 ^ b₁ * s1 ^ b₂) := by simp only [mul_assoc]
      _ = (s0 ^ a₂ * s0 ^ a₁) * (s1 ^ b₂ * s1 ^ b₁) := by rw [ha, hb]
      _ = s0 ^ a₂ * (s0 ^ a₁ * s1 ^ b₂) * s1 ^ b₁ := by simp only [mul_assoc]
      _ = s0 ^ a₂ * (s1 ^ b₂ * s0 ^ a₁) * s1 ^ b₁ := by rw [hcm2.eq]
      _ = (s0 ^ a₂ * s1 ^ b₂) * (s0 ^ a₁ * s1 ^ b₁) := by simp only [mul_assoc]

private def commPermSet : (n : ℕ) → Finset (Equiv.Perm (Fin n))
  | 0 => {1}
  | 1 => {1}
  | 2 => {1, Equiv.swap 0 1}
  | 3 => {1, c3, c3 * c3}
  | 4 => {1, Equiv.swap 0 1, Equiv.swap 2 3, Equiv.swap 0 1 * Equiv.swap 2 3}
  | n + 5 =>
      ((commPermSet 3) ×ˢ (commPermSet (n + 2))).image
        (fun p => blockPerm (by omega : 3 + (n + 2) = n + 5) p.1 p.2)

private lemma commPermSet_spec (n : ℕ) :
    (commPermSet n).card = f n ∧
    (1 : Equiv.Perm (Fin n)) ∈ commPermSet n ∧
    ∀ g ∈ commPermSet n, ∀ h ∈ commPermSet n, g * h = h * g := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    match n with
    | 0 =>
      rw [commPermSet]
      exact ⟨rfl, Finset.mem_singleton_self _, fun g hg h hh => by
        rw [Finset.mem_singleton.mp hg, Finset.mem_singleton.mp hh]⟩
    | 1 =>
      rw [commPermSet]
      exact ⟨rfl, Finset.mem_singleton_self _, fun g hg h hh => by
        rw [Finset.mem_singleton.mp hg, Finset.mem_singleton.mp hh]⟩
    | 2 =>
      rw [commPermSet]
      exact commPerm2_spec
    | 3 =>
      rw [commPermSet]
      exact commPerm3_spec
    | 4 =>
      rw [commPermSet]
      exact commPerm4_spec
    | m + 5 =>
      obtain ⟨h3card, h3one, h3comm⟩ := ih 3 (by omega)
      obtain ⟨hmcard, hmone, hmcomm⟩ := ih (m + 2) (by omega)
      rw [commPermSet]
      refine ⟨?_, ?_, ?_⟩
      · rw [Finset.card_image_of_injective _ (blockPerm_inj _), Finset.card_product,
          h3card, hmcard, show f 3 = 3 by rfl, f]
      · refine Finset.mem_image.mpr ⟨(1, 1), Finset.mem_product.mpr ⟨h3one, hmone⟩, ?_⟩
        exact blockPerm_one _
      · intro g hg h hh
        rcases Finset.mem_image.mp hg with ⟨⟨σ₁, τ₁⟩, hp₁, rfl⟩
        rcases Finset.mem_image.mp hh with ⟨⟨σ₂, τ₂⟩, hp₂, rfl⟩
        rcases Finset.mem_product.mp hp₁ with ⟨hσ₁, hτ₁⟩
        rcases Finset.mem_product.mp hp₂ with ⟨hσ₂, hτ₂⟩
        rw [blockPerm_mul, blockPerm_mul, h3comm σ₁ hσ₁ σ₂ hσ₂, hmcomm τ₁ hτ₁ τ₂ hτ₂]

private lemma f_sub_one_le_a {n : ℕ} (hn : 3 ≤ n) : f n - 1 ≤ a n := by
  classical
  obtain ⟨hcard, hone, hcomm⟩ := commPermSet_spec n
  let s := (commPermSet n).erase 1
  have hmem : s ∈ (Finset.univ : Finset (Finset (Equiv.Perm (Fin n)))).filter (fun s =>
      (∀ g ∈ s, ∃ h : Equiv.Perm (Fin n), g * h ≠ h * g) ∧
        ∀ g ∈ s, ∀ h ∈ s, g * h = h * g) := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_⟩
    · intro g hg
      exact noncentral_of_ne_one hn (Finset.mem_erase.mp hg).1
    · intro g hg h hh
      exact hcomm g (Finset.mem_erase.mp hg).2 h (Finset.mem_erase.mp hh).2
  calc f n - 1 = s.card := by rw [Finset.card_erase_of_mem hone, hcard]
    _ ≤ a n := Finset.le_sup hmem

private lemma a_eq (n : ℕ) : a n = if n ≤ 2 then 0 else f n - 1 := by
  split_ifs with hn
  · interval_cases n
    · dsimp only [a]
      rw [Finset.sup_eq_zero]
      intro s hs
      have hnc := (Finset.mem_filter.mp hs).2.1
      have hem : s = ∅ := Finset.eq_empty_iff_forall_notMem.mpr fun g hg => by
        obtain ⟨h, hne⟩ := hnc g hg
        exact hne (Subsingleton.elim (g * h) (h * g))
      simp [hem]
    · dsimp only [a]
      rw [Finset.sup_eq_zero]
      intro s hs
      have hnc := (Finset.mem_filter.mp hs).2.1
      have hem : s = ∅ := Finset.eq_empty_iff_forall_notMem.mpr fun g hg => by
        obtain ⟨h, hne⟩ := hnc g hg
        exact hne (Subsingleton.elim (g * h) (h * g))
      simp [hem]
    · dsimp only [a]
      rw [Finset.sup_eq_zero]
      intro s hs
      have hnc := (Finset.mem_filter.mp hs).2.1
      have hem : s = ∅ := Finset.eq_empty_iff_forall_notMem.mpr fun g hg => by
        obtain ⟨h, hne⟩ := hnc g hg
        exact hne (perm_fin2_comm g h)
      simp [hem]
  · exact le_antisymm (a_le_f_sub_one (by omega)) (f_sub_one_le_a (by omega))

end OMA.P_oeis_a135908

open OMA.S_oeis_a135908 OMA.P_oeis_a135908 PowerSeries in
theorem OMA.solution : type_of% @OMA.S_oeis_a135908.main := by
  have hrec : ∀ n : ℕ, 7 < n → (a n : ℤ) = a (n - 1) + 3 * a (n - 3) - 3 * a (n - 4) := by
    intro n hn
    have h0 : ¬ n ≤ 2 := by omega
    have h1 : ¬ n - 1 ≤ 2 := by omega
    have h3 : ¬ n - 3 ≤ 2 := by omega
    have h4 : ¬ n - 4 ≤ 2 := by omega
    rw [a_eq n, if_neg h0, a_eq (n - 1), if_neg h1, a_eq (n - 3), if_neg h3, a_eq (n - 4), if_neg h4]
    have hfn := f_step (by omega : 5 ≤ n)
    have hf1 := f_step (by omega : 5 ≤ n - 1)
    have hf_pos0 := f_pos n
    have hf_pos1 := f_pos (n - 1)
    have hf_pos3 := f_pos (n - 3)
    have hf_pos4 := f_pos (n - 4)
    have heq : n - 1 - 3 = n - 4 := by omega
    rw [heq] at hf1
    omega
  refine ⟨hrec, ?_⟩
  ext n
  rw [show ((X - 1) * (3 * X ^ 3 - 1) : PowerSeries ℤ) =
      X ^ 4 + X ^ 4 + X ^ 4 - X ^ 3 - X ^ 3 - X ^ 3 - X + 1 by ring,
    show (-X ^ 3 * (3 * X ^ 3 - 2 * X ^ 2 - X - 2) : PowerSeries ℤ) =
      X ^ 3 + X ^ 3 + X ^ 4 + X ^ 5 + X ^ 5 - X ^ 6 - X ^ 6 - X ^ 6 by ring]
  by_cases hn : n < 8
  · interval_cases n <;>
      simp [mul_add, mul_sub, coeff_mul_X_pow', coeff_X_pow, coeff_succ_mul_X, a_eq, f]
  · obtain ⟨m, rfl⟩ : ∃ m, n = m + 8 := ⟨n - 8, by omega⟩
    have hr := hrec (m + 8) (by omega)
    simp only [mul_add, mul_sub, mul_one, map_add, map_sub,
      coeff_mul_X_pow', coeff_X_pow, coeff_succ_mul_X, coeff_mk]
    simp only [show 4 ≤ m + 8 by omega, show 3 ≤ m + 8 by omega,
      show m + 8 ≠ 6 by omega, show m + 8 ≠ 5 by omega,
      show m + 8 ≠ 4 by omega, show m + 8 ≠ 3 by omega, ↓reduceIte]
    have hm1 : m + 8 - 4 = m + 4 := by omega
    have hm2 : m + 8 - 3 = m + 5 := by omega
    have hm3 : m + 8 - 1 = m + 7 := by omega
    simp only [hm1, hm2, hm3] at hr ⊢
    omega
