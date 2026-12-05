import OMAStatements.S_oeis_a003278

open OMA.S_oeis_a003278

namespace OMA.P_oeis_a003278

lemma dinf : (setOf Digits01).Infinite :=
  Set.infinite_of_injective_forall_mem (Nat.pow_right_injective (by norm_num : 2 <= 3)) fun k => by
    induction k with
    | zero => exact .append1 .zero
    | succ k ih => rw [pow_succ, mul_comm]; exact .append0 ih

lemma ni (g : ℕ → ℕ) (hg : StrictMono g) {Q : ℕ → Prop}
    (hQ : ∀ y, Q y ↔ ∃ x, Digits01 x ∧ y = g x) (i : ℕ) :
    Nat.nth Q i = g (Nat.nth Digits01 i) := by
  have h : ∀ x, Q (g x) ↔ Digits01 x := fun x =>
    ⟨fun k => by obtain ⟨y, hy, e⟩ := (hQ (g x)).1 k; exact hg.injective e ▸ hy,
     fun k => (hQ (g x)).2 ⟨x, k, rfl⟩⟩
  have hq : (setOf Q).Infinite :=
    Set.infinite_of_injective_forall_mem (hg.injective.comp (Nat.nth_injective dinf))
      fun x => (h (Nat.nth Digits01 x)).2 (Nat.nth_mem_of_infinite dinf x)
  rw [← Nat.nth_comp_of_strictMono (p := Q) hg
    (fun k hk => by obtain ⟨x, _, e⟩ := (hQ k).1 hk; exact ⟨x, e.symm⟩) fun hf => absurd hf hq]
  simp only [h]

lemma b1 {d : ℕ} (h : Digits01 d) : Generated (3 * d + 1) ∧ CantorParent (2 * d) := by
  induction h with
  | zero => exact ⟨.seed, .root⟩
  | @append0 x hx ih =>
    exact ⟨by convert ih.1.low using 1; omega, by convert ih.2.left using 1; omega⟩
  | @append1 x hx ih =>
    exact ⟨ih.1.high, by convert ih.2.right using 1; omega⟩

lemma b2 {y : ℕ} (h : Generated y) : ∃ d, Digits01 d ∧ y = 3 * d + 1 := by
  induction h with
  | seed => exact ⟨0, .zero, rfl⟩
  | @low x hx ih => obtain ⟨d, hd, rfl⟩ := ih; exact ⟨3 * d, hd.append0, by omega⟩
  | @high x hx ih => obtain ⟨d, hd, rfl⟩ := ih; exact ⟨3 * d + 1, hd.append1, by omega⟩

lemma b3 {p : ℕ} (h : CantorParent p) : ∃ d, Digits01 d ∧ p = 2 * d := by
  induction h with
  | root => exact ⟨0, .zero, rfl⟩
  | @left p hp ih => obtain ⟨d, hd, rfl⟩ := ih; exact ⟨3 * d, hd.append0, by omega⟩
  | @right p hp ih => obtain ⟨d, hd, rfl⟩ := ih; exact ⟨3 * d + 1, hd.append1, by omega⟩

lemma gi : ∀ y, Generated y ↔ ∃ x, Digits01 x ∧ y = 3 * x + 1 :=
  fun y => ⟨b2, fun ⟨d, hd, e⟩ => e ▸ (b1 hd).1⟩

lemma qi : ∀ y, gap y ↔ ∃ x, Digits01 x ∧ y = 6 * x + 1 := by
  intro y
  constructor
  · rintro ⟨p, hp, rfl⟩
    obtain ⟨d, hd, rfl⟩ := b3 hp
    exact ⟨d, hd, by omega⟩
  · rintro ⟨d, hd, rfl⟩
    exact ⟨2 * d, (b1 hd).2, by omega⟩

end OMA.P_oeis_a003278

open OMA.P_oeis_a003278 in
theorem OMA.solution : type_of% @OMA.S_oeis_a003278.main := by
  intro i
  have h1 : Nat.nth Generated i = 3 * Nat.nth Digits01 i + 1 :=
    ni (fun d => 3 * d + 1) (by intro a b h; show 3 * a + 1 < 3 * b + 1; omega) gi i
  have h2 : Nat.nth gap i = 6 * Nat.nth Digits01 i + 1 :=
    ni (fun d => 6 * d + 1) (by intro a b h; show 6 * a + 1 < 6 * b + 1; omega) qi i
  constructor <;> omega
