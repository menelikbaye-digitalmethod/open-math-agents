import OMAReductions.R_Erdos142_erdos_142_variants_lower_R2_H1_R1_H2_R2_H1_R3_H1_R1_H2_R1

/-!
# Arbitrary-depth cyclic base-(4, 12, 37) palettes for the Erdős 142 augmentation target

We lift three verified cyclic 3-AP-free residue colorings:
- a 2-coloring modulo 4,
- a 3-coloring modulo 12, and
- the 4-coloring modulo 37 from parent reduction #46151
  (`OMA.R_Erdos142_erdos_142_variants_lower_R2_H1_R1_H2_R2_H1_R3_H1_R1_H2_R1`),

via mixed-radix product composition to obtain explicit `(2 ^ a * 3 ^ b * 4 ^ c)`-colorings
of `[1, 2 * (4 ^ a * 12 ^ b * 37 ^ c)]` with no monochromatic nontrivial 3-term arithmetic
progression. Combining this with `augment_of_palette` from parent reduction #46151 discharges
every parameter instance `(n, q)` of the target `H2` covered by some `(a, b, c)` with
`2 ^ a * 3 ^ b * 4 ^ c ≤ q * Nat.nthRoot 3 (q ^ 2)` and `n ≤ 2 * (4 ^ a * 12 ^ b * 37 ^ c)`.
-/

namespace OMA.R_Erdos142_erdos_142_variants_lower_R2_H1_R1_H2_R2_H1_R3_H1_R1_H2_R1_H2_R1
open Finset

/-- Arbitrary-depth cyclic base-(4, 12, 37) palettes avoid monochromatic nontrivial 3-APs
    on `[1, 2 * (4 ^ a * 12 ^ b * 37 ^ c)]`. -/
def H1 : Prop :=
  ∀ a b c : ℕ, ∃ p : ℕ → Fin (2 ^ a * 3 ^ b * 4 ^ c),
    ∀ x d : ℕ, 1 ≤ x → 0 < d → x + 2 * d ≤ 2 * (4 ^ a * 12 ^ b * 37 ^ c) →
      ¬ (p x = p (x + d) ∧ p (x + d) = p (x + 2 * d))

/-- Residual palette-augmentation hypothesis outside the explicit cyclic base-(4, 12, 37) range. -/
def H2 : Prop :=
  let triple (a d : ℕ) : Finset ℕ := {a,a+d,a+2*d}
  let four (a d : ℕ) : Finset ℕ := {a,a+d,a+2*d,a+3*d}
  let Proper {C : Type} (edge : ℕ → ℕ → Finset ℕ) (S : Finset ℕ) (f : ℕ → C) : Prop :=
    ∀ a d : ℕ, 0 < d → edge a d ⊆ S → ¬ ∃ i, ∀ v ∈ edge a d, f v = i
  let Block {C : Type} (edge : ℕ → ℕ → Finset ℕ) (S : Finset ℕ) (f : ℕ → C)
      (x : ℕ) (i : C) : Prop :=
    ∃ a d : ℕ, 0 < d ∧ x ∈ edge a d ∧ (edge a d).erase x ⊆ S ∧
      ∀ v ∈ (edge a d).erase x, f v = i
  let ExchangeStable {q k : ℕ} (N T : Finset ℕ) (f : ℕ → Fin q)
      (g : ℕ → Fin q × Fin k) : Prop :=
    ∀ (j : Fin q) (i : Fin k) (A B : Finset ℕ), A ⊆ N \ T → B ⊆ T →
      (∀ v ∈ A, f v = j) →
      (¬ ∃ a d : ℕ, 0 < d ∧ triple a d ⊆ A ∪ (T \ B).filter (fun x => g x = (j,i))) →
      A.card ≤ B.card
  ∀ n q : ℕ, 292 < n → 0 < q →
    let N := Icc 1 n
    let k := Nat.nthRoot 3 (q^2)
    (∀ a b c : ℕ, 2 ^ a * 3 ^ b * 4 ^ c ≤ q * k → 2 * (4 ^ a * 12 ^ b * 37 ^ c) < n) →
    ∀ initial : ℕ → Fin q, Proper four N initial →
    ∀ M ⊆ N, (∃ h : ℕ → Fin q × Fin k, Proper triple M h) →
    ∀ T ⊆ N \ M, ∀ (f : ℕ → Fin q) (g : ℕ → Fin q × Fin k),
      Proper four (N \ M) f → Proper triple T g →
      (∀ v ∈ T, (g v).1 = f v) → ExchangeStable (N \ M) T f g →
      ∀ j : Fin q, ∀ S ⊆ ((N \ M) \ T).filter (fun v => f v=j),
      S.Nonempty → (¬ ∃ c : ℕ → Fin k, Proper triple S c) →
      (∀ x ∈ S, ∃ c : ℕ → Fin k, Proper triple (S.erase x) c) →
      (∀ x ∈ S, (∀ i : Fin k, Block triple T g x (j,i)) ∧
        ∀ l : Fin q, Block four (N \ M) f x l ∨ ∀ i : Fin k, Block triple T g x (l,i)) →
      ∃ U ⊆ M ∪ S, M.card < U.card ∧ ∃ p : ℕ → Fin q × Fin k, Proper triple U p

/-- Any verified period-`M` residue word avoiding cyclic nontrivial 3-APs forces step divisibility by `M`. -/
theorem forcesDiv_of_period_cert {M C : ℕ} (hM : 0 < M) (hC : 0 < C)
    (w : ℕ → ℕ)
    (hcert : (List.range M).all (fun r => (List.range (M - 1)).all (fun i =>
      !(w r % C == w ((r + (i + 1)) % M) % C &&
        w ((r + (i + 1)) % M) % C == w ((r + 2 * (i + 1)) % M) % C))) = true) :
    ∃ f : ℕ → Fin C, ∀ a d : ℕ, f a = f (a + d) → f (a + d) = f (a + 2 * d) → M ∣ d := by
  refine ⟨fun x => ⟨w (x % M) % C, Nat.mod_lt _ hC⟩, ?_⟩
  intro a d h1 h2
  rw [Nat.dvd_iff_mod_eq_zero]
  by_contra hs
  have hrm : a % M < M := Nat.mod_lt a hM
  have hsm : d % M < M := Nat.mod_lt d hM
  have row := List.all_eq_true.mp hcert (a % M) (List.mem_range.mpr hrm)
  have entry := List.all_eq_true.mp row (d % M - 1) (List.mem_range.mpr (by omega))
  simp only [show d % M - 1 + 1 = d % M by omega] at entry
  have hm1 : (a % M + d % M) % M = (a + d) % M := (Nat.add_mod a d M).symm
  have hm2 : (a % M + 2 * (d % M)) % M = (a + 2 * d) % M := by
    have ha : (a + 2 * d) % M = (a % M + ((2 % M) * (d % M)) % M) % M := by
      rw [Nat.add_mod, Nat.mul_mod]
    have hb : (a % M + 2 * (d % M)) % M = (a % M + ((2 % M) * (d % M)) % M) % M := by
      rw [Nat.add_mod, Nat.mul_mod, Nat.mod_mod a M, Nat.mod_mod d M]
    exact hb.trans ha.symm
  have e1 : w (a % M) % C = w ((a + d) % M) % C := congrArg Fin.val h1
  have e2 : w ((a + d) % M) % C = w ((a + 2 * d) % M) % C := congrArg Fin.val h2
  rw [hm1, hm2, e1, e2] at entry
  simp at entry

/-- Period-4 two-coloring residue word `[0, 0, 1, 1]` forces step divisibility by 4. -/
theorem forcesDiv_word2 :
    ∃ f : ℕ → Fin 2, ∀ a d : ℕ, f a = f (a + d) → f (a + d) = f (a + 2 * d) → 4 ∣ d := by
  let w : Array ℕ := #[0, 0, 1, 1]
  refine forcesDiv_of_period_cert (M := 4) (C := 2) (by decide) (by decide)
    (fun r => w[r]?.getD 0) ?_
  dsimp only [w]
  decide +kernel

set_option maxRecDepth 100000 in
/-- Period-12 three-coloring residue word forces step divisibility by 12. -/
theorem forcesDiv_word3 :
    ∃ f : ℕ → Fin 3, ∀ a d : ℕ, f a = f (a + d) → f (a + d) = f (a + 2 * d) → 12 ∣ d := by
  let w : Array ℕ := #[0, 0, 1, 0, 0, 1, 1, 2, 2, 1, 2, 2]
  refine forcesDiv_of_period_cert (M := 12) (C := 3) (by decide) (by decide)
    (fun r => w[r]?.getD 0) ?_
  dsimp only [w]
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
/-- Period-37 four-coloring residue word reused from parent reduction #46151 forces step divisibility by 37. -/
theorem forcesDiv_word4 :
    ∃ f : ℕ → Fin 4, ∀ a d : ℕ, f a = f (a + d) → f (a + d) = f (a + 2 * d) → 37 ∣ d := by
  let w : Array ℕ := #[
    0, 1, 2, 2, 3, 3, 0, 3, 0, 0,
    2, 0, 3, 1, 1, 0, 3, 1, 3, 1,
    2, 3, 3, 1, 2, 0, 2, 2, 1, 2,
    1, 1, 0, 0, 3, 2, 0]
  refine forcesDiv_of_period_cert (M := 37) (C := 4) (by decide) (by decide)
    (fun r => w[r]?.getD 0) ?_
  dsimp only [w]
  decide +kernel

/-- Mixed-radix product composition multiplies both the forced divisor and palette size. -/
theorem forcesDiv_mul {M₁ M₂ C₁ C₂ : ℕ} {f₁ : ℕ → Fin C₁} {f₂ : ℕ → Fin C₂}
    (hM₁ : 0 < M₁)
    (hf₁ : ∀ a d : ℕ, f₁ a = f₁ (a + d) → f₁ (a + d) = f₁ (a + 2 * d) → M₁ ∣ d)
    (hf₂ : ∀ a d : ℕ, f₂ a = f₂ (a + d) → f₂ (a + d) = f₂ (a + 2 * d) → M₂ ∣ d) :
    ∃ f : ℕ → Fin (C₁ * C₂),
      ∀ a d : ℕ, f a = f (a + d) → f (a + d) = f (a + 2 * d) → M₁ * M₂ ∣ d := by
  have add_mul_div_eq (a d : ℕ) : (a + M₁ * d) / M₁ = a / M₁ + d := by
    have h1 := Nat.div_add_mod (a + M₁ * d) M₁
    have h2 := Nat.div_add_mod a M₁
    have hr1 : (a + M₁ * d) % M₁ < M₁ := Nat.mod_lt _ hM₁
    have hr2 : a % M₁ < M₁ := Nat.mod_lt _ hM₁
    have hmul : M₁ * (a / M₁ + d) = M₁ * (a / M₁) + M₁ * d := by ring
    by_contra hne
    by_cases hlt : (a + M₁ * d) / M₁ < a / M₁ + d
    · have hle : M₁ * ((a + M₁ * d) / M₁ + 1) ≤ M₁ * (a / M₁ + d) := Nat.mul_le_mul_left M₁ hlt
      have : M₁ * ((a + M₁ * d) / M₁ + 1) = M₁ * ((a + M₁ * d) / M₁) + M₁ := by ring
      omega
    · have hgt : a / M₁ + d < (a + M₁ * d) / M₁ := by omega
      have hle : M₁ * (a / M₁ + d + 1) ≤ M₁ * ((a + M₁ * d) / M₁) := Nat.mul_le_mul_left M₁ hgt
      have : M₁ * (a / M₁ + d + 1) = M₁ * (a / M₁ + d) + M₁ := by ring
      omega
  have hlt (x : ℕ) : (f₁ x).val + C₁ * (f₂ (x / M₁)).val < C₁ * C₂ := by
    have h1 : (f₁ x).val < C₁ := (f₁ x).isLt
    have h2 : (f₂ (x / M₁)).val + 1 ≤ C₂ := (f₂ (x / M₁)).isLt
    calc (f₁ x).val + C₁ * (f₂ (x / M₁)).val
        < C₁ + C₁ * (f₂ (x / M₁)).val := Nat.add_lt_add_right h1 _
      _ = C₁ * ((f₂ (x / M₁)).val + 1) := by ring
      _ ≤ C₁ * C₂ := Nat.mul_le_mul_left C₁ h2
  let f (x : ℕ) : Fin (C₁ * C₂) := ⟨(f₁ x).val + C₁ * (f₂ (x / M₁)).val, hlt x⟩
  have split {x y : ℕ} (heq : f x = f y) : f₁ x = f₁ y ∧ f₂ (x / M₁) = f₂ (y / M₁) := by
    have hv : (f₁ x).val + C₁ * (f₂ (x / M₁)).val = (f₁ y).val + C₁ * (f₂ (y / M₁)).val :=
      congrArg Fin.val heq
    have hx : (f₁ x).val < C₁ := (f₁ x).isLt
    have hy : (f₁ y).val < C₁ := (f₁ y).isLt
    have hb : (f₂ (x / M₁)).val = (f₂ (y / M₁)).val := by
      by_contra hne
      by_cases hlt' : (f₂ (x / M₁)).val < (f₂ (y / M₁)).val
      · have hle : C₁ * ((f₂ (x / M₁)).val + 1) ≤ C₁ * (f₂ (y / M₁)).val :=
          Nat.mul_le_mul_left C₁ hlt'
        have : C₁ * ((f₂ (x / M₁)).val + 1) = C₁ + C₁ * (f₂ (x / M₁)).val := by ring
        omega
      · have hgt : (f₂ (y / M₁)).val < (f₂ (x / M₁)).val := by omega
        have hle : C₁ * ((f₂ (y / M₁)).val + 1) ≤ C₁ * (f₂ (x / M₁)).val :=
          Nat.mul_le_mul_left C₁ hgt
        have : C₁ * ((f₂ (y / M₁)).val + 1) = C₁ + C₁ * (f₂ (y / M₁)).val := by ring
        omega
    rw [hb] at hv
    exact ⟨Fin.ext (by omega), Fin.ext hb⟩
  refine ⟨f, fun a d h1 h2 => ?_⟩
  obtain ⟨ha1, hb1⟩ := split h1
  obtain ⟨ha2, hb2⟩ := split h2
  obtain ⟨d', rfl⟩ := hf₁ a d ha1 ha2
  have hd1 : (a + M₁ * d') / M₁ = a / M₁ + d' := add_mul_div_eq a d'
  have hd2 : (a + 2 * (M₁ * d')) / M₁ = a / M₁ + 2 * d' := by
    rw [show 2 * (M₁ * d') = M₁ * (2 * d') by ring]
    exact add_mul_div_eq a (2 * d')
  rw [hd1] at hb1 hb2
  rw [hd2] at hb2
  obtain ⟨k, rfl⟩ := hf₂ (a / M₁) d' hb1 hb2
  exact ⟨k, by ring⟩

theorem forcesDiv_pow {M C : ℕ} {w : ℕ → Fin C}
    (hM : 0 < M)
    (hw : ∀ a d : ℕ, w a = w (a + d) → w (a + d) = w (a + 2 * d) → M ∣ d)
    (m : ℕ) :
    ∃ f : ℕ → Fin (C ^ m),
      ∀ a d : ℕ, f a = f (a + d) → f (a + d) = f (a + 2 * d) → M ^ m ∣ d := by
  induction m with
  | zero => exact ⟨fun _ => ⟨0, by rw [Nat.pow_zero]; exact Nat.zero_lt_one⟩, fun _ d _ _ => Nat.one_dvd d⟩
  | succ m ih =>
    obtain ⟨fm, hfm⟩ := ih
    exact forcesDiv_mul (pow_pos hM m) hfm hw

theorem forcesDiv_mixed (a b c : ℕ) :
    ∃ f : ℕ → Fin (2 ^ a * 3 ^ b * 4 ^ c),
      ∀ x d : ℕ, f x = f (x + d) → f (x + d) = f (x + 2 * d) → 4 ^ a * 12 ^ b * 37 ^ c ∣ d := by
  obtain ⟨w2, hw2⟩ := forcesDiv_word2
  obtain ⟨w3, hw3⟩ := forcesDiv_word3
  obtain ⟨w4, hw4⟩ := forcesDiv_word4
  obtain ⟨fa, hfa⟩ := forcesDiv_pow (by decide : 0 < 4) hw2 a
  obtain ⟨fb, hfb⟩ := forcesDiv_pow (by decide : 0 < 12) hw3 b
  obtain ⟨fc, hfc⟩ := forcesDiv_pow (by decide : 0 < 37) hw4 c
  obtain ⟨fab, hfab⟩ := forcesDiv_mul (pow_pos (by decide : 0 < 4) a) hfa hfb
  exact forcesDiv_mul
    (Nat.mul_pos (pow_pos (by decide : 0 < 4) a) (pow_pos (by decide : 0 < 12) b)) hfab hfc

/-- Proof of the arbitrary-depth cyclic palette theorem `H1`. -/
theorem cyclic_palette : H1 := by
  intro a b c
  obtain ⟨f, hf⟩ := forcesDiv_mixed a b c
  refine ⟨f, fun x d hx hd hle ⟨h1, h2⟩ => ?_⟩
  have hdiv : 4 ^ a * 12 ^ b * 37 ^ c ∣ d := hf x d h1 h2
  have hge : 4 ^ a * 12 ^ b * 37 ^ c ≤ d := Nat.le_of_dvd hd hdiv
  omega

/-- Any `C`-coloring avoiding nontrivial 3-APs on `[1, n]` embeds into `Fin q × Fin k` when `C ≤ q * k`. -/
theorem palette_of_le {C q k n : ℕ} (hk : 0 < k) (hC : C ≤ q * k)
    (p : ℕ → Fin C)
    (hp : ∀ x d : ℕ, 1 ≤ x → 0 < d → x + 2 * d ≤ n →
      ¬ (p x = p (x + d) ∧ p (x + d) = p (x + 2 * d))) :
    ∃ h : ℕ → Fin q × Fin k, ∀ a d : ℕ, 0 < d →
      ({a, a + d, a + 2 * d} : Finset ℕ) ⊆ Icc 1 n →
      ¬ ∃ i, ∀ v ∈ ({a, a + d, a + 2 * d} : Finset ℕ), h v = i := by
  have hdiv (c : Fin C) : c.val / k < q := by
    by_contra h
    have hge : q ≤ c.val / k := by omega
    have h1 : q * k ≤ (c.val / k) * k := Nat.mul_le_mul_right k hge
    have h2 := Nat.div_add_mod c.val k
    have h3 : (c.val / k) * k = k * (c.val / k) := by ring
    have hlt : c.val < C := c.isLt
    omega
  let embed (c : Fin C) : Fin q × Fin k :=
    (⟨c.val / k, hdiv c⟩, ⟨c.val % k, Nat.mod_lt c.val hk⟩)
  have embed_inj {c₁ c₂ : Fin C} (h : embed c₁ = embed c₂) : c₁ = c₂ := by
    have hqeq : c₁.val / k = c₂.val / k := congrArg (fun x => x.1.val) h
    have hreq : c₁.val % k = c₂.val % k := congrArg (fun x => x.2.val) h
    have h1 := Nat.div_add_mod c₁.val k
    have h2 := Nat.div_add_mod c₂.val k
    apply Fin.ext
    rw [← h1, ← h2, hqeq, hreq]
  refine ⟨fun v => embed (p v), ?_⟩
  rintro a d hd sub ⟨i, mono⟩
  have ha : 1 ≤ a := (mem_Icc.mp (sub (show a ∈ ({a, a + d, a + 2 * d} : Finset ℕ) by simp))).1
  have hend : a + 2 * d ≤ n :=
    (mem_Icc.mp (sub (show a + 2 * d ∈ ({a, a + d, a + 2 * d} : Finset ℕ) by simp))).2
  have h1 : embed (p a) = embed (p (a + d)) :=
    (mono a (by simp)).trans (mono (a + d) (by simp)).symm
  have h2 : embed (p (a + d)) = embed (p (a + 2 * d)) :=
    (mono (a + d) (by simp)).trans (mono (a + 2 * d) (by simp)).symm
  exact hp a d ha hd hend ⟨embed_inj h1, embed_inj h2⟩

theorem main :
    H1 → H2 →
      OMA.R_Erdos142_erdos_142_variants_lower_R2_H1_R1_H2_R2_H1_R3_H1_R1_H2_R1.H2 := by
  intro palette residual
  unfold OMA.R_Erdos142_erdos_142_variants_lower_R2_H1_R1_H2_R2_H1_R3_H1_R1_H2_R1.H2
  intro triple four Proper Block ExchangeStable n q hn hq N k initial hinit M hMN hM T hT f g hf hg
    hagree hstab j S hS hSne hSbad hSerase hSblk
  by_cases hrange :
      ∃ a b c : ℕ, 2 ^ a * 3 ^ b * 4 ^ c ≤ q * k ∧ n ≤ 2 * (4 ^ a * 12 ^ b * 37 ^ c)
  · obtain ⟨a, b, c, hcol, hlen⟩ := hrange
    have hk : 0 < k := (Nat.le_nthRoot_iff (by decide : 3 ≠ 0)).mpr
      (by change (1 : ℕ) ^ 3 ≤ q ^ 2; simpa only [one_pow] using (show 1 ≤ q ^ 2 from pow_pos hq 2))
    obtain ⟨p, hp⟩ := palette a b c
    obtain ⟨h, hprop⟩ :=
      palette_of_le hk hcol p (fun x d hx hd hle => hp x d hx hd (hle.trans hlen))
    have hSsub : S ⊆ N \ M := hS.trans ((filter_subset ..).trans sdiff_subset)
    exact OMA.R_Erdos142_erdos_142_variants_lower_R2_H1_R1_H2_R2_H1_R3_H1_R1_H2_R1.augment_of_palette
      hMN hSsub hSne h hprop
  · exact residual n q hn hq
      (fun a b c hcol => by by_contra hle; exact hrange ⟨a, b, c, hcol, by omega⟩)
      initial hinit M hMN hM T hT f g hf hg hagree hstab j S hS hSne hSbad hSerase hSblk

end OMA.R_Erdos142_erdos_142_variants_lower_R2_H1_R1_H2_R2_H1_R3_H1_R1_H2_R1_H2_R1
