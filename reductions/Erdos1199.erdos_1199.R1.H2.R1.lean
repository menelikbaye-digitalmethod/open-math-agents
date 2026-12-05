import OMAReductions.R_Erdos1199_erdos_1199_R1

/-!
# Reduction of Owings's Sumset Conjecture (`Erdos1199.erdos_1199.R1.H2`)

Reduces `OMA.R_Erdos1199_erdos_1199_R1.H2` to:
1. Hindman's Finite Sums Theorem for 4-colorings of `ℕ` (`H1`), and
2. Upgrading a monochromatic finite-sums set `FS(x)` whose doubles `2 * FS(x)` have the
   opposite color to a monochromatic `A + A`, assuming `c` is not eventually constant on
   any homogeneous progression `d * ℕ` (`H2`).

Eventual homogeneity on any `d * ℕ` (including all eventually constant and eventually
periodic colorings), color-flip symmetry, and the diagonal-matching cases are discharged.
-/

-- Reduction Erdos1199.erdos_1199.R1.H2.R1 of step Erdos1199.erdos_1199.R1.H2

namespace OMA.R_Erdos1199_erdos_1199_R1_H2_R1

private lemma color_flip (c : ℕ → Bool)
    (h : ∃ (a : ℕ → ℕ) (b : Bool), (∀ i : ℕ, a i < a (i + 1)) ∧
      ∀ i j : ℕ, i ≤ j → (!c (a i + a j)) = b) :
    ∃ (a : ℕ → ℕ) (b : Bool), (∀ i : ℕ, a i < a (i + 1)) ∧
      ∀ i j : ℕ, i ≤ j → c (a i + a j) = b := by
  rcases h with ⟨a, b, ha, hcol⟩
  refine ⟨a, !b, ha, fun i j hij => ?_⟩
  have h1 := hcol i j hij
  cases hc : c (a i + a j) <;> cases b <;> simp_all

private lemma eventually_const_mul (c : ℕ → Bool) (d N : ℕ) (hd : 0 < d) (b : Bool)
    (h : ∀ k : ℕ, N ≤ k → c (d * k) = b) :
    ∃ (a : ℕ → ℕ) (b' : Bool), (∀ i : ℕ, a i < a (i + 1)) ∧
      ∀ i j : ℕ, i ≤ j → c (a i + a j) = b' := by
  refine ⟨fun i => d * (N + i), b, fun i => ?_, fun i j _ => ?_⟩
  · nlinarith
  · have hsum : d * (N + i) + d * (N + j) = d * (2 * N + i + j) := by ring
    rw [hsum]
    exact h (2 * N + i + j) (by omega)

private lemma nonhom_flip (c : ℕ → Bool)
    (h : ∀ d N : ℕ, 0 < d → ∃ k : ℕ, N ≤ k ∧ c (d * k) ≠ c (d * N)) :
    ∀ d N : ℕ, 0 < d → ∃ k : ℕ, N ≤ k ∧ (!c (d * k)) ≠ (!c (d * N)) := by
  intro d N hd
  rcases h d N hd with ⟨k, hk, hne⟩
  exact ⟨k, hk, fun heq => hne (Bool.not_inj heq)⟩

/-- Hindman's Finite Sums Theorem for 4-colorings of `ℕ`. -/
def H1 : Prop :=
  ∀ f : ℕ → Fin 4, ∃ (x : ℕ → ℕ) (k : Fin 4),
    (∀ i : ℕ, x i < x (i + 1)) ∧ ∀ s : Finset ℕ, s.Nonempty → f (∑ i ∈ s, x i) = k

/-- For any `c : ℕ → Bool` that is not eventually constant on any homogeneous progression
`d * ℕ` (`d > 0`), and any strictly increasing `x : ℕ → ℕ` whose finite sums are all `true`
while their doubles are all `false`, there exists an infinite `A` with `A + A` monochromatic. -/
def H2 : Prop :=
  ∀ c : ℕ → Bool,
    (∀ d N : ℕ, 0 < d → ∃ k : ℕ, N ≤ k ∧ c (d * k) ≠ c (d * N)) →
    ∀ x : ℕ → ℕ, (∀ i : ℕ, x i < x (i + 1)) →
    (∀ s : Finset ℕ, s.Nonempty → c (∑ i ∈ s, x i) = true ∧ c (2 * ∑ i ∈ s, x i) = false) →
    ∃ (a : ℕ → ℕ) (b : Bool), (∀ i : ℕ, a i < a (i + 1)) ∧
      ∀ i j : ℕ, i ≤ j → c (a i + a j) = b

theorem main : H1 → H2 → OMA.R_Erdos1199_erdos_1199_R1.H2 := by
  intro h1 h2 c
  by_cases hhom : ∃ d N : ℕ, 0 < d ∧ ∀ k : ℕ, N ≤ k → c (d * k) = c (d * N)
  · rcases hhom with ⟨d, N, hd, hconst⟩
    exact eventually_const_mul c d N hd (c (d * N)) hconst
  · have hnonhom : ∀ d N : ℕ, 0 < d → ∃ k : ℕ, N ≤ k ∧ c (d * k) ≠ c (d * N) := by
      intro d N hd
      by_contra hne
      apply hhom
      refine ⟨d, N, hd, fun k hk => ?_⟩
      by_contra hdiff
      exact hne ⟨k, hk, hdiff⟩
    let enc : Bool → Bool → Fin 4 := fun b₁ b₂ =>
      if b₁ then (if b₂ then 3 else 2) else (if b₂ then 1 else 0)
    have henc : ∀ {b₁ b₂ : Bool} {k : ℕ} (hk : k < 4),
        enc b₁ b₂ = ⟨k, hk⟩ →
        ((k = 0 → b₁ = false ∧ b₂ = false) ∧
         (k = 1 → b₁ = false ∧ b₂ = true) ∧
         (k = 2 → b₁ = true ∧ b₂ = false) ∧
         (k = 3 → b₁ = true ∧ b₂ = true)) := by
      intro b₁ b₂ k hk heq
      have hv : (enc b₁ b₂).val = k := congrArg Fin.val heq
      cases b₁ <;> cases b₂ <;> simp [enc] at hv <;> subst hv <;> simp
    rcases h1 (fun n => enc (c n) (c (2 * n))) with ⟨x, ⟨k, hk⟩, hx, hfs⟩
    match k, hk with
    | 0, hk0 =>
      refine ⟨x, false, hx, fun i j hij => ?_⟩
      rcases eq_or_lt_of_le hij with rfl | hlt
      · have h0 := (henc hk0 (hfs {i} (Finset.singleton_nonempty i))).1 rfl
        simpa [two_mul] using h0.2
      · have h0 := (henc hk0 (hfs {i, j} ⟨i, Finset.mem_insert_self i {j}⟩)).1 rfl
        rw [Finset.sum_pair (Nat.ne_of_lt hlt)] at h0
        exact h0.1
    | 1, hk1 =>
      refine color_flip c (h2 (fun n => !c n) (nonhom_flip c hnonhom) x hx fun s hs => ?_)
      have h1' := (henc hk1 (hfs s hs)).2.1 rfl
      simp [h1'.1, h1'.2]
    | 2, hk2 =>
      refine h2 c hnonhom x hx fun s hs => ?_
      exact (henc hk2 (hfs s hs)).2.2.1 rfl
    | 3, hk3 =>
      refine ⟨x, true, hx, fun i j hij => ?_⟩
      rcases eq_or_lt_of_le hij with rfl | hlt
      · have h3 := (henc hk3 (hfs {i} (Finset.singleton_nonempty i))).2.2.2 rfl
        simpa [two_mul] using h3.2
      · have h3 := (henc hk3 (hfs {i, j} ⟨i, Finset.mem_insert_self i {j}⟩)).2.2.2 rfl
        rw [Finset.sum_pair (Nat.ne_of_lt hlt)] at h3
        exact h3.1
    | k + 4, hk => omega

end OMA.R_Erdos1199_erdos_1199_R1_H2_R1
